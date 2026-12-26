"""Interactive supervisor walkthrough web app for ``experiment_spec_compiler``.

Built strictly on top of ``demo.app`` and ``demo.model`` (no HTML/JS assets).
Run with::

    python -m experiment_spec_compiler.demos.walkthrough
"""

from __future__ import annotations

import re
from typing import Any, Mapping, Optional, Sequence

from demo.app import Demo, serve
from demo.model import (
    Action,
    Bar,
    Card,
    Case,
    Cell,
    Code,
    Columns,
    Diff,
    Grid,
    GridCell,
    GridColumn,
    GridRow,
    LegendItem,
    Metrics,
    Note,
    Number,
    Option,
    Result,
    Row,
    SourceError,
    Stage,
    Stats,
    Step,
    Switcher,
    Text,
    Theme,
)

from experiment_spec_compiler.circuit_eval import (
    MAX_STATEVECTOR_QUBITS,
    CircuitMetrics,
    get_circuit_backend,
    simulate_qasm2_distribution,
)
from experiment_spec_compiler.pipeline import (
    PipelineError,
    compile_program,
    run_opt,
)
from experiment_spec_compiler.validator import (
    ElaborationError,
    ParseError,
    certify,
    certify_circuit,
    certify_reg,
    emit_circuit,
    roundtrip_circuit,
    roundtrip_mlir,
    roundtrip_reg,
    roundtrip_src,
)

_DEFAULT_SOURCE = "a = 0..4; b = a; return a + b;"

_CURATED_CASES: tuple[Case, ...] = (
    Case(
        id="shared_correlation",
        name="Shared correlation (b = a)",
        description=(
            "Variable aliasing preserves exact correlation: b shares a's RV instance, "
            "yielding {0, 2, 4, 6} uniformly (NOT a triangular sum)."
        ),
        values={
            "source": "a = 0..4; b = a; return a + b;",
            "release_strategy": "eager",
            "qubit_budget": 0,
        },
    ),
    Case(
        id="independent_reprep",
        name="Independent re-prep (b = <0..4>)",
        description=(
            "Explicit <...> syntax creates a fresh independent vdist.instance, "
            "yielding the triangular convolution over {0..6}."
        ),
        values={
            "source": "a = 0..4; b = <0..4>; return a + b;",
            "release_strategy": "eager",
            "qubit_budget": 0,
        },
    ),
    Case(
        id="temp_chain_release",
        name="Temp chain & qubit reuse",
        description=(
            "Multi-step arithmetic allocates a derived register, emits an automatic "
            "reversible vreg.release on reg 0, and reuses q[0..1] for d under eager scheduling."
        ),
        values={
            "source": "a = 0..2; b = a * 2; c = b + 1; d = 0..2; return c + d;",
            "release_strategy": "eager",
            "qubit_budget": 0,
        },
    ),
    Case(
        id="algebraic_cse",
        name="Algebraic + commutative CSE",
        description=(
            "Toggle 'Algebraic rewrites' off/on to watch (a + 0) * 1 simplify and "
            "(a + b) merge with (b + a) while preserving independence and failure semantics."
        ),
        values={
            "source": "a = 0..4; b = 0..2; return (a + 0) * 1 + (a + b) - (b + a);",
            "release_strategy": "eager",
            "qubit_budget": 0,
        },
    ),
    Case(
        id="signed_subtraction",
        name="Signed subtraction (a - b)",
        description=(
            "Two's-complement signed interval inference handles negative outcomes "
            "{-3, -2, -1, 0, 1} cleanly across vreg and Circuit_0."
        ),
        values={
            "source": "a = 0..2; b = 0..4; return a - b;",
            "release_strategy": "eager",
            "qubit_budget": 0,
        },
    ),
)

_STEPS: tuple[Step, ...] = (
    Step(
        id="rewrites",
        name="Algebraic rewrites",
        summary="Run --vdist-rewrites (strict value-local identities + commutative CSE).",
        enabled=True,
    ),
    Step(
        id="schedule_release",
        name="Schedule vreg.release",
        summary="Run vreg-schedule-release using the selected strategy (eager/lazy) and budget.",
        enabled=True,
    ),
    Step(
        id="optimize_circuit",
        name="PyZX+Qiskit optimization",
        summary="Run Pass 1 PyZX full_reduce + equivalence check (trusted_in_coq=False).",
        enabled=True,
    ),
)

_THEME = Theme(
    accent="#0f766e",
    accent_soft="#f0fdfa",
    dark=Theme(
        accent="#2dd4bf",
        accent_soft="#134e4a",
    ),
)


# --- MLIR / vreg text parsers (stdlib regex only) --------------------------------------------------------------


def _normalize_strategy(raw: str) -> str:
    cleaned = raw.strip().lower()
    if cleaned not in ("eager", "lazy"):
        raise ValueError(
            f"Invalid release_strategy {raw!r}; expected 'eager' or 'lazy'."
        )
    return cleaned


def _count_ops(mlir_text: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for match in re.finditer(r'"((?:vdist|memref|vreg)\.[a-z_]+)"\(', mlir_text):
        op = match.group(1)
        counts[op] = counts.get(op, 0) + 1
    return counts


def _parse_int_list(raw: str) -> tuple[int, ...]:
    return tuple(int(tok.strip()) for tok in raw.split(",") if tok.strip())


def _parse_vreg_ir(mlir_reg: str) -> tuple[int, list[dict[str, Any]]]:
    """Parse ``vreg.pool`` size and ordered ``vreg.*`` operations from generic MLIR."""
    pool_match = re.search(r'"vreg\.pool"\(\) <\{qubits = (\d+) : i64\}>', mlir_reg)
    pool_qubits = int(pool_match.group(1)) if pool_match else 0

    ops: list[dict[str, Any]] = []
    op_pattern = re.compile(r'"(vreg\.[a-z_]+)"\(\) <\{([^}]*)\}>')
    attr_array = re.compile(r"qubits = array<i64: ([^>]+)>")
    attr_int = re.compile(r"(\w+) = (-?\d+) : i64")

    for match in op_pattern.finditer(mlir_reg):
        name, body = match.group(1), match.group(2)
        if name == "vreg.pool":
            continue
        qubits_match = attr_array.search(body)
        qubits = _parse_int_list(qubits_match.group(1)) if qubits_match else ()
        attrs: dict[str, int] = {}
        for am in attr_int.finditer(body):
            attrs[am.group(1)] = int(am.group(2))
        ops.append({"op": name.removeprefix("vreg."), "qubits": qubits, "attrs": attrs})
    return pool_qubits, ops


def _signed_range(width: int) -> str:
    if width <= 0:
        return "[0, 0]"
    low = -(1 << (width - 1))
    high = (1 << (width - 1)) - 1
    return f"[{low}, {high}]"


def _format_qubit_slice(qubits: Sequence[int]) -> str:
    if not qubits:
        return "—"
    if len(qubits) == 1:
        return f"q[{qubits[0]}]"
    if list(qubits) == list(range(qubits[0], qubits[-1] + 1)):
        return f"q[{qubits[0]}..{qubits[-1]}]"
    return "q[" + ",".join(str(q) for q in qubits) + "]"


def _format_vreg_op_label(entry: Mapping[str, Any]) -> str:
    op = str(entry["op"]).removeprefix("vreg.")
    attrs = entry["attrs"]
    width = attrs.get("width")
    if op == "prep_dist":
        return f"prep_dist r{attrs['reg']} ({attrs['start']}..{attrs['stop']}, w={width})"
    if op == "prep_const":
        return f"prep_const r{attrs['reg']} = {attrs['value']} (w={width})"
    if op in ("add", "sub", "mul"):
        sym = {"add": "+", "sub": "-", "mul": "*"}[op]
        return f"{op} r{attrs['dst']} = r{attrs['lhs']}{sym}r{attrs['rhs']} (w={width})"
    if op == "add_inplace":
        return f"add_inplace r{attrs['target']} += r{attrs['amount']} (w={width})"
    if op == "sub_inplace":
        return f"sub_inplace r{attrs['target']} -= r{attrs['amount']} (w={width})"
    if op == "add_const_inplace":
        return f"add_const r{attrs['target']} += {attrs['amount']} (w={width})"
    if op == "release":
        return f"release r{attrs['reg']}"
    if op == "return":
        return f"return r{attrs['reg']}"
    return op


def _build_vreg_stats_table(ops: Sequence[Mapping[str, Any]]) -> Stats:
    """Build a ``Stats`` table summarizing every register's width, qubits, and lifecycle."""
    reg_info: dict[int, dict[str, Any]] = {}
    ever_released: set[int] = set()
    returned_reg: Optional[int] = None

    for step_idx, entry in enumerate(ops, start=1):
        op = entry["op"]
        attrs = entry["attrs"]
        qubits = tuple(entry["qubits"])
        if op in ("prep_dist", "prep_const"):
            reg_id = attrs["reg"]
            desc = (
                f"dist {attrs['start']}..{attrs['stop']}"
                if op == "prep_dist"
                else f"const {attrs['value']}"
            )
            reg_info[reg_id] = {
                "origin": desc,
                "width": attrs["width"],
                "qubits": qubits,
                "events": [f"#{step_idx} alloc"],
            }
        elif op in ("add", "sub", "mul"):
            reg_id = attrs["dst"]
            sym = {"add": "+", "sub": "-", "mul": "*"}[op.removeprefix("vreg.")]
            reg_info[reg_id] = {
                "origin": f"r{attrs['lhs']} {sym} r{attrs['rhs']}",
                "width": attrs["width"],
                "qubits": qubits,
                "events": [f"#{step_idx} alloc ({op.removeprefix('vreg.')})"],
            }
        elif op in ("add_inplace", "sub_inplace", "add_const_inplace"):
            target = attrs["target"]
            if target in reg_info:
                verb = (
                    f"+= {attrs['amount']}"
                    if op == "add_const_inplace"
                    else f"+= r{attrs['amount']}" if op == "add_inplace" else f"-= r{attrs['amount']}"
                )
                reg_info[target]["events"].append(f"#{step_idx} {verb}")
        elif op == "release":
            reg_id = attrs["reg"]
            ever_released.add(reg_id)
            if reg_id in reg_info:
                reg_info[reg_id]["events"].append(f"#{step_idx} released")
        elif op == "return":
            returned_reg = attrs["reg"]
            if returned_reg in reg_info:
                reg_info[returned_reg]["events"].append(f"#{step_idx} returned")

    # Detect physical qubit reuse across distinct registers.
    owners_by_qubit: dict[int, list[int]] = {}
    for reg_id, info in sorted(reg_info.items()):
        for q in info["qubits"]:
            owners_by_qubit.setdefault(q, []).append(reg_id)

    rows: list[Row] = []
    for reg_id in sorted(reg_info):
        info = reg_info[reg_id]
        width = info["width"]
        reused_from = [
            q for q in info["qubits"] if len(owners_by_qubit[q]) > 1 and owners_by_qubit[q][0] != reg_id
        ]
        events = list(info["events"])
        if reused_from:
            events.append(f"reuses {_format_qubit_slice(reused_from)}")
        tone = "good" if reg_id == returned_reg else ("accent" if reg_id in ever_released else "")
        rows.append(
            Row(
                label=f"r{reg_id}",
                note=info["origin"],
                cells=(
                    Cell(f"w = {width}", note=f"signed {_signed_range(width)}"),
                    Cell(_format_qubit_slice(info["qubits"]), note=f"{len(info['qubits'])} qubit(s)"),
                    Cell(" · ".join(events), tone=tone),
                ),
            )
        )
    return Stats(
        headers=("Register", "Bitwidth (w)", "Physical qubits", "Lifecycle events"),
        rows=tuple(rows),
    )


def _build_qubit_pool_grid(pool_qubits: int, ops: Sequence[Mapping[str, Any]]) -> Grid:
    """Build a ``Grid`` showing physical qubit allocation, release, reuse, and return."""
    if pool_qubits <= 0:
        return Grid(
            title="Physical qubit pool timeline",
            columns=(),
            rows=(),
            empty="No physical qubit pool declared in MLIR_reg.",
        )

    # First pass: classify each qubit's final role for column coloring.
    live_owner: dict[int, int] = {}
    reg_qubits: dict[int, tuple[int, ...]] = {}
    reused_qubits: set[int] = set()
    released_qubits: set[int] = set()
    seen_allocated: set[int] = set()
    returned_reg: Optional[int] = None

    for entry in ops:
        op = entry["op"]
        attrs = entry["attrs"]
        qubits = tuple(entry["qubits"])
        if op in ("prep_dist", "prep_const", "add", "sub", "mul"):
            reg_id = attrs["reg"] if op.startswith("prep_") else attrs["dst"]
            reg_qubits[reg_id] = qubits
            for q in qubits:
                if q in seen_allocated:
                    reused_qubits.add(q)
                seen_allocated.add(q)
                live_owner[q] = reg_id
        elif op == "release":
            reg_id = attrs["reg"]
            for q in reg_qubits.get(reg_id, ()):
                released_qubits.add(q)
                if live_owner.get(q) == reg_id:
                    del live_owner[q]
        elif op == "return":
            returned_reg = attrs["reg"]

    output_qubits = set(reg_qubits.get(returned_reg, ())) if returned_reg is not None else set()
    columns: list[GridColumn] = []
    for q in range(pool_qubits):
        if q in output_qubits:
            kind, tip = "output", f"q[{q}]: holds returned register r{returned_reg}"
        elif q in reused_qubits or q in released_qubits:
            kind, tip = "temp", f"q[{q}]: released / reused temporary qubit"
        elif q in live_owner:
            kind, tip = "kept", f"q[{q}]: live at return (r{live_owner[q]})"
        else:
            kind, tip = "param", f"q[{q}]: unused"
        columns.append(GridColumn(label=f"q[{q}]", kind=kind, key=f"q-{q}", tip=tip))

    # Second pass: build per-op timeline rows.
    active: dict[int, int] = {}
    ever_used: set[int] = set()
    rows: list[GridRow] = []

    for entry in ops:
        op = entry["op"]
        attrs = entry["attrs"]
        qubits = tuple(entry["qubits"])
        marks: dict[int, tuple[str, str]] = {}

        if op in ("prep_dist", "prep_const", "add", "sub", "mul"):
            reg_id = attrs["reg"] if op.startswith("prep_") else attrs["dst"]
            for q in qubits:
                was_used = q in ever_used
                ever_used.add(q)
                active[q] = reg_id
                marks[q] = ("*", f"q[{q}] REUSED for r{reg_id}") if was_used else ("+", f"q[{q}] allocated to r{reg_id}")
        elif op in ("add_inplace", "sub_inplace", "add_const_inplace"):
            target = attrs["target"]
            for q in reg_qubits.get(target, ()):
                marks[q] = ("±", f"q[{q}] updated in-place (r{target})")
            if op != "add_const_inplace":
                amount = attrs["amount"]
                for q in reg_qubits.get(amount, ()):
                    marks[q] = ("·", f"q[{q}] read as operand (r{amount})")
        elif op == "release":
            reg_id = attrs["reg"]
            for q in reg_qubits.get(reg_id, ()):
                marks[q] = ("R", f"q[{q}] reversibly released (r{reg_id})")
                if active.get(q) == reg_id:
                    del active[q]
        elif op == "return":
            reg_id = attrs["reg"]
            for q in reg_qubits.get(reg_id, ()):
                marks[q] = ("●", f"q[{q}] measured as output (r{reg_id})")

        cells: list[GridCell] = []
        for q in range(pool_qubits):
            if q in marks:
                mark, tip = marks[q]
                state = "" if mark == "R" else "live"
                cells.append(GridCell(state=state, mark=mark, tip=tip))
            elif q in active:
                cells.append(GridCell(state="live", mark="", tip=f"q[{q}] live (r{active[q]})"))
            else:
                cells.append(GridCell(state="", mark="", tip=f"q[{q}] free"))
        rows.append(GridRow(label=_format_vreg_op_label(entry), cells=tuple(cells)))

    legend = (
        LegendItem("output register", tone="output"),
        LegendItem("released / reused", tone="temp"),
        LegendItem("kept live at return", tone="kept"),
        LegendItem("allocated", mark="+"),
        LegendItem("reused", mark="*"),
        LegendItem("released", mark="R"),
        LegendItem("updated in-place", mark="±"),
        LegendItem("returned", mark="●"),
    )
    return Grid(
        title=f"Physical qubit pool timeline (q[0..{pool_qubits - 1}])",
        columns=tuple(columns),
        rows=tuple(rows),
        legend=legend,
    )


# --- Circuit display helpers -----------------------------------------------------------------------------------


def _render_qiskit_ascii(qasm2_text: str, max_lines: int = 80, fold: int = 120) -> str:
    try:
        from qiskit import qasm2
    except ImportError:
        return "(Qiskit is not installed in this environment; ASCII diagram unavailable.)"
    try:
        circuit = qasm2.loads(qasm2_text)
        rendered = str(circuit.draw(output="text", fold=fold))
    except Exception as exc:
        return f"(Could not render Qiskit diagram: {exc})"
    lines = rendered.splitlines()
    if len(lines) <= max_lines:
        return rendered
    omitted = len(lines) - max_lines
    return "\n".join(lines[:max_lines]) + f"\n... ({omitted} more lines omitted for display)"


def _circuit_metric_cards(
    base: Optional[CircuitMetrics],
    opt: Optional[CircuitMetrics],
) -> tuple[Card, ...]:
    if base is None:
        return ()

    def _pair(label: str, before: int, after: Optional[int]) -> Card:
        if after is None:
            return Card(label, str(before), "Circuit_0 (Pass 1 opt off)")
        delta = after - before
        if delta == 0:
            sub = f"Circuit_0: {before} (no change)"
            tone = ""
        elif delta < 0:
            sub = f"Circuit_0: {before} ({delta} after PyZX)"
            tone = "good"
        else:
            sub = f"Circuit_0: {before} (+{delta} after PyZX)"
            tone = ""
        return Card(label, f"{after}", sub, tone=tone)

    return (
        _pair("Qubits", base.qubits, opt.qubits if opt else None),
        _pair("Total gates", base.total_gates, opt.total_gates if opt else None),
        _pair("2Q gates", base.two_qubit_gates, opt.two_qubit_gates if opt else None),
        _pair("T-count", base.t_gates, opt.t_gates if opt else None),
        _pair("Circuit depth", base.depth, opt.depth if opt else None),
    )


def _build_distribution_blocks(qasm2_text: str, num_qubits: Optional[int]) -> list[Any]:
    if num_qubits is not None and num_qubits > MAX_STATEVECTOR_QUBITS:
        return [
            Note(
                f"Circuit has {num_qubits} qubits, exceeding the exact statevector simulation "
                f"limit ({MAX_STATEVECTOR_QUBITS} qubits). Gate metrics and certification above "
                "remain exact.",
                "muted",
            )
        ]
    try:
        dist = simulate_qasm2_distribution(qasm2_text, max_qubits=MAX_STATEVECTOR_QUBITS)
    except Exception as exc:
        return [Note(f"Statevector simulation skipped: {exc}", "muted")]

    if not dist:
        return [Note("No measured outcomes recorded in Circuit_0.", "muted")]

    top = max(dist.values(), default=1.0)
    has_negative = any(val < 0 for val in dist)
    rows: list[Row] = []
    for val, prob in sorted(dist.items()):
        sign_note = "negative (two's complement)" if val < 0 else "non-negative"
        tone = "series-2" if val < 0 else "series-1"
        rows.append(
            Row(
                label=f"{val:+d}" if val < 0 else str(val),
                note=sign_note if has_negative else "",
                cells=(
                    Cell(f"{prob * 100:.2f}%", note=f"p = {prob:.4f}"),
                    Cell(bars=(Bar(min(max(prob / top, 0.0), 1.0), tone),)),
                ),
            )
        )

    blocks: list[Any] = []
    if has_negative:
        blocks.append(
            Note(
                "Negative outcomes detected in signed two's-complement readout of the "
                "result register.",
                "muted",
            )
        )
    if dist.leaked_qubits:
        qlist = ", ".join(f"q[{q}]" for q in dist.leaked_qubits)
        blocks.append(
            Note(
                f"Entangled input/non-zero unmeasured qubits: {qlist}. Input random variables "
                "remain entangled with the output marginal; scratch/carry/released ancillas "
                "stay uncomputed at |0>.",
                "muted",
            )
        )
    else:
        blocks.append(
            Note("All unmeasured qubits returned cleanly to |0> (zero leaked ancillas).", "good")
        )
    legend = (
        LegendItem("non-negative outcome", tone="series-1"),
        LegendItem("negative two's-complement outcome", tone="series-2"),
    ) if has_negative else ()
    blocks.append(
        Stats(
            headers=("Outcome (signed int)", "Born probability", "Relative weight"),
            rows=tuple(rows),
            legend=legend,
        )
    )
    return blocks


# --- Compilation helpers shared between run() and adversarial actions ------------------------------------------


def _compile_reg_stage(
    mlir_post: str,
    *,
    schedule_release: bool,
    strategy: str,
    budget: Optional[int],
) -> tuple[tuple[str, ...], str]:
    assign_pass = f"vreg-assign-qubits{{budget={budget}}}" if budget is not None else "vreg-assign-qubits"
    if schedule_release:
        rel_opts = [f"strategy={strategy}"]
        if budget is not None:
            rel_opts.append(f"budget={budget}")
        passes: tuple[str, ...] = (
            "vdist-scalarize",
            "vdist-to-vreg",
            f"vreg-schedule-release{{{' '.join(rel_opts)}}}",
            assign_pass,
        )
    else:
        passes = ("vdist-scalarize", "vdist-to-vreg", assign_pass)
    mlir_reg = run_opt(mlir_post, passes)
    roundtrip_reg(mlir_reg)
    return passes, mlir_reg


def _resolve_budget(raw: Any) -> Optional[int]:
    try:
        value = int(raw)
    except (TypeError, ValueError):
        return None
    return value if value > 0 else None


# --- Adversarial tamper mutators -------------------------------------------------------------------------------


def _tamper_mlir_post(mlir_post: str) -> tuple[str, str]:
    """Produce a syntactically valid, semantically corrupted generic ``MLIR_post``."""
    # Strategy 1: collapse two distinct vdist.dist draws (breaks independence — bogus CSE).
    dists = list(
        re.finditer(
            r'(%[^\s=]+) = "vdist\.dist"\(\) <\{law = "([^"]+)"\}> : \(\) -> !vdist\.dist<!vdist\.real>',
            mlir_post,
        )
    )
    if len(dists) >= 2:
        first_ssa = dists[0].group(1)
        second_match = dists[1]
        second_ssa = second_match.group(1)
        # Drop the second vdist.dist line and rewrite uses of second_ssa to first_ssa.
        without_second = (
            mlir_post[: second_match.start()] + mlir_post[second_match.end() :]
        )
        # Remove any blank line left behind.
        without_second = re.sub(r"\n[ \t]*\n", "\n", without_second)
        collapsed = re.sub(
            re.escape(second_ssa) + r"(?![0-9A-Za-z_])",
            first_ssa,
            without_second,
        )
        if collapsed != mlir_post:
            return (
                collapsed,
                f"Collapsed independent vdist.dist draw {second_ssa} into {first_ssa} (bogus CSE).",
            )

    # Strategy 2: flip a binary op (vdist.add -> vdist.sub, or vice versa).
    if '"vdist.add"(' in mlir_post:
        return (
            mlir_post.replace('"vdist.add"(', '"vdist.sub"(', 1),
            "Mutated vdist.add to vdist.sub (corrupts arithmetic semantics).",
        )
    if '"vdist.sub"(' in mlir_post:
        return (
            mlir_post.replace('"vdist.sub"(', '"vdist.add"(', 1),
            "Mutated vdist.sub to vdist.add (corrupts arithmetic semantics).",
        )

    # Strategy 3: corrupt a distribution law bound or constant literal.
    law_match = re.search(r'(law = ")(-?\d+)\.\.(-?\d+)(")', mlir_post)
    if law_match:
        stop = int(law_match.group(3))
        new_stop = stop + 1
        mutated = (
            mlir_post[: law_match.start()]
            + f"{law_match.group(1)}{law_match.group(2)}..{new_stop}{law_match.group(4)}"
            + mlir_post[law_match.end() :]
        )
        return (
            mutated,
            f"Corrupted distribution law upper bound from {stop} to {new_stop}.",
        )

    rat_match = re.search(r"(#vdist\.rat<)(-?\d+)(, \d+>)", mlir_post)
    if rat_match:
        val = int(rat_match.group(2))
        mutated = (
            mlir_post[: rat_match.start()]
            + f"{rat_match.group(1)}{val + 1}{rat_match.group(3)}"
            + mlir_post[rat_match.end() :]
        )
        return (
            mutated,
            f"Corrupted rational constant numerator from {val} to {val + 1}.",
        )

    raise ValueError("Could not find a suitable MLIR_post operation to tamper with.")


def _tamper_mlir_release(mlir_reg: str) -> tuple[str, str]:
    """Insert an unsafe premature ``vreg.release`` before ``vreg.return``."""
    ret_match = re.search(r'([ \t]*)"vreg\.return"\(\) <\{reg = (\d+) : i64\}>', mlir_reg)
    if ret_match is None:
        raise ValueError("Could not find vreg.return in MLIR_reg.")
    indent = ret_match.group(1)
    ret_reg = int(ret_match.group(2))
    # Prefer releasing a non-returned live register if one exists (e.g. correlated input),
    # otherwise release the returned register itself.
    _, ops = _parse_vreg_ir(mlir_reg)
    released = {e["attrs"]["reg"] for e in ops if e["op"] == "release"}
    live_regs = [
        (e["attrs"]["reg"] if e["op"].startswith("prep_") else e["attrs"]["dst"])
        for e in ops
        if e["op"] in ("prep_dist", "prep_const", "add", "sub", "mul")
    ]
    live_non_ret = [r for r in live_regs if r != ret_reg and r not in released]
    target = live_non_ret[0] if live_non_ret else ret_reg
    inject = f'{indent}"vreg.release"() <{{reg = {target} : i64}}> : () -> ()\n'
    mutated = mlir_reg[: ret_match.start()] + inject + mlir_reg[ret_match.start() :]
    reason = (
        f"Inserted unsafe premature vreg.release on live/correlated register r{target} "
        "immediately before vreg.return."
    )
    return mutated, reason


def _tamper_mlir_width(mlir_reg: str) -> tuple[str, str]:
    """Narrow the first multi-bit register by 1 bit to induce signed overflow."""
    pattern = re.compile(
        r'("vreg\.(?:prep_dist|prep_const|add|sub|mul)"\(\) <\{[^}]*?qubits = array<i64: )([^>]+)(>[^}]*?width = )(\d+)( : i64\}>)'
    )
    for match in pattern.finditer(mlir_reg):
        qubits = [q.strip() for q in match.group(2).split(",") if q.strip()]
        width = int(match.group(4))
        if width >= 2 and len(qubits) >= 2:
            new_qubits = ", ".join(qubits[:-1])
            new_width = width - 1
            mutated = (
                mlir_reg[: match.start()]
                + f"{match.group(1)}{new_qubits}{match.group(3)}{new_width}{match.group(5)}"
                + mlir_reg[match.end() :]
            )
            return (
                mutated,
                f"Narrowed register bitwidth from w={width} to w={new_width} "
                f"(dropped q[{qubits[-1]}]), causing signed overflow.",
            )
    raise ValueError("Could not find a register with width >= 2 to narrow in MLIR_reg.")


def _tamper_qasm_gate(qasm2_text: str) -> tuple[str, str]:
    """Mutate a single quantum gate in ``Circuit_0`` OpenQASM 2.0 text."""
    replacements = (
        ("h q[0];", "x q[0];", "Mutated 'h q[0];' -> 'x q[0];' (destroys superposition)."),
        ("t q[", "tdg q[", "Mutated 't' -> 'tdg' (inverts T phase)."),
        ("x q[", "z q[", "Mutated 'x' -> 'z' (flips bit-flip to phase-flip)."),
        ("cx ", "cz ", "Mutated 'cx' -> 'cz' (changes entangling gate basis)."),
    )
    for old, new, desc in replacements:
        if old in qasm2_text:
            return qasm2_text.replace(old, new, 1), desc
    # Fallback: mutate any Hadamard gate.
    h_match = re.search(r"h (q\[\d+\];)", qasm2_text)
    if h_match:
        old_stmt = h_match.group(0)
        new_stmt = f"x {h_match.group(1)}"
        return (
            qasm2_text[: h_match.start()] + new_stmt + qasm2_text[h_match.end() :],
            f"Mutated '{old_stmt}' -> '{new_stmt}'.",
        )
    raise ValueError("Could not find a mutable gate in Circuit_0 OpenQASM 2.0.")


# --- Adversarial Action handlers -------------------------------------------------------------------------------


def _prepare_context(inputs: Mapping[str, Any], steps: Sequence[str]):
    source = inputs["source"]
    strategy = _normalize_strategy(inputs["release_strategy"])
    budget = _resolve_budget(inputs["qubit_budget"])
    rewrites = "rewrites" in steps
    schedule_release = "schedule_release" in steps
    comp = compile_program(source, rewrites=rewrites)
    roundtrip_mlir(comp.mlir_post)
    _, mlir_reg = _compile_reg_stage(
        comp.mlir_post,
        schedule_release=schedule_release,
        strategy=strategy,
        budget=budget,
    )
    return source, comp.mlir_pre, comp.mlir_post, mlir_reg


def _action_tamper_indep(
    inputs: dict[str, Any], steps: list[str], payload: dict[str, Any]
) -> Sequence[Any]:
    del payload
    source = inputs["source"]
    rewrites = "rewrites" in steps
    comp = compile_program(source, rewrites=rewrites)
    base_cert = certify(source, comp.mlir_pre, comp.mlir_post)
    bad_post, desc = _tamper_mlir_post(comp.mlir_post)
    roundtrip_mlir(bad_post)
    tampered_cert = certify(source, comp.mlir_pre, bad_post)
    return (
        Metrics(
            (
                Card("Baseline MLIR_post", "CERTIFIED" if base_cert.certified else "REJECTED", base_cert.message, tone="good" if base_cert.certified else "bad"),
                Card("Tampered MLIR_post", "CERTIFIED" if tampered_cert.certified else "REJECTED", "spec-validator --certify", tone="good" if tampered_cert.certified else "bad"),
            ),
            columns=2,
        ),
        Note(
            f"{desc} Validator verdict: {tampered_cert.message}",
            "bad" if not tampered_cert.certified else "good",
        ),
        Diff.of(comp.mlir_post, bad_post, "Certified MLIR_post", "Tampered MLIR_post"),
    )


def _action_tamper_release(
    inputs: dict[str, Any], steps: list[str], payload: dict[str, Any]
) -> Sequence[Any]:
    del payload
    source, mlir_pre, mlir_post, mlir_reg = _prepare_context(inputs, steps)
    base_cert = certify_reg(source, mlir_pre, mlir_post, mlir_reg)
    bad_reg, desc = _tamper_mlir_release(mlir_reg)
    roundtrip_reg(bad_reg)
    tampered_cert = certify_reg(source, mlir_pre, mlir_post, bad_reg)
    return (
        Metrics(
            (
                Card("Baseline MLIR_reg", "CERTIFIED" if base_cert.certified else "REJECTED", base_cert.message, tone="good" if base_cert.certified else "bad"),
                Card("Tampered MLIR_reg", "CERTIFIED" if tampered_cert.certified else "REJECTED", "spec-validator --certify-reg", tone="good" if tampered_cert.certified else "bad"),
            ),
            columns=2,
        ),
        Note(
            f"{desc} Validator verdict: {tampered_cert.message}",
            "bad" if not tampered_cert.certified else "good",
        ),
        Diff.of(mlir_reg, bad_reg, "Certified MLIR_reg", "Tampered MLIR_reg (premature release)"),
    )


def _action_tamper_width(
    inputs: dict[str, Any], steps: list[str], payload: dict[str, Any]
) -> Sequence[Any]:
    del payload
    source, mlir_pre, mlir_post, mlir_reg = _prepare_context(inputs, steps)
    base_cert = certify_reg(source, mlir_pre, mlir_post, mlir_reg)
    bad_reg, desc = _tamper_mlir_width(mlir_reg)
    roundtrip_reg(bad_reg)
    tampered_cert = certify_reg(source, mlir_pre, mlir_post, bad_reg)
    return (
        Metrics(
            (
                Card("Baseline MLIR_reg", "CERTIFIED" if base_cert.certified else "REJECTED", base_cert.message, tone="good" if base_cert.certified else "bad"),
                Card("Tampered MLIR_reg", "CERTIFIED" if tampered_cert.certified else "REJECTED", "spec-validator --certify-reg", tone="good" if tampered_cert.certified else "bad"),
            ),
            columns=2,
        ),
        Note(
            f"{desc} Validator verdict: {tampered_cert.message}",
            "bad" if not tampered_cert.certified else "good",
        ),
        Diff.of(mlir_reg, bad_reg, "Certified MLIR_reg", "Tampered MLIR_reg (narrowed bitwidth)"),
    )


def _action_tamper_gate(
    inputs: dict[str, Any], steps: list[str], payload: dict[str, Any]
) -> Sequence[Any]:
    del payload
    source, mlir_pre, mlir_post, mlir_reg = _prepare_context(inputs, steps)
    qasm2_text = emit_circuit(mlir_reg)
    roundtrip_circuit(qasm2_text)
    base_cert = certify_circuit(source, mlir_pre, mlir_post, mlir_reg, qasm2_text)
    bad_qasm, desc = _tamper_qasm_gate(qasm2_text)
    tampered_cert = certify_circuit(source, mlir_pre, mlir_post, mlir_reg, bad_qasm)

    backend = get_circuit_backend("pyzx")
    pyzx_card: Card
    pyzx_note = ""
    if backend.available():
        equiv = backend.verify_equiv(qasm2_text, bad_qasm)
        pyzx_card = Card(
            "PyZXQiskitBackend",
            "EQUIVALENT" if equiv.equivalent else "MISMATCH",
            f"trusted_in_coq={equiv.trusted_in_coq} ({equiv.method})",
            tone="good" if equiv.equivalent else "bad",
        )
        pyzx_note = f" PyZX+Qiskit check: {equiv.details}"
    else:
        pyzx_card = Card("PyZXQiskitBackend", "UNAVAILABLE", "trusted_in_coq=False", tone="muted")

    return (
        Metrics(
            (
                Card("Baseline Circuit_0", "CERTIFIED" if base_cert.certified else "REJECTED", base_cert.message, tone="good" if base_cert.certified else "bad"),
                Card("Tampered Circuit_0", "CERTIFIED" if tampered_cert.certified else "REJECTED", "spec-validator --certify-circuit", tone="good" if tampered_cert.certified else "bad"),
                pyzx_card,
            ),
            columns=3,
        ),
        Note(
            f"{desc} Validator verdict: {tampered_cert.message}.{pyzx_note}",
            "bad" if not tampered_cert.certified else "good",
        ),
        Diff.of(qasm2_text, bad_qasm, "Certified Circuit_0", "Tampered Circuit_0"),
    )


# --- Main Demo run() -------------------------------------------------------------------------------------------


def _run(inputs: dict[str, Any], steps: list[str]) -> Result:
    source = inputs["source"]
    if not source.strip():
        return Result(error=SourceError("Enter a v3 program or pick a curated preset on the left."))

    strategy = _normalize_strategy(inputs["release_strategy"])
    budget = _resolve_budget(inputs["qubit_budget"])
    rewrites = "rewrites" in steps
    schedule_release = "schedule_release" in steps
    optimize_circuit = "optimize_circuit" in steps

    # --- Stage 1: Source v3 & S3 Elaboration ---
    canonical_src = roundtrip_src(source)
    comp = compile_program(source, rewrites=rewrites)
    pre_counts = _count_ops(comp.mlir_pre)
    post_counts = _count_ops(comp.mlir_post)

    stage1 = Stage(
        id="elaborate",
        name="1. Source & S3 Elaboration",
        summary="Canonical v3 round-trip and universally proved Isabelle elaboration into generic MLIR_pre.",
        blocks=(
            Metrics(
                (
                    Card("S3 Proof Coverage", "Universal", "Isabelle ElaborateProofs", tone="good"),
                    Card("MLIR_pre vdist ops", str(sum(v for k, v in pre_counts.items() if k.startswith("vdist."))), f"{pre_counts.get('vdist.instance', 0)} instance op(s)"),
                    Card("MLIR_pre memref ops", str(sum(v for k, v in pre_counts.items() if k.startswith("memref."))), "eliminated by mem2reg"),
                    Card("Active passes", str(len(comp.passes)), " → ".join(comp.passes), tone="accent"),
                ),
            ),
            Columns(
                (
                    (Code.of(source.rstrip(), title="Input source (v3)"),),
                    (Code.of(canonical_src.rstrip(), title="Canonical source (spec-validator --roundtrip-src)"),),
                )
            ),
            Code.of(comp.mlir_pre.rstrip(), title="MLIR_pre (generic dialect output)"),
            Note(
                "S3 proves universal static-typing soundness for Elaborate and ResolveInstances "
                "in Isabelle/HOL (ElaborateProofs). Every subsequent compiler pass is untrusted "
                "and independently certified against this elaborated form.",
                "muted",
            ),
        ),
    )

    # --- Stage 2: Pre-Circuit MLIR Optimisations & Certification ---
    roundtrip_mlir(comp.mlir_post)
    cert_post = certify(source, comp.mlir_pre, comp.mlir_post)
    vdist_pre = sum(v for k, v in pre_counts.items() if k.startswith("vdist."))
    vdist_post = sum(v for k, v in post_counts.items() if k.startswith("vdist."))
    memref_post = sum(v for k, v in post_counts.items() if k.startswith("memref."))

    stage2 = Stage(
        id="optimize",
        name="2. MLIR Optimisations & Certify",
        summary="Switchable pre-circuit MLIR pass spine certified by Isabelle spec-validator --certify.",
        failed=not cert_post.certified,
        blocks=(
            Metrics(
                (
                    Card(
                        "spec-validator --certify",
                        "CERTIFIED" if cert_post.certified else "REJECTED",
                        cert_post.message,
                        tone="good" if cert_post.certified else "bad",
                    ),
                    Card("vdist ops", f"{vdist_pre} → {vdist_post}", "after pre-circuit spine"),
                    Card("memref ops", f"{memref_post}", "alloca/load/store remaining"),
                    Card(
                        "--vdist-rewrites",
                        "ON" if rewrites else "OFF",
                        "algebraic + commutative CSE",
                        tone="accent" if rewrites else "muted",
                    ),
                ),
            ),
            Note(
                "Certification verifies a symbolic RV DAG bijection (π) between MLIR_pre and "
                "MLIR_post, preserving variable correlation (b = a), explicit independence "
                "(b = <...>), and strict value-local failure semantics (e.g. 0 * (1 / a) cannot "
                "be rewritten to 0 because division by zero remains observable).",
                "good" if cert_post.certified else "bad",
            ),
            Diff.of(
                comp.mlir_pre.rstrip(),
                comp.mlir_post.rstrip(),
                before_title="MLIR_pre (elaborated)",
                after_title="MLIR_post (optimized)",
            ),
            Action(
                label="Tamper independence / op (MLIR_post)",
                action="tamper_indep",
                payload={},
                hint="Live soundness check: collapses two vdist.dist draws (or corrupts an op) and calls spec-validator --certify.",
            ),
        ),
    )

    # --- Stage 3: S2 Register Lowering, Interval Bitwidths & vreg.release Pool Timeline ---
    try:
        reg_passes, mlir_reg = _compile_reg_stage(
            comp.mlir_post,
            schedule_release=schedule_release,
            strategy=strategy,
            budget=budget,
        )
    except (PipelineError, ParseError, ElaborationError, ValueError) as exc:
        stage3 = Stage(
            id="registers",
            name="3. S2 Register Lowering (vreg)",
            summary="Finite-width signed interval lowering and reversible qubit pool management.",
            failed=True,
            blocks=(Note(f"S2 register lowering failed: {exc}", "bad"),),
        )
        return Result(stages=(stage1, stage2, stage3))

    cert_reg = certify_reg(source, comp.mlir_pre, comp.mlir_post, mlir_reg)
    pool_qubits, vreg_ops = _parse_vreg_ir(mlir_reg)
    release_count = sum(1 for entry in vreg_ops if entry["op"] == "release")
    budget_sub = f"budget cap = {budget}" if budget is not None else "unbounded budget"

    stage3 = Stage(
        id="registers",
        name="3. S2 Register Lowering (vreg)",
        summary="Interval bitwidth inference, reversible vreg.release scheduling, and physical qubit pool reuse.",
        failed=not cert_reg.certified,
        blocks=(
            Metrics(
                (
                    Card(
                        "spec-validator --certify-reg",
                        "CERTIFIED" if cert_reg.certified else "REJECTED",
                        cert_reg.message,
                        tone="good" if cert_reg.certified else "bad",
                    ),
                    Card("Physical qubit pool", str(pool_qubits), budget_sub),
                    Card(
                        "vreg.release events",
                        str(release_count),
                        f"strategy={strategy}" if schedule_release else "scheduling disabled",
                        tone="accent" if release_count > 0 else "muted",
                    ),
                    Card(
                        "S2 passes",
                        str(len(reg_passes)),
                        " → ".join(p.split("{", 1)[0] for p in reg_passes),
                    ),
                ),
            ),
            _build_qubit_pool_grid(pool_qubits, vreg_ops),
            _build_vreg_stats_table(vreg_ops),
            Code.of(mlir_reg.rstrip(), title="MLIR_reg (generic vreg dialect)"),
            Columns(
                (
                    (
                        Action(
                            label="Tamper release (premature vreg.release)",
                            action="tamper_release",
                            payload={},
                            hint="Inserts an unsafe vreg.release on a live register and runs spec-validator --certify-reg.",
                        ),
                    ),
                    (
                        Action(
                            label="Tamper bitwidth (narrow by 1 bit)",
                            action="tamper_width",
                            payload={},
                            hint="Shrinks a register width by 1 bit (signed overflow) and runs spec-validator --certify-reg.",
                        ),
                    ),
                )
            ),
        ),
    )

    # --- Stage 4: S4 Verified Circuit_0 & Pass 1 PyZX+Qiskit Verification ---
    try:
        qasm2_text = emit_circuit(mlir_reg)
        roundtrip_circuit(qasm2_text)
    except (ElaborationError, ParseError) as exc:
        stage4 = Stage(
            id="circuit",
            name="4. S4 Circuit_0 & PyZX Pass 1",
            summary="Isabelle-verified OpenQASM 2.0 Circuit_0 emission and Pass 1 optimization.",
            failed=True,
            blocks=(
                Note(
                    f"Circuit_0 emission stopped: {exc}. "
                    "Stages 1–3 remain CERTIFIED; OpenQASM 2.0 emission currently supports "
                    "exact power-of-two uniform ranges without angle synthesis.",
                    "bad",
                ),
            ),
        )
        return Result(stages=(stage1, stage2, stage3, stage4))

    cert_circ = certify_circuit(source, comp.mlir_pre, comp.mlir_post, mlir_reg, qasm2_text)
    backend = get_circuit_backend("pyzx")
    base_metrics: Optional[CircuitMetrics] = None
    opt_metrics: Optional[CircuitMetrics] = None
    optimized_qasm2: Optional[str] = None
    equiv_card = Card("PyZXQiskitBackend equiv", "OFF", "trusted_in_coq=False (toggle step to run)", tone="muted")
    equiv_note = (
        "Pass 1 uses PyZXQiskitBackend (unverified Python, trusted_in_coq=False) over the "
        "identical OpenQASM 2.0 Circuit_0 seam reserved for Pass 2 Coq-extracted VOQC "
        "(VOQCBackend, trusted_in_coq=True)."
    )
    equiv_failed = False

    if backend.available():
        base_metrics = backend.metrics(qasm2_text)
        if optimize_circuit:
            opt_res = backend.optimize(qasm2_text)
            optimized_qasm2 = opt_res.qasm2
            opt_metrics = opt_res.metrics_after
            equiv = backend.verify_equiv(qasm2_text, optimized_qasm2)
            equiv_failed = not equiv.equivalent
            equiv_card = Card(
                "PyZXQiskitBackend equiv",
                "EQUIVALENT" if equiv.equivalent else "MISMATCH",
                f"trusted_in_coq={equiv.trusted_in_coq} · {equiv.method}",
                tone="good" if equiv.equivalent else "bad",
            )
            equiv_note = f"{equiv.details} {equiv_note}"

    qasm_block: Any
    ascii_options: list[Option] = []
    if optimized_qasm2 is not None:
        qasm_block = Diff.of(
            qasm2_text.rstrip(),
            optimized_qasm2.rstrip(),
            before_title="Circuit_0 (Isabelle-verified OpenQASM 2.0)",
            after_title="Circuit_opt (PyZX Pass 1)",
        )
        ascii_options.append(
            Option(
                id="ascii_c0",
                label="ASCII diagram (Circuit_0)",
                blocks=(Code.of(_render_qiskit_ascii(qasm2_text), title="Qiskit text draw — Circuit_0"),),
            )
        )
        ascii_options.append(
            Option(
                id="ascii_opt",
                label="ASCII diagram (Circuit_opt)",
                blocks=(Code.of(_render_qiskit_ascii(optimized_qasm2), title="Qiskit text draw — Circuit_opt"),),
            )
        )
    else:
        qasm_block = Code.of(qasm2_text.rstrip(), title="Circuit_0 (Isabelle-verified OpenQASM 2.0)")
        ascii_options.append(
            Option(
                id="ascii_c0",
                label="ASCII diagram (Circuit_0)",
                blocks=(Code.of(_render_qiskit_ascii(qasm2_text), title="Qiskit text draw — Circuit_0"),),
            )
        )

    stage4_blocks: list[Any] = [
        Metrics(
            (
                Card(
                    "spec-validator --certify-circuit",
                    "CERTIFIED" if cert_circ.certified else "REJECTED",
                    cert_circ.message,
                    tone="good" if cert_circ.certified else "bad",
                ),
                equiv_card,
                Card("Pass 2 VOQC seam", "Reserved", "VOQCBackend (trusted_in_coq=True)", tone="muted"),
            ),
            columns=3,
        ),
    ]
    if base_metrics is not None:
        stage4_blocks.append(Metrics(_circuit_metric_cards(base_metrics, opt_metrics)))
    stage4_blocks.append(Note(equiv_note, "bad" if equiv_failed else "muted"))
    stage4_blocks.append(
        Switcher(
            name="circuit_view",
            options=(
                Option(id="qasm", label="OpenQASM 2.0", blocks=(qasm_block,)),
                *ascii_options,
            ),
        )
    )
    stage4_blocks.extend(
        _build_distribution_blocks(
            qasm2_text,
            base_metrics.qubits if base_metrics is not None else None,
        )
    )
    stage4_blocks.append(
        Action(
            label="Tamper gate (Circuit_0)",
            action="tamper_gate",
            payload={},
            hint="Mutates a gate in Circuit_0 and runs BOTH spec-validator --certify-circuit and PyZXQiskitBackend.verify_equiv live.",
        )
    )

    stage4 = Stage(
        id="circuit",
        name="4. S4 Circuit_0 & PyZX Pass 1",
        summary="Verified OpenQASM 2.0 Circuit_0, Qiskit ASCII diagram, Born-rule readout, and Pass 1 PyZX optimization.",
        failed=(not cert_circ.certified) or equiv_failed,
        blocks=tuple(stage4_blocks),
    )
    return Result(stages=(stage1, stage2, stage3, stage4))


def build_demo() -> Demo:
    """Construct the interactive supervisor walkthrough ``Demo``."""
    return Demo(
        title="Verified Pre-Circuit Quantum Compiler Walkthrough",
        description=(
            "Step through S3 elaboration, MLIR optimization certification, S2 finite-width "
            "register lowering with vreg.release pool reuse, and S4 OpenQASM 2.0 Circuit_0 "
            "with live adversarial tamper checks."
        ),
        run=_run,
        inputs=(
            Text(
                id="source",
                label="Program (v3 source)",
                rows=6,
                default=_DEFAULT_SOURCE,
                hint="Edit the v3 program directly or choose a curated thesis preset above.",
            ),
            Text(
                id="release_strategy",
                label="Release strategy",
                rows=1,
                default="eager",
                hint="Either 'eager' (release immediately on last use) or 'lazy' (release only when qubit budget demands).",
            ),
            Number(
                id="qubit_budget",
                label="Qubit budget (0 = unbounded)",
                default=0,
                low=0,
                high=64,
                hint="Optional positive physical qubit pool cap for S2 register lowering.",
            ),
        ),
        cases=_CURATED_CASES,
        steps=_STEPS,
        workflow=True,
        actions={
            "tamper_indep": _action_tamper_indep,
            "tamper_release": _action_tamper_release,
            "tamper_width": _action_tamper_width,
            "tamper_gate": _action_tamper_gate,
        },
        cases_label="Thesis Presets",
        steps_label="Pipeline Passes",
        theme=_THEME,
        port=8000,
    )


if __name__ == "__main__":
    serve(build_demo())
