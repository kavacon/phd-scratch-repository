#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
BIGSTEP_DIR="$REPO_ROOT/code/formalisation/isabelle/big_step_rv_semantics"
OUT_DIR="$REPO_ROOT/code/build/experiment_spec_compiler"
OUT_BIN="$OUT_DIR/spec-validator"

export ML_OPTIONS="${ML_OPTIONS:---minheap 500 --maxheap 8192 --enablegcsharing}"
export ISABELLE_TOOL_JAVA_OPTIONS="${ISABELLE_TOOL_JAVA_OPTIONS:--Djava.awt.headless=true -Xms512m -Xmx2048m}"

if [[ -n "${ISABELLE:-}" ]]; then
  ISABELLE_BIN="$ISABELLE"
elif [[ -x "/home/student.unimelb.edu.au/ckavadias/opt/Isabelle2026/bin/isabelle" ]]; then
  ISABELLE_BIN="/home/student.unimelb.edu.au/ckavadias/opt/Isabelle2026/bin/isabelle"
elif command -v isabelle >/dev/null 2>&1; then
  ISABELLE_BIN="$(command -v isabelle)"
else
  echo "Error: cannot find Isabelle binary (set ISABELLE)" >&2
  exit 1
fi

POLYML_HOME="$("$ISABELLE_BIN" getenv -b POLYML_HOME)"
POLYC=""
for candidate in \
  "$POLYML_HOME/x86_64-linux/polyc" \
  "$POLYML_HOME/x86_64_32-linux/polyc" \
  "$POLYML_HOME/arm64-linux/polyc" \
  "$POLYML_HOME/x86_64-darwin/polyc" \
  "$POLYML_HOME/arm64-darwin/polyc"; do
  if [[ -x "$candidate" ]]; then
    POLYC="$candidate"
    break
  fi
done
if [[ -z "$POLYC" ]] && command -v polyc >/dev/null 2>&1; then
  POLYC="$(command -v polyc)"
fi
if [[ -z "$POLYC" ]]; then
  echo "Error: cannot find polyc under POLYML_HOME=$POLYML_HOME" >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

"$ISABELLE_BIN" build -v -j 1 -o threads=4 -o timeout=240 -d "$BIGSTEP_DIR" -D "$SCRIPT_DIR"
"$ISABELLE_BIN" export \
  -d "$BIGSTEP_DIR" \
  -d "$SCRIPT_DIR" \
  -O "$TMP_DIR/export" \
  -p 2 \
  -x 'Spec_Compiler_Validator.Export:**spec_validator.ML' \
  -n Spec_Compiler_Validator

EXPORTED_ML="$TMP_DIR/export/spec_validator.ML"
if [[ ! -f "$EXPORTED_ML" ]]; then
  echo "Error: expected exported file missing: $EXPORTED_ML" >&2
  exit 1
fi

cat "$EXPORTED_ML" "$SCRIPT_DIR/cli_main.sml" > "$TMP_DIR/spec_validator_main.sml"
mkdir -p "$OUT_DIR"

POLYML_LIBDIR="$(dirname "$POLYC")"
if [[ -f "$POLYML_LIBDIR/libgmp.so.10" && ! -e "$POLYML_LIBDIR/libgmp.so" ]]; then
  mkdir -p "$TMP_DIR/lib"
  ln -s "$POLYML_LIBDIR/libgmp.so.10" "$TMP_DIR/lib/libgmp.so"
  export LIBRARY_PATH="$TMP_DIR/lib${LIBRARY_PATH:+:$LIBRARY_PATH}"
fi

"$POLYC" -o "$OUT_BIN" "$TMP_DIR/spec_validator_main.sml"
chmod +x "$OUT_BIN"
echo "Built $OUT_BIN"
