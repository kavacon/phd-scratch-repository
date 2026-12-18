# THESIS_STRUCTURE.md — thesis-by-publication + LaTeX repo spec (Overleaf + Quantum article)

Areas of Interest: Compiler Design, Programming Languages, Quantum Programming
Date Added: March 20, 2026 6:54 PM (GMT+11)
Description: Repo/LaTeX structure spec for thesis-by-publication (paper-as-chapter), with naming conventions and conversion plan; intended to guide an agent setting up a GitHub+Overleaf-compatible repo.
Type: Notes

## Purpose

A markdown specification for structuring a PhD thesis-by-publication and a composable LaTeX + GitHub repository.

## THESIS_[STRUCTURE.md](http://STRUCTURE.md)

# Thesis-by-Publication Structure + Composable LaTeX Repo Spec (Paper-as-Chapter, Overleaf-ready)

## Goal

Create a PhD thesis-by-publication in LaTeX where:

- Each thesis chapter is split into a folder and multiple `.tex` files (one per logical section/subsection) for composability.
- Included-publication chapters (the “paper chapters”) are “paper-as-chapter”: the chapter is primarily the included publication, wrapped by minimal thesis-specific material to avoid duplication.
- Naming does not encode numbering (LaTeX numbering is dynamic).
- The repository is compatible with Overleaf (single root `main.tex`, no nonstandard build system required).
- Each publication can also be compiled as a standalone paper using a quantum journal article style (typically `quantumarticle` from the Quantum journal).

## Naming conventions (strict)

No numeric identifiers in directory or file names.

- Chapters: `thesis/chapters/chapt_{title_slug}/`
- Included-publication chapters: `thesis/chapters/chapt_pub_{unique_term}/`
- Chapter section files: `sec_{title_slug}.tex`
- Publications: `publications/publication_{unique_term}/`

Where:

- `{title_slug}` is a short lowercase slug using letters/numbers/underscores only.
- `{unique_term}` is a stable, distinctive identifier for a publication (never `1`, `2`, etc.).

Examples:

- `thesis/chapters/chapt_introduction/sec_motivation.tex`
- `thesis/chapters/chapt_pub_operations_model/preface.tex`
- `publications/publication_operations_model/sec_related_work.tex`

## Repository layout (agent-readable, Overleaf-compatible)

Top-level:

- `README.md`
- `THESIS_STRUCTURE.md`
- `preamble/` (Shared LaTeX configuration)
    - `packages.tex` (Global package imports, e.g., `import`, `booktabs`)
    - `macros.tex`
    - `bibliography.tex`
- `thesis/` (The main thesis project)
    - `main.tex` (thesis build entrypoint; Overleaf compiles this)
    - `frontmatter/`
        - `titlepage.tex`
        - `abstract.tex`
        - `declaration.tex`
        - `acknowledgements.tex`
        - `preface_publications.tex` (list of included publications + authorship notes)
    - `chapters/`
        - `chapt_introduction/`
        - `chapt_literature_review/`
        - `chapt_methodology/`
        - `chapt_pub_operations_model/`
        - `chapt_pub_language_design/`
        - `chapt_pub_compilation_dynamic_static/`
        - `chapt_results_evaluation/`
        - `chapt_study_implications/`
        - `chapt_future_directions_conclusion/`
- `publications/` (Standalone publication sources)
    - `publication_operations_model/`
        - `main.tex` (the standalone journal build entrypoint)
        - `content.tex` (the shared paper content)
        - `sec_{section_slug}.tex` (individual sections)
    - `publication_language_design/`
    - `publication_compilation_dynamic_static/`
    - `publication_qpl_systematic_review/`
- `reports/` (Thesis reports and reviews)
    - `report_pre_confirmation/`
        - `main.tex` (standalone report build entrypoint, self-contained)
    - `report_confirmation/`
- `figures/`
- `bib/references.bib`

## Paper-as-chapter rule (for the included-publication chapters)

For included-publication chapters:

- Do NOT re-explain the paper in long thesis prose sections.
- Keep the chapter wrapper limited to:
    - `preface.tex`: a brief chapter overview and publication metadata,
    - `contribution_statement.tex`: the authorship and contribution statement,
    - the included publication content, imported directly via `content.tex`,
    - `linking_commentary.tex`: a brief post-paper commentary and transition.

Detailed related work, definitions, methods, and results should live in the paper content rather than being duplicated outside it.

## Publication representation (dual-use)

Each included publication lives at:

- `publications/publication_{unique_term}/`
    - `main.tex` — the standalone journal build entrypoint, which includes `content.tex`.
    - `content.tex` — the shared paper content entrypoint, which includes the paper sections.
    - `sec_{section_slug}.tex` — individual paper sections.

The thesis chapter wrapper lives at:

- `thesis/chapters/chapt_pub_{unique_term}/`
    - `chapter.tex` — declares the chapter and inputs its components in
      reading order.
    - `preface.tex` — introduces the chapter's role in the thesis and
      records publication metadata, including citation, venue and status.
    - `contribution_statement.tex` — records authorship and contributions.
    - `linking_commentary.tex` — follows the paper, connecting its contribution to the thesis and providing a transition. It may also note relevant differences from the published version.

`chapter.tex` inputs the preface and contribution statement, uses `\subimport` to include the shared publication `content.tex`, and then inputs the linking commentary. 
The paper content remains in the publication directory; there is no separate copy or `include.tex` interface in the chapter wrapper.

The chapter-level preface does not replace the thesis-wide `frontmatter/preface_publications.tex`. Keep publication and contribution  information consistent between them.

Publication section files may be created as empty placeholders before they are finalised, for example `sec_introduction.tex` and `sec_related_work.tex`.

## Quantum article style (Quantum journal) + Overleaf compatibility

Agent instructions:

- For each `publications/publication_{unique_term}/`, ensure `main.tex` uses the Quantum journal article style (`quantumarticle`).
- Download/include the Quantum journal LaTeX template/style files in-repo (so Overleaf builds without external downloads). Place them under:
    - `latex_styles/quantum/` (or similar)
- Ensure the thesis build (`/main.tex`) and paper builds do not conflict:
    - keep paper-specific class/style files in `latex_styles/` and reference via relative paths.
    - keep macros shared in `preamble/macros.tex` and input them from both thesis and paper builds as appropriate.

## Shared preamble usage (packages.tex)

All LaTeX documents (thesis, publications, reports) should use the shared preamble files to avoid duplicating package imports:

- `preamble/packages.tex` — Common LaTeX packages used across all documents
- `preamble/macros.tex` — Custom macros and commands
- `preamble/bibliography.tex` — Common bibliography resources

Each document's `main.tex` should input these files using relative paths, then specify the bibliography resource directly:

For publications and reports (two levels deep, e.g. `publications/publication_foo/main.tex`):
```latex
\input{../../preamble/packages}
\input{../../preamble/macros}
\input{../../preamble/bibliography}
```

For the thesis (`thesis/main.tex`, one level deep):
```latex
\input{../preamble/packages}
\input{../preamble/macros}
\input{../preamble/bibliography}
```

Then use `\printbibliography` (not `\bibliography{}`) in the document body.

### Anonymous bibliography variants

`preamble/bibliography.tex` always loads `bib/references.bib`. It then uses the
`\ifanon` switch to load either `bib/anon_self_references.bib` for anonymous
builds or `bib/self_references.bib` for identified builds. Configure
`\anontrue` or `\anonfalse` in each document's `main.tex` before loading
`preamble/bibliography.tex`. The two self-reference files should preserve the
same citation keys so that `\cite{...}` commands remain unchanged between
builds.

## Reports and reviews (thesis milestones)

Reports and reviews are supplemental documents for thesis milestones (e.g., pre-confirmation, confirmation). Unlike publications, they are NOT imported into the thesis. They:

- Live under `reports/report_{unique_term}/`
- Contain a single `main.tex` (self-contained, no `content.tex` split)
- Use the shared preamble (`preamble/packages.tex`, etc.)
- Can share references and macros with the thesis and publications
- Are compiled independently via the build script: `./build.sh report_pre_confirmation`

Naming convention: `reports/report_{unique_term}/` (no numeric identifiers).

### Report `main.tex` template

```latex
\documentclass{article}

\input{../../preamble/packages}
\input{../../preamble/macros}
\input{../../preamble/bibliography}

\begin{document}

\title{Report Title}
\author{Your Name}

\maketitle

% Report content goes here directly

\printbibliography

\end{document}
```

## Build script (`build.sh`)

The repo includes a `build.sh` script that compiles LaTeX documents using `pdflatex` and `biber`. It handles the working directory correctly so all relative paths resolve properly.

### Usage

```bash
./build.sh <target>
```

### Available targets

- `thesis` — Compiles the main thesis
- `publication_{unique_term}` — Compiles a standalone publication
- `report_{unique_term}` — Compiles a standalone report

Run `./build.sh` without arguments to see all available targets.

### How it works

1. Sets the `SOURCE_DIR` based on the target:
   - `thesis` → `thesis/`
   - `publication_*` → `publications/<target>/`
   - `report_*` → `reports/<target>/`

2. Changes to `SOURCE_DIR` so all relative `\input{}` and `\include{}` paths resolve correctly

3. Runs `pdflatex` → `biber` → `pdflatex` → `pdflatex` (standard LaTeX + biblatex workflow)

4. Writes the final `main.pdf` to `SOURCE_DIR/build/` (via `pdflatex -output-directory`); auxiliary files (`*.aux`, `*.log`, `*.bbl`, etc.) remain in the build directory and are not cleaned up

### Bibliography backend detection

The script detects whether to use `bibtex` or `biber` by checking for biblatex commands in the `main.tex` file:
- If `\addbibresource`, `\printbibliography` or `preamble/bibliography` is found → uses `biber`
- Otherwise → uses `bibtex`

## Chapter folder template

A regular chapter folder contains:

- `chapter.tex` — declares `\chapter{...}` and inputs the chapter sections.
- `sec_{title_slug}.tex` — section files, without numbering in filenames.

An included-publication chapter contains:

- `chapter.tex`
- `preface.tex`
- `contribution_statement.tex`
- `linking_commentary.tex`

Its `chapter.tex` imports the shared publication content directly between the contribution statement and linking commentary. 
In all chapters,`chapter.tex` explicitly lists inputs in the intended reading order.

## Main include order (high level)

`main.tex` should:

- input preamble
- input frontmatter (roman numbering)
- input chapters (arabic numbering)
- bibliography
- appendices (optional)

---

# Thesis-level literature review chapter (Option 1)

Add a dedicated narrative chapter:

Folder: `thesis/chapters/chapt_literature_review/`

Suggested section files:

- `sec_overview.tex`
- `sec_quantum_computing_foundations.tex`
- `sec_quantum_programming_languages.tex`
- `sec_hybrid_quantum_classical_models.tex`
- `sec_quantum_compilation_and_irs.tex`
- `sec_accessibility_portability_usability.tex`
- `sec_synthesis_gap_and_requirements.tex`

---

# Conversion instructions (for later agent enactment)

This repo is designed so an agent can later convert the included-publication chapters from “paper-as-chapter” into “paper + extended thesis treatment” without imposing numeric filenames.

## Conversion goal

Add thesis-only material (extra background, expanded proofs, extra experiments, extended discussion) around the included paper content, while keeping:

- `publications/publication_{unique_term}/` as the stable “paper text”
- `thesis/chapters/chapt_pub_{unique_term}/chapter.tex` as the chapter entrypoint, with the shared paper content imported directly.

## Agent-enactable mechanical steps (per included-publication chapter)

For each included-publication chapter folder (named `chapt_pub_{unique_term}`):

1) Add new thesis-only section files (no numbering; name by title):

- `sec_extra_background_or_notation.tex` (optional)
- `sec_extended_methods_or_proofs.tex` (optional)
- `sec_extended_results_or_ablations.tex` (optional)
- `sec_postpaper_discussion.tex` (optional)

2) Update the chapter's `chapter.tex` to input components in a revised order:

- preface: chapter overview and publication metadata
- contribution statement
- optional extra background or notation
- included publication, directly imported from the publication's `content.tex`
- optional extended methods, proofs, results or discussion
- linking commentary and transition

3) Avoid duplication:

- Keep `linking_commentary.tex` structural and brief.
- Put new detail only into the new thesis-only `sec_*.tex` files, not into the paper content.

## Optional formatting toggles (only if needed later)

If you must compile the same `paper_content` both standalone and inside the thesis with different formatting, an agent may introduce a boolean (e.g., `\newif\ifthesis`) in `preamble/macros.tex` and conditionally include formatting differences. Avoid this unless required.