# GameTheoryLib Papers Archive

[![Browse Live Archive](https://img.shields.io/badge/Live%20Archive-gametheorylib.github.io%2Fpapers-4d227a)](https://gametheorylib.github.io/papers/)
[![Main Library](https://img.shields.io/badge/Library-gametheorylib.org-9c1963)](https://gametheorylib.org/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-475569)](LICENSE)

Community archive of **version-pinned Lean 4 paper formalizations** built on [GameTheoryLib](https://gametheorylib.org/).

Each paper lives in its own self-contained folder under `papers/<Key>/` with its own `lakefile.toml` and `lean-toolchain`, so archived formalizations stay permanently reproducible without breaking when main `GameTheoryLib` evolves.

Every archived paper publishes:
- an interactive **Formalization Audit Report** (`AUDIT_REPORT.html`) with scorecard, modeling assumptions, collapsible Lean witnesses, `#print axioms`, and AI/human provenance,
- an interactive **Classical Lean Blueprint Dependency Graph** (`dep_graph.html` + `dep_graph.svg`),
- a referee-ready **LaTeX / PDF Audit Report** (`AUDIT_REPORT.tex` / `AUDIT_REPORT.pdf`), and
- a **Blind LaTeX Audit** (`BLIND_AUDIT.md`) checking semantic alignment between Lean definitions and the published paper.

## Archived papers

| Key | Paper | Audit Report | Blueprint Graph | Lean Source |
|---|---|---|---|---|
| **MS96b** | D. Monderer & L. S. Shapley, *Fictitious Play Property for Games with Identical Interests* (JET, 1996) | [HTML](https://gametheorylib.org/papers/MS96b/AUDIT_REPORT.html) · [PDF](https://gametheorylib.org/papers/MS96b/AUDIT_REPORT.pdf) | [Interactive Graph](https://gametheorylib.org/papers/MS96b/dep_graph.html) | [`papers/MS96b/`](papers/MS96b/) |

*(Archived reports are mounted on the main site at `https://gametheorylib.org/papers/<Key>/` alongside [gametheorylib.org/papers.html](https://gametheorylib.org/papers.html), with a staging mirror at [gametheorylib.github.io/papers](https://gametheorylib.github.io/papers/).)*

## Submit your paper

Prefer not to manage your own GitHub repository or GitHub Pages? Submit your formalization here as a pull request adding `papers/<Key>/` — **reviewed by maintainers (never auto-merged)**.

1. Follow the [Formalize your paper guide](https://gametheorylib.org/formalize.html) to build your formalization with zero `sorry` (`-EhasSorry`), standard axioms only, and a concrete non-vacuity example.
2. Generate `README.md`, `AUDIT_REPORT.html`, `AUDIT_REPORT.tex`, and `dep_graph.html` using `GameTheoryLib`'s built-in `scripts/paper-report/generate.mjs` (see [`papers/MS96b/`](papers/MS96b/) as a live template).
3. Read [`CONTRIBUTING.md`](CONTRIBUTING.md), run `node scripts/validate-paper.mjs papers/<Key>`, and open a pull request — CI automatically compiles your folder and checks axioms before maintainer review.

*(Already hosting your paper in your own repository? Keep it there and click [List your paper](https://github.com/hassanmunif/GameTheoryLib/issues/new?template=list-paper.yml) on `GameTheoryLib` instead.)*
