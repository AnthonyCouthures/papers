## Paper submission (`papers/<Key>/`)

- **Paper:** <!-- Title, Authors, Venue / Year -->
- **DOI / arXiv / HAL URL:** <!-- https://... -->
- **Paper edition audited:** <!-- e.g., Published PDF / arXiv v2 -->
- **Folder key:** `papers/<Key>/`
- **Main theorem(s) formalized:** <!-- One-sentence summary -->
- **Notable findings (discrepancies, counterexamples, or strengthenings):** <!-- Brief list or "None" -->

## Verification checklist

- [ ] `lakefile.toml` pins a full 40-character `GameTheoryLib` commit SHA and sets `moreLeanArgs = ["-EhasSorry"]`
- [ ] `lake build` succeeds with zero `sorry`
- [ ] `lake env lean Check.lean` shows only standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
- [ ] Includes a concrete non-vacuity example (`provenance.nonVacuityWitness` in `paper.json`)
- [ ] `paper.json` documents `modelingAssumptions` and `provenance` (AI models / tooling, blind audit protocol, human review status, license)
- [ ] Statements are paraphrased in mathematical notation (no verbatim paywalled prose/figures copied)
- [ ] `AUDIT_REPORT.html`, `AUDIT_REPORT.tex`, `dep_graph.html`, `dep_graph.svg`, and `README.md` are generated via `paper-report/generate.mjs`
- [ ] `node scripts/validate-paper.mjs papers/<Key>` passes locally
- [ ] Licensed under Apache-2.0 (or compatible open-source license listed in `paper.json`)
