#!/usr/bin/env node
/**
 * Build the static GitHub Pages archive site (`_site/`) from `papers/<Key>/`.
 *
 * Publishes:
 *   _site/index.html                   — Searchable archive landing page
 *   _site/.nojekyll                    — Disables Jekyll processing
 *   _site/<Key>/AUDIT_REPORT.html      — Interactive Formalization Audit Report
 *   _site/<Key>/dep_graph.html         — Interactive Classical Blueprint Graph
 *   _site/<Key>/dep_graph.svg          — Static SVG blueprint graph
 *   _site/<Key>/AUDIT_REPORT.pdf       — Compiled referee PDF (if present)
 *   _site/<Key>/AUDIT_REPORT.tex       — LaTeX source (if present)
 *   _site/<Key>/BLIND_AUDIT.md         — Blind LaTeX audit (if present)
 */
import { copyFileSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { parseArgs } from 'node:util'

const { values } = parseArgs({
  options: {
    out: { type: 'string', short: 'o', default: '_site' },
  },
})

const repoRoot = resolve(import.meta.dirname, '..')
const papersDir = join(repoRoot, 'papers')
const outDir = resolve(repoRoot, values.out)
const archiveRepo = 'https://github.com/GameTheoryLib/papers'

const esc = s => String(s ?? '')
  .replaceAll('&', '&amp;')
  .replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;')
  .replaceAll('"', '&quot;')
  .replaceAll("'", '&#39;')

const WEB_ASSETS = [
  'AUDIT_REPORT.html',
  'AUDIT_REPORT.pdf',
  'AUDIT_REPORT.tex',
  'dep_graph.html',
  'dep_graph.svg',
  'dep_graph.dot',
  'BLIND_AUDIT.md',
  'README.md',
]

rmSync(outDir, { recursive: true, force: true })
mkdirSync(outDir, { recursive: true })
writeFileSync(join(outDir, '.nojekyll'), '', 'utf8')

const entries = []
for (const key of readdirSync(papersDir).sort()) {
  const dir = join(papersDir, key)
  if (!statSync(dir).isDirectory()) continue
  const manifestPath = join(dir, 'paper.json')
  if (!existsSync(manifestPath)) continue

  const m = JSON.parse(readFileSync(manifestPath, 'utf8'))
  const dest = join(outDir, key)
  mkdirSync(dest, { recursive: true })
  for (const f of WEB_ASSETS) {
    if (existsSync(join(dir, f))) copyFileSync(join(dir, f), join(dest, f))
  }

  const counts = { proved: 0, fixed: 0, counterexample: 0, out_of_scope: 0 }
  for (const r of m.results ?? []) {
    counts[r.status in counts ? r.status : 'proved']++
  }
  const findings = m.errata ?? m.findings ?? []
  let discrepancies = 0
  let strengthenings = 0
  for (const f of findings) {
    if (f.kind === 'strengthening') strengthenings++
    else if (f.kind !== 'omitted_case') discrepancies++
  }

  entries.push({
    key,
    manifest: m,
    counts,
    discrepancies,
    strengthenings,
    findings,
    hasPdf: existsSync(join(dir, 'AUDIT_REPORT.pdf')),
  })
}

entries.sort((a, b) => (b.manifest.paper?.year ?? 0) - (a.manifest.paper?.year ?? 0) || a.key.localeCompare(b.key))

const totalProved = entries.reduce((s, e) => s + e.counts.proved + e.counts.fixed, 0)
const totalFindings = entries.reduce((s, e) => s + e.discrepancies + e.strengthenings, 0)

const cardsHtml = entries.map(e => {
  const m = e.manifest
  const p = m.paper ?? {}
  const prov = m.provenance ?? {}
  const venue = [
    p.journal || p.booktitle,
    p.volume ? `${p.volume}${p.number ? `(${p.number})` : ''}` : null,
    p.pages || p.articleNumber,
    p.year ? `(${p.year})` : null,
  ].filter(Boolean).join(', ')

  const pills = [
    `<span class="pill pill-good"><strong>${e.counts.proved}</strong> proved</span>`,
    e.counts.fixed ? `<span class="pill pill-fixed"><strong>${e.counts.fixed}</strong> fixed</span>` : '',
    e.counts.counterexample ? `<span class="pill pill-counter"><strong>${e.counts.counterexample}</strong> counterexample${e.counts.counterexample === 1 ? '' : 's'}</span>` : '',
    e.strengthenings ? `<span class="pill pill-strength"><strong>${e.strengthenings}</strong> strengthening${e.strengthenings === 1 ? '' : 's'}</span>` : '',
    e.counts.out_of_scope ? `<span class="pill pill-scope"><strong>${e.counts.out_of_scope}</strong> out of scope</span>` : '',
  ].filter(Boolean).join('')

  const highlights = e.findings.slice(0, 3).map(f => {
    const icon = f.kind === 'counterexample' ? '❌' : (f.kind === 'strengthening' ? '✨' : '🔧')
    return `<li>${icon} <strong>${esc(f.title)}</strong> <span class="muted">(${esc(f.paperRef ?? '')})</span></li>`
  }).join('')

  const searchText = [
    e.key, p.title, ...(p.authors ?? []), venue, m.formalizer,
    ...(m.libraryNodes ?? []).map(n => typeof n === 'string' ? n : `${n.id} ${n.label}`),
  ].filter(Boolean).join(' ').toLowerCase()

  return `<article class="paper-card" data-search="${esc(searchText)}">
    <div class="card-top">
      <span class="paper-key">${esc(e.key)}${venue ? ` · ${esc(venue)}` : ''}</span>
      <span class="meta-pills">
        <span class="pill pill-meta">Lean v${esc(m.lean ?? '4.36.0')}</span>
        ${prov.auditDate ? `<span class="pill pill-meta">Audited ${esc(prov.auditDate)}</span>` : ''}
        ${prov.license ? `<span class="pill pill-meta">${esc(prov.license)}</span>` : ''}
      </span>
    </div>
    <h2><a href="${esc(e.key)}/AUDIT_REPORT.html">${esc(p.title ?? m.title ?? e.key)}</a></h2>
    <p class="authors">${esc((p.authors ?? []).join(' · '))}${m.formalizer ? ` · Formalized by <strong>${esc(m.formalizer)}</strong>` : ''}</p>
    <div class="score-row">${pills}</div>
    ${highlights ? `<ul class="highlights">${highlights}</ul>` : ''}
    ${prov.formalizerModel || prov.blindAuditModel ? `<p class="prov-line"><strong>Provenance:</strong> ${[
      prov.formalizerModel && `Formalization: ${esc(prov.formalizerModel)}`,
      prov.blindAuditModel && `Blind audit: ${esc(prov.blindAuditModel)}`,
      prov.humanReviewedBy && `Reviewed by: ${esc(prov.humanReviewedBy)}`,
    ].filter(Boolean).join(' · ')}</p>` : ''}
    <div class="card-actions">
      <a class="btn btn-primary" href="${esc(e.key)}/AUDIT_REPORT.html">Audit Report</a>
      <a class="btn" href="${esc(e.key)}/dep_graph.html">Blueprint Graph</a>
      ${e.hasPdf ? `<a class="btn" href="${esc(e.key)}/AUDIT_REPORT.pdf">PDF Report</a>` : ''}
      <a class="btn" href="${archiveRepo}/tree/main/papers/${esc(e.key)}" target="_blank" rel="noopener">Lean Source ↗</a>
      ${p.doi ? `<a class="btn" href="https://doi.org/${esc(p.doi)}" target="_blank" rel="noopener">Paper DOI ↗</a>` : (p.url ? `<a class="btn" href="${esc(p.url)}" target="_blank" rel="noopener">Preprint ↗</a>` : '')}
    </div>
  </article>`
}).join('\n')

const html = `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>GameTheoryLib Papers Archive</title>
  <meta name="description" content="Community archive of version-pinned Lean 4 paper formalizations built on GameTheoryLib, with interactive Audit Reports and Classical Blueprint Dependency Graphs.">
  <style>
    :root {
      --bg: #ffffff; --surface: #ffffff; --paper: #fcf9fb; --paper-alt: #f5f0f5;
      --ink: #16131c; --muted: #524b5c; --line: #e4dae2; --line-strong: #cbbbc8;
      --plum: #4d227a; --accent: #9c1963; --wash-plum: #f0eaf7;
      --good: #146c43; --good-bg: #eaf7f0; --good-line: #a7dfc0;
      --strength: #0f766e; --strength-bg: #e6f7f5; --strength-line: #99e2d8;
      --fixed: #9a4708; --fixed-bg: #fef7e0; --fixed-line: #f3d27a;
      --counter: #a61439; --counter-bg: #fff0f3; --counter-line: #f6b2c2;
      --scope: #475569; --scope-bg: #f1f5f9; --scope-line: #cbd5e1;
      --sans: 'Inter', -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
      --mono: 'Cascadia Mono', Consolas, 'SFMono-Regular', Menlo, monospace;
    }
    :root[data-theme="dark"] {
      color-scheme: dark;
      --bg: #131017; --surface: #1e1925; --paper: #18141d; --paper-alt: #251f2c;
      --ink: #ece6ef; --muted: #b3a8ba; --line: #3a3142; --line-strong: #5a4d63;
      --plum: #c3a6f0; --accent: #f285bd; --wash-plum: #2e2340;
      --good: #7ae0a9; --good-bg: #153526; --good-line: #2f6d4c;
      --strength: #5eead4; --strength-bg: #123331; --strength-line: #276862;
      --fixed: #fcd34d; --fixed-bg: #3b2a0e; --fixed-line: #7a5418;
      --counter: #fda4af; --counter-bg: #401522; --counter-line: #8c2841;
      --scope: #cbd5e1; --scope-bg: #24212e; --scope-line: #4b465c;
    }
    * { box-sizing: border-box }
    body { margin: 0; font: 15.5px/1.6 var(--sans); background: var(--bg); color: var(--ink) }
    a { color: var(--accent); text-decoration: none }
    a:hover { text-decoration: underline }
    .wrap { width: min(1080px, 92vw); margin: 0 auto }
    .topbar { border-bottom: 1px solid var(--line); background: var(--surface) }
    .topbar-in { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 12px 0; flex-wrap: wrap }
    .brand { font: 700 1rem var(--sans); color: var(--plum) }
    .nav-links { display: flex; align-items: center; gap: 16px; flex-wrap: wrap; font-size: .9rem }
    .theme-btn { border: 1px solid var(--line-strong); background: var(--paper); color: var(--ink); border-radius: 6px; padding: 5px 10px; font: 600 .8rem var(--sans); cursor: pointer }
    .hero { background: linear-gradient(120deg, #321963 0%, #6e1b6e 58%, #b01e6e 100%); color: #fff; padding: 34px 0 36px }
    .eyebrow { font: 700 .76rem/1 var(--mono); text-transform: uppercase; letter-spacing: .07em; opacity: .9 }
    .hero h1 { margin: 8px 0 8px; font-size: clamp(1.5rem, 2.8vw, 2.2rem); line-height: 1.2 }
    .hero p { margin: 0 0 18px; max-width: 72ch; opacity: .93 }
    .hero-stats { display: flex; flex-wrap: wrap; gap: 10px 18px; font-size: .88rem }
    .hero-stats span { background: rgba(255,255,255,.15); border: 1px solid rgba(255,255,255,.26); padding: 4px 12px; border-radius: 999px }
    main { padding: 28px 0 64px }
    .toolbar { display: flex; align-items: center; justify-content: space-between; gap: 12px; flex-wrap: wrap; margin-bottom: 20px }
    .toolbar input { flex: 1 1 280px; max-width: 440px; padding: 9px 13px; border: 1px solid var(--line-strong); border-radius: 8px; background: var(--surface); color: var(--ink); font: .92rem var(--sans) }
    .grid { display: grid; gap: 18px }
    .paper-card { border: 1px solid var(--line-strong); border-radius: 11px; padding: 20px 22px; background: var(--surface); display: grid; gap: 10px }
    .card-top { display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap }
    .paper-key { font: 700 .8rem var(--mono); color: var(--plum) }
    .meta-pills, .score-row, .card-actions { display: flex; flex-wrap: wrap; gap: 7px; align-items: center }
    .paper-card h2 { margin: 0; font-size: 1.24rem; line-height: 1.3 }
    .paper-card h2 a { color: var(--ink) }
    .paper-card h2 a:hover { color: var(--accent) }
    .authors { margin: 0; font-size: .92rem; color: var(--muted) }
    .pill { display: inline-block; padding: 2px 9px; border-radius: 999px; font: 600 .76rem/1.4 var(--sans); border: 1px solid transparent }
    .pill-good { background: var(--good-bg); color: var(--good); border-color: var(--good-line) }
    .pill-fixed { background: var(--fixed-bg); color: var(--fixed); border-color: var(--fixed-line) }
    .pill-counter { background: var(--counter-bg); color: var(--counter); border-color: var(--counter-line) }
    .pill-strength { background: var(--strength-bg); color: var(--strength); border-color: var(--strength-line) }
    .pill-scope, .pill-meta { background: var(--scope-bg); color: var(--scope); border-color: var(--scope-line) }
    .highlights { margin: 2px 0; padding-left: 1.2em; font-size: .9rem; display: grid; gap: 4px }
    .muted { color: var(--muted) }
    .prov-line { margin: 0; font-size: .82rem; color: var(--muted); border-top: 1px dashed var(--line); padding-top: 8px }
    .btn { border: 1px solid var(--line-strong); border-radius: 7px; padding: 6px 12px; font: 600 .84rem var(--sans); color: var(--plum); background: var(--paper) }
    .btn:hover { border-color: var(--accent); color: var(--accent); text-decoration: none }
    .btn-primary { background: var(--plum); color: #fff; border-color: var(--plum) }
    .btn-primary:hover { background: var(--accent); border-color: var(--accent); color: #fff }
    .submit-box { margin-top: 32px; border: 1px solid var(--line-strong); border-radius: 11px; padding: 20px 22px; background: var(--paper) }
    .submit-box h2 { margin: 0 0 8px; font-size: 1.15rem; color: var(--plum) }
    .submit-box p { margin: 0 0 12px; font-size: .93rem }
    footer { border-top: 1px solid var(--line); padding: 20px 0; font-size: .84rem; color: var(--muted) }
  </style>
</head>
<body>
  <header class="topbar">
    <div class="wrap topbar-in">
      <a class="brand" href="https://gametheorylib.org/">GameTheoryLib · Papers Archive</a>
      <nav class="nav-links" aria-label="Archive navigation">
        <a href="https://gametheorylib.org/">Main Library ↗</a>
        <a href="https://gametheorylib.org/papers.html">Formalized Papers ↗</a>
        <a href="https://gametheorylib.org/formalize.html">Formalize Your Paper ↗</a>
        <a href="${archiveRepo}" target="_blank" rel="noopener">GitHub Repo ↗</a>
        <button type="button" class="theme-btn" id="theme-toggle">Dark / Light</button>
      </nav>
    </div>
  </header>

  <section class="hero">
    <div class="wrap">
      <div class="eyebrow">GameTheoryLib · Community Archive of Formalized Papers</div>
      <h1>Version-Pinned Lean 4 Paper Formalizations</h1>
      <p>Self-contained, machine-checked paper formalizations built on GameTheoryLib. Each archived entry pins its own Lean toolchain and library commit and publishes an interactive Formalization Audit Report, Classical Lean Blueprint Graph, and referee-ready PDF.</p>
      <div class="hero-stats">
        <span><strong>${entries.length}</strong> archived paper${entries.length === 1 ? '' : 's'}</span>
        <span><strong>${totalProved}</strong> verified results (0 sorry)</span>
        <span><strong>${totalFindings}</strong> documented findings &amp; strengthenings</span>
      </div>
    </div>
  </section>

  <main class="wrap">
    <div class="toolbar">
      <input type="search" id="filter" placeholder="Filter by title, author, venue, or GameTheoryLib API…">
      <a class="btn btn-primary" href="${archiveRepo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Submit your paper ↗</a>
    </div>
    <div class="grid" id="paper-grid">
      ${cardsHtml}
    </div>
    <section class="submit-box">
      <h2>Archive your formalization here</h2>
      <p>Built a Lean 4 formalization on GameTheoryLib and prefer not to maintain your own repository or GitHub Pages site? Open a pull request adding <code>papers/&lt;Key&gt;/</code>. CI verifies zero <code>sorry</code> and standard axioms only, and maintainers review every submission before publishing it here.</p>
      <div class="card-actions">
        <a class="btn btn-primary" href="${archiveRepo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Read submission guide ↗</a>
        <a class="btn" href="${archiveRepo}/issues/new?template=submit-paper.yml" target="_blank" rel="noopener">Request help via issue ↗</a>
        <a class="btn" href="https://gametheorylib.org/formalize.html">Formalize your paper guide ↗</a>
      </div>
    </section>
  </main>

  <footer>
    <div class="wrap">
      Maintained by the <a href="https://github.com/GameTheoryLib">GameTheoryLib</a> community ·
      <a href="${archiveRepo}">Source repository</a> ·
      <a href="https://gametheorylib.org/">gametheorylib.org</a>
    </div>
  </footer>

  <script>
  (() => {
    const root = document.documentElement;
    const saved = localStorage.getItem('gtl-papers-theme');
    if (saved) root.dataset.theme = saved;
    document.getElementById('theme-toggle').onclick = () => {
      const next = root.dataset.theme === 'dark' ? 'light' : 'dark';
      root.dataset.theme = next;
      localStorage.setItem('gtl-papers-theme', next);
    };
    const input = document.getElementById('filter');
    const cards = [...document.querySelectorAll('.paper-card')];
    input.addEventListener('input', () => {
      const q = input.value.trim().toLowerCase();
      for (const c of cards) c.hidden = Boolean(q && !c.dataset.search.includes(q));
    });
  })();
  </script>
</body>
</html>
`

writeFileSync(join(outDir, 'index.html'), html, 'utf8')
console.log(`Built archive site with ${entries.length} paper(s) in ${outDir}`)
