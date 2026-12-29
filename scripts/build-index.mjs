#!/usr/bin/env node
/**
 * Build the static GitHub Pages archive site (`_site/`) from `papers/<Key>/`
 * using the exact GameTheoryLib visual chrome (topbar, logo, nav, theme icon,
 * subpage header, pill switcher, and footer) so navigation between
 * gametheorylib.org and the papers archive feels like one unified site.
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
const mainSite = 'https://gametheorylib.org'

const esc = s => String(s ?? '')
  .replaceAll('&', '&amp;')
  .replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;')
  .replaceAll('"', '&quot;')
  .replaceAll("'", '&#39;')

const MARK_SVG = `<svg class="mark" aria-hidden="true" width="26" height="26" viewBox="0 0 42 42"><path d="M5 30 18 5l19 11-13 21L5 30l32-14M18 5l6 32" fill="none" stroke="currentColor" stroke-linejoin="round" stroke-width="2.2"/><circle cx="18" cy="5" r="4.3" fill="currentColor"/><circle cx="37" cy="16" r="4.3" fill="currentColor"/><circle cx="24" cy="37" r="4.3" fill="currentColor"/><circle cx="5" cy="30" r="4.3" fill="currentColor"/><circle cx="21.4" cy="22.8" r="4.3" class="mark-dot"/></svg>`

const GITHUB_SVG = `<svg aria-hidden="true" width="20" height="20" viewBox="0 0 24 24" fill="currentColor"><path d="M12 .8a11.5 11.5 0 0 0-3.63 22.42c.58.1.79-.25.79-.56v-2.2c-3.21.7-3.89-1.36-3.89-1.36-.52-1.34-1.28-1.7-1.28-1.7-1.05-.72.08-.71.08-.71 1.16.08 1.77 1.19 1.77 1.19 1.03 1.76 2.71 1.25 3.36.96.1-.74.4-1.25.73-1.54-2.56-.29-5.26-1.28-5.26-5.7 0-1.26.45-2.29 1.19-3.1-.12-.29-.51-1.47.11-3.06 0 0 .97-.31 3.18 1.18a11.04 11.04 0 0 1 5.79 0c2.21-1.49 3.18-1.18 3.18-1.18.62 1.59.23 2.77.11 3.06.74.81 1.19 1.84 1.19 3.1 0 4.43-2.7 5.41-5.27 5.69.42.36.78 1.06.78 2.14v3.23c0 .31.21.67.79.56A11.5 11.5 0 0 0 12 .8Z"/></svg>`

const THEME_BTN = `<button type="button" id="theme" aria-label="Switch theme" title="Switch theme">
  <svg class="theme-light" aria-hidden="true" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0ZM12 2v2.5M12 19.5V22M2 12h2.5M19.5 12H22M4.9 4.9l1.8 1.8M17.3 17.3l1.8 1.8M4.9 19.1l1.8-1.8M17.3 6.7l1.8-1.8"/></svg>
  <svg class="theme-dark" aria-hidden="true" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M20.5 14.2A8.8 8.8 0 1 1 9.8 3.5a7 7 0 0 0 10.7 10.7Z"/></svg>
</button>`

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
    `<span class="score-pill score-proved"><strong>${e.counts.proved}</strong> proved</span>`,
    e.counts.fixed ? `<span class="score-pill score-fixed"><strong>${e.counts.fixed}</strong> fixed</span>` : '',
    e.counts.counterexample ? `<span class="score-pill score-counter"><strong>${e.counts.counterexample}</strong> counterexample${e.counts.counterexample === 1 ? '' : 's'}</span>` : '',
    e.strengthenings ? `<span class="score-pill score-strength"><strong>${e.strengthenings}</strong> strengthening${e.strengthenings === 1 ? '' : 's'}</span>` : '',
    e.counts.out_of_scope ? `<span class="score-pill score-scope"><strong>${e.counts.out_of_scope}</strong> out of scope</span>` : '',
  ].filter(Boolean).join('')

  const highlights = e.findings.slice(0, 3).map(f =>
    `<li><strong>${esc(f.title)}</strong> <span class="muted">(${esc(f.paperRef ?? '')})</span></li>`
  ).join('')

  const searchText = [
    e.key, p.title, ...(p.authors ?? []), venue, m.formalizer,
    ...(m.libraryNodes ?? []).map(n => typeof n === 'string' ? n : `${n.id} ${n.label}`),
  ].filter(Boolean).join(' ').toLowerCase()

  return `<article class="ext-card" data-search="${esc(searchText)}">
    <div class="ext-card-top">
      <span class="paper-source">${esc(e.key)}${venue ? ` · ${esc(venue)}` : ''}</span>
      <span class="ext-badges">
        <span class="score-pill score-meta">Lean v${esc(m.lean ?? '4.36.0')}</span>
        ${prov.auditDate ? `<span class="score-pill score-meta">Audited ${esc(prov.auditDate)}</span>` : ''}
        ${prov.license ? `<span class="score-pill score-meta">${esc(prov.license)}</span>` : ''}
      </span>
    </div>
    <h3><a href="${esc(e.key)}/AUDIT_REPORT.html">${esc(p.title ?? m.title ?? e.key)}</a></h3>
    <p class="paper-authors">${esc((p.authors ?? []).join(' · '))}${m.formalizer ? ` · Formalized by <strong>${esc(m.formalizer)}</strong>` : ''}</p>
    <div class="scorecard">${pills}</div>
    ${highlights ? `<div class="ext-findings"><h4>Audit highlights</h4><ul class="findings-list">${highlights}</ul></div>` : ''}
    ${prov.formalizerModel || prov.blindAuditModel ? `<p class="prov-line"><strong>Provenance:</strong> ${[
      prov.formalizerModel && `Formalization: ${esc(prov.formalizerModel)}`,
      prov.blindAuditModel && `Blind audit: ${esc(prov.blindAuditModel)}`,
      prov.humanReviewedBy && `Reviewed by: ${esc(prov.humanReviewedBy)}`,
    ].filter(Boolean).join(' · ')}</p>` : ''}
    <div class="paper-links">
      <a class="button primary" href="${esc(e.key)}/AUDIT_REPORT.html">Audit report</a>
      <a class="button" href="${esc(e.key)}/dep_graph.html">Dependency graph</a>
      ${e.hasPdf ? `<a class="button" href="${esc(e.key)}/AUDIT_REPORT.pdf">PDF</a>` : ''}
      <a class="link" href="${archiveRepo}/tree/main/papers/${esc(e.key)}" target="_blank" rel="noopener">Lean source ↗</a>
      ${p.doi ? `<a class="link" href="https://doi.org/${esc(p.doi)}" target="_blank" rel="noopener">Journal article ↗</a>` : (p.url ? `<a class="link" href="${esc(p.url)}" target="_blank" rel="noopener">Preprint ↗</a>` : '')}
    </div>
  </article>`
}).join('\n')

const html = `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <script>{try{const t=localStorage.getItem('theme');document.documentElement.dataset.theme=(t==='light'||t==='dark')?t:(matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light');}catch{}}</script>
  <title>Community Papers Archive · GameTheoryLib</title>
  <meta name="description" content="Version-pinned Lean 4 paper formalizations built on GameTheoryLib, with interactive Audit Reports and Classical Blueprint Dependency Graphs.">
  <meta name="theme-color" content="#8f185d">
  <style>
    :root {
      --grad-start: #321963; --grad-mid: #6e1b6e; --grad-end: #b01e6e;
      --heading: #8f185d; --accent: #9c1963; --accent-dark: #7a114d;
      --plum: #4d227a; --plum-fill: #4d227a; --mark: #4a237a; --mark-dot: #b01e6e;
      --ink: #000000; --text: #000000; --muted: #404046;
      --bg: #ffffff; --surface: #ffffff; --paper: #fcf9fb; --paper-alt: #f7f4f6;
      --line: #e4dae2; --line-strong: #cbbbc8; --wash-plum: #f0eaf7;
      --good: #146c43; --good-bg: #eaf7f0; --good-line: #bfe6d2;
      --strength: #0f766e; --strength-bg: #e6f7f5; --strength-line: #99e2d8;
      --fixed: #9a4708; --fixed-bg: #fef7e0; --fixed-line: #f3d27a;
      --counter: #a61439; --counter-bg: #fff0f3; --counter-line: #f6b2c2;
      --scope: #475569; --scope-bg: #f1f5f9; --scope-line: #cbd5e1;
      --sans: 'Open Sans', 'Inter', 'Segoe UI', -apple-system, BlinkMacSystemFont, sans-serif;
      --mono: 'Cascadia Mono', Consolas, 'SFMono-Regular', Menlo, monospace;
    }
    @media screen {
      :root[data-theme="dark"] {
        color-scheme: dark;
        --heading: #f08cc0; --accent: #f285bd; --accent-dark: #ffa6d2;
        --plum: #c3a6f0; --plum-fill: #6b3aa3; --mark: #c3a6f0; --mark-dot: #f285bd;
        --ink: #ece6ef; --text: #ece6ef; --muted: #b3a8ba;
        --bg: #131017; --surface: #1e1925; --paper: #18141d; --paper-alt: #251f2c;
        --line: #3a3142; --line-strong: #5a4d63; --wash-plum: #2e2340;
        --good: #74d3a3; --good-bg: #16291f; --good-line: #2d5943;
        --strength: #5eead4; --strength-bg: #123331; --strength-line: #276862;
        --fixed: #fcd34d; --fixed-bg: #3b2a0e; --fixed-line: #7a5418;
        --counter: #fda4af; --counter-bg: #401522; --counter-line: #8c2841;
        --scope: #cbd5e1; --scope-bg: #24212e; --scope-line: #4b465c;
      }
    }
    * { box-sizing: border-box }
    body, h1, h2, h3, h4, p, ul { margin: 0 }
    body { display: flex; flex-direction: column; min-height: 100vh; background: var(--bg); color: var(--ink); font: 16px/1.62 var(--sans); -webkit-font-smoothing: antialiased }
    main { flex: 1 }
    a { color: var(--plum); text-decoration: none; transition: color .15s, border-color .15s, background .15s }
    a:hover { color: var(--accent) }
    code { font-family: var(--mono); font-size: .88em; background: var(--paper-alt); padding: .12em .35em; border-radius: 4px }
    .wrap { width: min(91%, 1080px); margin-inline: auto }

    /* Exact GameTheoryLib topbar */
    header.topbar { border-bottom: 1px solid var(--line); position: relative; z-index: 40; background: var(--surface) }
    .bar { min-height: 56px; display: flex; align-items: center; justify-content: space-between; gap: 16px; flex-wrap: wrap }
    .brand { display: inline-flex; align-items: center; gap: 8px; font-size: 1.08rem; font-weight: 700; letter-spacing: -.028em; white-space: nowrap; color: var(--ink) }
    .brand:hover { color: var(--accent) }
    .brand .mark { color: var(--mark); flex-shrink: 0 }
    .brand .mark-dot { fill: var(--mark-dot) }
    #nav { display: flex; align-self: stretch; align-items: stretch; gap: clamp(.85rem, 1.6vw, 1.55rem); flex-wrap: wrap }
    #nav a { display: inline-flex; align-items: center; position: relative; font-size: .89rem; font-weight: 500; color: var(--ink); white-space: nowrap; padding: 14px 0 }
    #nav a:hover { color: var(--accent) }
    #nav a[aria-current="page"] { color: var(--heading); font-weight: 600 }
    #nav a[aria-current="page"]::after { content: ''; height: 2px; background: var(--grad-end); position: absolute; inset: auto 0 -1px }
    .tools { display: flex; align-items: center; gap: .85rem }
    #theme, .github { display: inline-flex; align-items: center; color: var(--ink); background: none; border: 0; padding: 4px; cursor: pointer }
    #theme:hover, .github:hover { color: var(--accent) }
    [data-theme="dark"] #theme .theme-light, :root:not([data-theme="dark"]) #theme .theme-dark { display: none }

    /* Exact GameTheoryLib subpage-header */
    .page-header { color: #fff; background-color: var(--grad-mid); background-image: linear-gradient(125deg, var(--grad-start) 0%, var(--grad-mid) 52%, var(--grad-end) 100%); padding-block: clamp(1.6rem, 3vw, 2.2rem) }
    .page-header h1 { font-size: clamp(1.65rem, 2.9vw, 2.2rem); font-weight: 600; letter-spacing: -.022em; line-height: 1.2 }
    .subpage-tagline { margin-top: .5rem; max-width: 70ch; font-size: .98rem; color: rgba(255, 255, 255, .92) }

    /* Exact GameTheoryLib section-switch */
    .page { padding-block: 1.75rem 3.5rem }
    .switch { display: inline-flex; flex-wrap: wrap; gap: 4px; padding: 4px; border: 1px solid var(--line); border-radius: 9px; background: var(--paper-alt); margin-bottom: 1.5rem }
    .switch a { padding: .42rem .92rem; border-radius: 6px; font-size: .88rem; font-weight: 600; color: var(--muted) }
    .switch a:hover { color: var(--ink) }
    .switch a[aria-current="page"] { background: var(--surface); color: var(--plum); box-shadow: 0 1px 3px rgba(0,0,0,.08) }

    .toolbar { display: flex; align-items: center; justify-content: space-between; gap: 12px; flex-wrap: wrap; margin-bottom: 1.25rem }
    .toolbar input { flex: 1 1 280px; max-width: 440px; padding: 8px 12px; border: 1px solid var(--line-strong); border-radius: 7px; background: var(--surface); color: var(--ink); font: .9rem var(--sans) }
    .ext-grid { display: grid; gap: 16px }
    .ext-card { border: 1px solid var(--line-strong); border-radius: 10px; padding: 18px 20px; background: var(--surface); display: grid; gap: 10px }
    .ext-card-top { display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap }
    .paper-source { font: 700 .8rem var(--mono); color: var(--plum) }
    .ext-badges, .scorecard, .paper-links { display: flex; flex-wrap: wrap; gap: 8px; align-items: center }
    .ext-card h3 { font-size: 1.18rem; line-height: 1.3 }
    .ext-card h3 a { color: var(--ink) }
    .ext-card h3 a:hover { color: var(--accent) }
    .paper-authors { font-size: .92rem; color: var(--muted) }
    .score-pill { display: inline-block; padding: 2px 9px; border-radius: 999px; font: 600 .76rem/1.4 var(--sans); border: 1px solid transparent }
    .score-proved { background: var(--good-bg); color: var(--good); border-color: var(--good-line) }
    .score-fixed { background: var(--fixed-bg); color: var(--fixed); border-color: var(--fixed-line) }
    .score-counter { background: var(--counter-bg); color: var(--counter); border-color: var(--counter-line) }
    .score-strength { background: var(--strength-bg); color: var(--strength); border-color: var(--strength-line) }
    .score-scope, .score-meta { background: var(--scope-bg); color: var(--scope); border-color: var(--scope-line) }
    .ext-findings h4 { font-size: .78rem; text-transform: uppercase; letter-spacing: .04em; color: var(--muted); margin-bottom: 5px }
    .findings-list { padding-left: 1.2em; list-style: disc; font-size: .9rem; display: grid; gap: 4px }
    .muted { color: var(--muted) }
    .prov-line { font-size: .82rem; color: var(--muted); border-top: 1px dashed var(--line); padding-top: 8px }
    .button { display: inline-flex; align-items: center; gap: .35rem; padding: .42rem .88rem; border-radius: 6px; font: 600 .84rem var(--sans); border: 1px solid var(--line-strong); background: var(--paper); color: var(--plum) }
    .button:hover { border-color: var(--accent); color: var(--accent) }
    .button.primary { background: var(--plum-fill); border-color: var(--plum-fill); color: #fff }
    .button.primary:hover { background: var(--accent); border-color: var(--accent); color: #fff }
    .link { font-size: .86rem; font-weight: 600; color: var(--plum) }
    .link:hover { color: var(--accent); text-decoration: underline; text-underline-offset: 3px }

    .paper-invite { margin-top: 2rem; border: 1px solid var(--line-strong); border-radius: 10px; padding: 18px 20px; background: var(--paper); display: grid; gap: 10px }
    .paper-invite h2 { font-size: 1.2rem; color: var(--heading) }

    footer { border-top: 1px solid var(--line); padding: 1.4rem 0; font-size: .85rem; color: var(--muted) }
    .foot { display: flex; align-items: center; justify-content: space-between; gap: 14px; flex-wrap: wrap }
    .foot-brand { display: flex; align-items: center; gap: 10px }
    .foot-links { display: flex; flex-wrap: wrap; gap: 14px }
    .foot-links a { color: var(--muted) }
    .foot-links a:hover { color: var(--accent) }
  </style>
</head>
<body>
  <header class="topbar">
    <div class="wrap bar">
      <a class="brand" href="${mainSite}/">${MARK_SVG}<span>GameTheoryLib</span></a>
      <nav id="nav" aria-label="Main">
        <a href="${mainSite}/index.html">Overview</a>
        <a href="${mainSite}/examples.html">Library</a>
        <a href="${mainSite}/dependencies.html">Dependencies</a>
        <a href="${mainSite}/papers.html" aria-current="page">Papers</a>
        <a href="${mainSite}/progress.html">Progress</a>
        <a href="${mainSite}/start.html">Get Started</a>
      </nav>
      <div class="tools">
        ${THEME_BTN}
        <a class="github" href="${archiveRepo}" target="_blank" rel="noopener" aria-label="GameTheoryLib Papers Archive on GitHub" title="Archive repository">${GITHUB_SVG}</a>
      </div>
    </div>
  </header>

  <main>
    <section class="page-header">
      <div class="wrap">
        <h1>Community papers archive</h1>
        <p class="subpage-tagline">Version-pinned Lean 4 paper formalizations hosted in the GameTheoryLib archive, each with an interactive Audit Report, Classical Blueprint Graph, and referee-ready PDF.</p>
      </div>
    </section>

    <div class="wrap page">
      <nav class="switch" aria-label="Papers section">
        <a href="${mainSite}/papers.html">Formalized papers</a>
        <a href="#" aria-current="page">Community archive</a>
        <a href="${mainSite}/formalize.html">Formalize your paper</a>
      </nav>

      <div class="toolbar">
        <input type="search" id="filter" placeholder="Filter by title, author, venue, or GameTheoryLib API…">
        <a class="button primary" href="${archiveRepo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Submit to archive ↗</a>
      </div>

      <div class="ext-grid" id="paper-grid">
        ${cardsHtml}
      </div>

      <section class="paper-invite">
        <h2>Submit a paper to the archive</h2>
        <p>Each archived entry lives in its own version-pinned folder (<code>papers/&lt;Key&gt;/</code>) with its own <code>lakefile.toml</code> and Lean toolchain, so older formalizations never break when main GameTheoryLib evolves. Every pull request is verified by CI (zero <code>sorry</code>, standard axioms only) and reviewed by maintainers before publication.</p>
        <div class="paper-links">
          <a class="button primary" href="${archiveRepo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Read submission guide ↗</a>
          <a class="button" href="${archiveRepo}/issues/new?template=submit-paper.yml" target="_blank" rel="noopener">Submit via issue ↗</a>
          <a class="link" href="${mainSite}/papers.html#external">All community papers on gametheorylib.org ↗</a>
        </div>
      </section>
    </div>
  </main>

  <footer>
    <div class="wrap foot">
      <div class="foot-brand">
        <a class="brand" href="${mainSite}/">${MARK_SVG}<span>GameTheoryLib</span></a>
        <span>Community Papers Archive · Apache-2.0</span>
      </div>
      <div class="foot-links">
        <a href="${mainSite}/papers.html">Formalized papers</a>
        <a href="${mainSite}/formalize.html">Formalize</a>
        <a href="${mainSite}/docs/index.html">API Docs</a>
        <a href="${mainSite}/blueprint/index.html">Blueprint</a>
        <a href="${archiveRepo}" target="_blank" rel="noopener">GitHub ↗</a>
      </div>
    </div>
  </footer>

  <script>
  (() => {
    const root = document.documentElement;
    document.getElementById('theme').onclick = () => {
      const next = root.dataset.theme === 'dark' ? 'light' : 'dark';
      root.dataset.theme = next;
      try { localStorage.setItem('theme', next); } catch {}
    };
    const input = document.getElementById('filter');
    const cards = [...document.querySelectorAll('.ext-card')];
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
