#!/usr/bin/env node
/**
 * Validate one or all archived paper folders under `papers/<Key>/`.
 *
 * Usage:
 *   node scripts/validate-paper.mjs papers/MS96b
 *   node scripts/validate-paper.mjs --all
 */
import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs'
import { basename, join, resolve } from 'node:path'

const args = process.argv.slice(2)
const repoRoot = resolve(import.meta.dirname, '..')
const papersDir = join(repoRoot, 'papers')

const targets = args.includes('--all') || args.length === 0
  ? readdirSync(papersDir)
      .map(name => join(papersDir, name))
      .filter(p => statSync(p).isDirectory())
  : args.map(a => resolve(a))

if (!targets.length) {
  console.error('No paper folders found under papers/.')
  process.exit(1)
}

const REQUIRED_FILES = [
  'lean-toolchain',
  'paper.json',
  'README.md',
  'AUDIT_REPORT.html',
  'dep_graph.html',
  'dep_graph.svg',
]

let failed = false

for (const dir of targets) {
  const key = basename(dir)
  const errors = []
  const warnings = []

  if (!existsSync(dir) || !statSync(dir).isDirectory()) {
    console.error(`ERROR [${key}]: directory not found (${dir})`)
    failed = true
    continue
  }

  for (const f of REQUIRED_FILES) {
    if (!existsSync(join(dir, f))) errors.push(`Missing required file: ${f}`)
  }

  const hasToml = existsSync(join(dir, 'lakefile.toml'))
  const hasLean = existsSync(join(dir, 'lakefile.lean'))
  if (!hasToml && !hasLean) {
    errors.push('Missing lakefile.toml (or lakefile.lean)')
  } else {
    const lake = readFileSync(join(dir, hasToml ? 'lakefile.toml' : 'lakefile.lean'), 'utf8')
    if (!lake.includes('-EhasSorry')) {
      errors.push('lakefile must enable "-EhasSorry" in moreLeanArgs')
    }
    if (!lake.includes('GameTheoryLib')) {
      errors.push('lakefile must require GameTheoryLib')
    }
    if (hasToml) {
      const revMatch = lake.match(/rev\s*=\s*"([^"]+)"/)
      if (!revMatch) {
        errors.push('lakefile.toml must pin GameTheoryLib with rev = "<40-char SHA>"')
      } else if (!/^[0-9a-f]{40}$/.test(revMatch[1])) {
        errors.push(`lakefile.toml GameTheoryLib rev must be a full 40-char SHA (got "${revMatch[1]}")`)
      }
    }
  }

  const manifestPath = join(dir, 'paper.json')
  if (existsSync(manifestPath)) {
    try {
      const m = JSON.parse(readFileSync(manifestPath, 'utf8'))
      if (!m.paper?.title) errors.push('paper.json: missing paper.title')
      if (!Array.isArray(m.paper?.authors) || !m.paper.authors.length) {
        errors.push('paper.json: missing paper.authors[]')
      }
      if (!Number.isInteger(m.paper?.year)) errors.push('paper.json: missing integer paper.year')
      if (!Array.isArray(m.results) || !m.results.length) {
        errors.push('paper.json: missing non-empty results[]')
      }
      if (m.checkFile && !existsSync(join(dir, m.checkFile))) {
        errors.push(`paper.json: checkFile "${m.checkFile}" does not exist`)
      }
      if (!m.provenance?.auditDate) warnings.push('paper.json: recommend setting provenance.auditDate')
      if (!m.provenance?.paperVersion) warnings.push('paper.json: recommend setting provenance.paperVersion')
      if (!m.provenance?.nonVacuityWitness?.leanDecl) {
        warnings.push('paper.json: recommend setting provenance.nonVacuityWitness')
      }
      if (!m.provenance?.license) warnings.push('paper.json: recommend setting provenance.license')
      if (!existsSync(join(dir, 'BLIND_AUDIT.md'))) {
        warnings.push('BLIND_AUDIT.md not found (strongly recommended for semantic audit)')
      }
    } catch (err) {
      errors.push(`paper.json: invalid JSON (${err.message})`)
    }
  }

  if (errors.length) {
    failed = true
    console.error(`FAIL [${key}]:`)
    for (const e of errors) console.error(`  - ${e}`)
  } else {
    console.log(`PASS [${key}]: all structural and manifest checks succeeded.`)
  }
  for (const w of warnings) console.warn(`  WARN [${key}]: ${w}`)
}

if (failed) process.exit(1)
