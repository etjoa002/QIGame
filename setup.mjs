#!/usr/bin/env node
// Sets up Lean's mathematics library (Mathlib) for this game.
//
//   node setup.mjs                    download Mathlib into this game's folder and build the game
//   node setup.mjs --link <folder>    use a Mathlib that is already on this computer (see below)
//   node setup.mjs --unlink           stop using a linked Mathlib (the linked copy is not touched)
//
// The first form is the supported one: it fetches exactly the versions fixed in
// `lean-toolchain` and `lake-manifest.json`, and writes only inside this game's folder.
//
// Linking is a convenience for people who already work with Lean and do not want a second
// Mathlib of 5 GB. It is NOT covered by the game's fixed versions: the game is then built
// with whatever Mathlib and Lean version the linked folder holds, which this script reports
// but does not verify against `lake-manifest.json`. The link is the file
// `.lake/package-overrides.json`, which tells Lake, Lean's build tool, where each library
// is, and, if the linked copy is for another Lean version, a setting of elan for this
// folder (`elan override`). The script refuses to link if either is already present and
// was not made by it, so that it never replaces a setting of yours. No library folder is
// copied, moved or changed by this script.

import { existsSync, readFileSync, writeFileSync, mkdirSync, rmSync } from 'node:fs'
import { spawnSync } from 'node:child_process'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const gameDir = path.dirname(fileURLToPath(import.meta.url))
const lakeDir = path.join(gameDir, '.lake')
const overridesFile = path.join(lakeDir, 'package-overrides.json')
const recordFile = path.join(lakeDir, 'mathlib-link.json')

const say = (text = '') => console.log(text)

function stop(text) {
  console.error('\n' + text)
  process.exit(1)
}

/** Runs a program in the game folder, showing its output. Returns true if it succeeded. */
function run(program, args) {
  say(`\n> ${program} ${args.join(' ')}`)
  const result = spawnSync(program, args, { cwd: gameDir, stdio: 'inherit' })
  if (result.error) stop(`Could not start '${program}': ${result.error.message}`)
  return result.status === 0
}

/** Runs a program quietly and returns what it printed, or null if it failed. */
function ask(program, args, cwd = gameDir) {
  const result = spawnSync(program, args, { cwd, encoding: 'utf8' })
  return result.status === 0 ? result.stdout.trim() : null
}

const readJson = (file) => JSON.parse(readFileSync(file, 'utf8'))
const readToolchain = (dir) => readFileSync(path.join(dir, 'lean-toolchain'), 'utf8').trim()
const forLake = (dir) => path.resolve(dir).split(path.sep).join('/')

/** 'leanprover/lean4:v4.36.0-rc1' gives { release: 'v4.36.0', line: '4.36' }. */
function leanVersion(toolchain) {
  const m = /v(\d+)\.(\d+)\.(\d+)(-rc\d+)?$/.exec(toolchain)
  if (!m) return null
  return { release: `v${m[1]}.${m[2]}.${m[3]}`, line: `${m[1]}.${m[2]}` }
}

/** The Mathlib folder inside `folder`, which may be a Lean project, a folder of libraries or Mathlib itself. */
function findMathlib(folder) {
  const candidates = [
    folder,
    path.join(folder, 'mathlib'),
    path.join(folder, '.lake', 'packages', 'mathlib'),
    path.join(folder, 'packages', 'mathlib'),
  ]
  return candidates.find((dir) =>
    existsSync(path.join(dir, 'Mathlib.lean')) &&
    existsSync(path.join(dir, 'lake-manifest.json')) &&
    existsSync(path.join(dir, 'lean-toolchain')))
}

/**
 * The folder of one of the libraries Mathlib itself depends on, at the revision Mathlib
 * asks for. They lie inside Mathlib (a Mathlib checked out on its own) or beside it (the
 * libraries of a project).
 */
function findCompanion(mathlibDir, entry) {
  const candidates = [
    path.join(mathlibDir, '.lake', 'packages', entry.name),
    path.join(mathlibDir, '..', entry.name),
  ]
  return candidates.find((dir) =>
    existsSync(path.join(dir, entry.configFile ?? 'lakefile.lean')) &&
    ask('git', ['rev-parse', 'HEAD'], dir) === entry.rev)
}

/** True if elan already has a toolchain setting for this folder. */
function hasElanOverride() {
  const list = ask('elan', ['override', 'list']) ?? ''
  const here = path.resolve(gameDir).toLowerCase()
  return list.split(/\r?\n/).some((line) => line.trim().toLowerCase().startsWith(here))
}

/** Removes the link, and only what this script made: its record says what that was. */
function unlink({ quiet = false } = {}) {
  const record = existsSync(recordFile) ? readJson(recordFile) : null
  if (!record) {
    if (existsSync(overridesFile)) {
      stop(`The file ${overridesFile} exists and was not made by this script.\n` +
        'It is left as it is. Remove or rename it yourself if you want this setup to go on.')
    }
    if (!quiet) say('No linked Mathlib was in use.')
    return
  }
  rmSync(overridesFile, { force: true })
  rmSync(recordFile, { force: true })
  if (record.elanOverride) ask('elan', ['override', 'unset'])
  if (!quiet) say(`No longer using the Mathlib in ${record.mathlib}.`)
}

function link(folder) {
  const game = leanVersion(readToolchain(gameDir))
  const gameManifest = readJson(path.join(gameDir, 'lake-manifest.json'))

  if (!existsSync(folder)) stop(`The folder ${folder} does not exist.`)
  const mathlibDir = findMathlib(path.resolve(folder))
  if (!mathlibDir) {
    stop(`No Mathlib was found in ${folder}.\n` +
      'Give the folder of a Lean project that uses Mathlib (it holds .lake/packages/mathlib)\n' +
      'or the Mathlib folder itself.')
  }

  const toolchain = readToolchain(mathlibDir)
  const theirs = leanVersion(toolchain)
  if (!theirs) {
    stop(`The Mathlib in ${mathlibDir} is built for ${toolchain}.\n` +
      'Only numbered Lean versions (v4.X.0 and its release candidates) can be linked.')
  }
  say(`Found Mathlib in ${mathlibDir}, built for ${toolchain}.`)

  const entries = [{
    type: 'path', name: 'mathlib', scope: 'leanprover-community', dir: forLake(mathlibDir),
    inherited: false, manifestFile: 'lake-manifest.json',
    configFile: existsSync(path.join(mathlibDir, 'lakefile.lean')) ? 'lakefile.lean' : 'lakefile.toml',
  }]
  for (const entry of readJson(path.join(mathlibDir, 'lake-manifest.json')).packages) {
    const dir = findCompanion(mathlibDir, entry)
    if (!dir) {
      stop(`The library '${entry.name}', which this Mathlib needs, was not found beside it at\n` +
        `revision ${entry.rev}. The Mathlib in ${mathlibDir} looks incomplete.`)
    }
    entries.push({
      type: 'path', name: entry.name, scope: entry.scope ?? '', dir: forLake(dir),
      inherited: true, manifestFile: 'lake-manifest.json', configFile: entry.configFile ?? 'lakefile.lean',
    })
  }

  // Compiled Mathlib files work only with the Lean version that produced them, so the game
  // is run with the Lean of the linked copy. The game server is published once per Lean
  // release, so the copy must be for the game's release or one of its release candidates.
  if (theirs.release !== game.release) {
    stop(`This game is written for Lean ${game.release}; your Mathlib is for ${toolchain}.\n` +
      'A compiled Mathlib works only with its own Lean version, so this copy cannot be linked.\n' +
      `Either link a Mathlib for Lean ${game.release} (or one of its release candidates), or run\n` +
      '`node setup.mjs --download`, which puts a second Mathlib into this game\'s folder.')
  }

  unlink({ quiet: true })
  const elanOverride = toolchain !== readToolchain(gameDir)
  if (elanOverride && hasElanOverride()) {
    stop('elan already has a Lean version set for this folder (`elan override list`), not made by\n' +
      'this script. It is left as it is, and nothing was linked.')
  }
  const pinned = gameManifest.packages.find((p) => p.name === 'mathlib')?.rev
  const linkedRev = ask('git', ['rev-parse', 'HEAD'], mathlibDir)
  if (pinned && linkedRev !== pinned) {
    say('\nNote: this Mathlib is not the revision the game was tested with.')
    say(`  tested: ${pinned}`)
    say(`  linked: ${linkedRev ?? 'unknown'}`)
    say('The game is built with the linked one. If a level fails to build, use `node setup.mjs`.')
  }
  mkdirSync(lakeDir, { recursive: true })
  writeFileSync(overridesFile, JSON.stringify({ version: gameManifest.version, packages: entries }, null, 1) + '\n')
  if (elanOverride && ask('elan', ['override', 'set', toolchain]) === null) {
    unlink({ quiet: true })
    stop(`Could not select ${toolchain} for this folder with elan. Is elan installed?`)
  }
  writeFileSync(recordFile, JSON.stringify({ mathlib: mathlibDir, toolchain, elanOverride }, null, 1) + '\n')

  // Refuse to go on if Lake would recompile anything inside the linked copy.
  say('\nChecking that your Mathlib is compiled and can be used as it is ...')
  if (!run('lake', ['build', 'Mathlib', '--no-build'])) {
    unlink({ quiet: true })
    stop(`The Mathlib in ${mathlibDir} is not fully compiled, so it was not linked.\n` +
      'Run `lake exe cache get` in the project it belongs to, then run this setup again.')
  }
  say(`\nLinked. This game now reads Mathlib from ${mathlibDir}.`)
}

function download() {
  unlink({ quiet: true })
  say('Downloading Mathlib into this game\'s folder (about 5 GB) ...')
  if (!run('lake', ['exe', 'cache', 'get'])) stop('The download did not finish. Run this setup again to continue it.')
}

function build() {
  say('\nBuilding the game levels (the first time takes ten to twenty minutes) ...')
  if (!run('lake', ['build'])) stop('The build failed; the messages above say where.')
  say('\nThe game is ready. PLAY-OFFLINE.md, section "Play", says how to start it.')
}

const args = process.argv.slice(2)
if (args[0] === '--unlink') {
  unlink()
} else if (args.length === 0 || args[0] === '--download') {
  download()
  build()
} else if (args[0] === '--link' && args[1]) {
  link(args[1].replace(/^["']|["']$/g, ''))
  build()
} else {
  say('Usage:')
  say('  node setup.mjs                    download Mathlib into this game\'s folder and build the game')
  say('  node setup.mjs --link <folder>    use the Mathlib found in <folder> (not the tested versions)')
  say('  node setup.mjs --unlink           stop using a linked Mathlib')
  process.exit(1)
}
