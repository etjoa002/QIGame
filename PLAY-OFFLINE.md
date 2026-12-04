# Playing the game on your own PC

The game runs in your browser, with Lean checking each step on your own machine. The setup
needs an internet connection once and about 8 GB of free disk space. After that the game
needs no network: during play nothing outside your PC is contacted (see below). A session
with the network physically switched off has not yet been tried.

Status of these instructions: the steps were carried out on Windows 11 and on Windows 10,
on machines where Git, Node.js and Lean were already installed. On the Windows 10 machine
the steps were followed from a fresh download of this repository on 4 December 2026: the
setup script ran to the end in 28 minutes and left 7 GB in the game's folder. On that
machine Windows refused the start script, and the game was started by hand as described
under "Play". Nothing has been tried on a clean machine. macOS and
Linux are untried altogether; the commands below are written for Windows PowerShell.

## What the setup installs and runs

Everything comes from four sources, and nothing else is downloaded or run:

- Git, Node.js and elan (the installer of Lean), each from its official site;
- Lean itself and its mathematics library Mathlib, fetched by elan and by Lean's build tool
  `lake` from the Lean project's servers, in the versions fixed in `lean-toolchain` and
  `lake-manifest.json`;
- the game interface, [lean4game](https://github.com/leanprover-community/lean4game) of the
  Lean community, at one fixed revision, with exactly the Node.js packages recorded in its
  own lock file, fetched from the npm registry by `npm ci`;
- this repository: the levels (Lean files with statements, proofs and texts) and two short
  scripts, `setup.mjs` and `play.ps1`, which you can read before running them. `setup.mjs`
  runs `lake`, which downloads Mathlib into the game's own folder and builds the levels;
  `play.ps1` sets six settings of the interface and starts it. Neither needs administrator
  rights, and neither writes outside the game's folder. The programs they call keep their
  own files in your user folder: elan and Lean in `.elan`, npm in its cache.

Lean checks your proofs on your own machine, and no account is needed. Started as described
below, the interface answers only to your own PC (the address `localhost`). Do not start
it with the interface's own `npm start`: that makes it answer to every device on the same
network, and whoever reaches it can have Lean run on your machine. Measured on one
Windows 11 machine while a level was loaded and solved: every request of the page went to
the PC itself, the interface held no connection to an outside address, and Lean held no
network connection at all.

As with any Lean project you download, Lean compiles and runs the files of the repository,
and of the libraries it depends on, with your own user rights. Mathlib arrives as compiled
files from the Lean community's cache server, not built from source on your machine; that is
the usual way to obtain it, and it means trusting that server as you trust the Lean
installer.

## Install once

1. Install three programs from their official sites, accepting the defaults. All three are
   required.
   - Git: <https://git-scm.com/downloads>
   - Node.js, the current LTS version: <https://nodejs.org> (the game was tested with
     version 24)
   - elan, the installer for Lean: <https://lean-lang.org/install/>

2. Make an empty folder, for example `C:\LeanGames`, and put two folders into it side by
   side: this game, named `QIGame`, and the game interface.

   ```powershell
   cd C:\LeanGames
   git clone https://github.com/etjoa002/QIGame.git QIGame
   git clone https://github.com/leanprover-community/lean4game.git lean4game
   git -C lean4game checkout e1945c48b22508715a71f177cf58ccf495435594
   ```

   The last line sets the interface to the revision of 30 November 2026 with which the
   game was tested, so that you get exactly that and not whatever is newest.

   Do not use GitHub's "Download ZIP" instead: a ZIP of the interface is its newest state,
   not the tested one, and Lean's build tool needs Git in any case.

3. Set up Lean's mathematics library, Mathlib, and build the levels.

   ```powershell
   cd C:\LeanGames\QIGame
   node setup.mjs
   ```

   The script downloads Mathlib into the game's folder, in the version fixed by the game,
   and builds the levels. This is the long step, about 5 GB of download. If it is
   interrupted, run it again; it continues.

   The first build may take ten to twenty minutes on Windows while the antivirus reads the
   Mathlib files. Later builds take seconds.

   If you already work with Lean and want to avoid a second Mathlib, the head of
   `setup.mjs` describes an option to link an existing copy. The game is then built with
   that copy and not with the tested versions, so it is outside what these instructions
   cover.

4. Install the interface.

   ```powershell
   cd C:\LeanGames\lean4game
   npm.cmd ci
   ```

   In Windows PowerShell the commands of Node.js are written `npm.cmd` and `npx.cmd`. The
   plain names `npm` and `npx` are script files there, and Windows by default refuses to
   run script files ("running scripts is disabled on this system"). On macOS and Linux
   write `npm` and `npx`.

## Play

On Windows, run the start script from the game's folder. It starts the game and opens it
in your browser. Leave the window open while you play.

```powershell
cd C:\LeanGames\QIGame
.\play.ps1
```

Windows by default refuses to run script files, and `play.ps1` is one: the message is
"running scripts is disabled on this system". In that case, and on macOS and Linux, start
the game by hand. This needs no change to the settings of Windows. On macOS and Linux
write the second line as `export HOST=localhost` and `npx` in place of `npx.cmd`.

```powershell
cd C:\LeanGames\lean4game
$env:HOST = 'localhost'
npx.cmd concurrently -k "npm --workspace client run dev -- --host localhost" "npm --workspace server run dev"
```

and open <http://localhost:3000/g/local/qigame>.

If the page does not load, open <http://[::1]:3000/g/local/qigame> instead. The interface
answers at the PC's local address in its newer form (IPv6, written `[::1]`) and not at the
older form `127.0.0.1`; a browser that takes `localhost` to mean the older one finds
nothing there.

A level takes about a quarter of a minute to load the first time it is opened, because Lean
reads its libraries afresh for each level. While you play forwards the next level is
loaded in the background, and `play.ps1` keeps the previous one loaded, so one step forward
or back is immediate; a jump further away, or reloading the page, loads again. Each loaded
level reserves about 2.3 GB of memory. To stop, close the window in
which the interface is running. Your progress is kept by the browser.

## If something else already uses the same port

The interface uses ports 3000 and 8000. If the start reports that an address is in use,
close the other program, or start with other ports: `.\play.ps1 -Port 3100`, or by hand

```powershell
$env:CLIENT_PORT = 3100; $env:PORT = 8100
$env:HOST = 'localhost'
npx.cmd concurrently -k "npm --workspace client run dev -- --host localhost" "npm --workspace server run dev"
```

and open <http://localhost:3100/g/local/qigame>.
