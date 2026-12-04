# Quantum Game

A game for the [Lean Game Server](https://github.com/leanprover-community/lean4game) in
which the player proves statements of quantum information in Lean, one step at a time. It
starts from a single qubit and four relations between the Pauli operators, and assumes no
knowledge of Lean.

Work in progress.

## Worlds

113 levels in twelve worlds.

- **Trunk:** Pauli World, Logic World, Two-Qubit World, Induction World.
- **After Two-Qubit World:** Quantum Circuit World, Stabilizer Code World, Quantum Channel
  World, Measurement World.
- **After Measurement World:** Probability World.
- **After Induction World:** Matrix Product State World I, then Matrix Product State World II.
- **After Stabilizer Code World and Induction World:** Repetition Code World.

## Playing

The game runs in a browser, with Lean checking each step on your own computer. See
[PLAY-OFFLINE.md](PLAY-OFFLINE.md) for the setup.

## What is checked

The game does not take its mathematics from Mathlib. Its operators, states and numbers
are abstract objects that satisfy a list of rules (`Game/Core.lean`), and every level is
proved from those rules. Mathlib is still downloaded when the game is set up: the game uses
two of its tactics (`cases'` and `use`), and the folder `Model` uses its matrices. The folder `Model` shows with Mathlib that complex matrices and vectors satisfy
the rules, and restates the level theorems for them; the separate build `lake build Model`
reports how many, and that they use only Lean's standard axioms. Some statements of physics in the level texts are
made in words only and are marked as such there.

## Acknowledgments

- The game runs on the [Lean Game Server](https://github.com/leanprover-community/lean4game),
  developed by Alexander Bentkamp, Jon Eugster and Marcus Zibrowius.
- Its form, in which each level is one theorem proved line by line and unlocks tools for
  the next, follows the
  [Natural Number Game](https://github.com/leanprover-community/NNG4) of Kevin Buzzard and
  Mohammad Pedramfar.
- The repository was started from the
  [GameSkeleton](https://github.com/hhu-adam/GameSkeleton) template by Jon Eugster, whose
  MIT licence is in `LICENSES/GameSkeleton-MIT.txt`. The cover image comes from
  [Robo-Images](https://github.com/hhu-adam/Robo-Images), licensed under CC BY 4.0
  (`images/LICENSE.md`).
- The proofs are checked by [Lean 4](https://lean-lang.org); the comparison with complex
  matrices uses [Mathlib](https://github.com/leanprover-community/mathlib4).
- The levels were designed by Erickson Tjoa and written with Claude Code (Anthropic).
  Independent reviews of statements, proofs and texts were made with Codex (OpenAI) and
  Antigravity (Google).
- E.T. acknowledges support from the Alexander von Humboldt Foundation through the Humboldt
  Research Fellowship. This work has been supported by Klaus Tschira Foundation.

## Licence

The game is released under the Apache License, Version 2.0 (`LICENSE`). The parts taken from
the template and the cover image keep their own terms; `NOTICE` lists them.
