import Game.Levels.ManyQubit.L09_FlipAll

World "ManyQubit"
Level 9
Title "The logical X of a chain of any length"

Introduction "
The closing level of this world, and the counterpart of the closing level of Stabilizer
Code World. The repetition code on $n + 1$ qubits has the checks
`site n i Z * site n (i + 1) Z`. A basis state is fixed by all of them exactly when all
neighbouring bits agree, so the code states are the superpositions of $|00\\cdots0\\rangle$ and
$|11\\cdots1\\rangle$: one qubit stored in $n + 1$. (This paragraph is said in words; the game does not
prove it.)

You are asked to supply the logical $X$: an operator $L$ that squares to one, commutes
with every check, and exchanges $|00\\cdots0\\rangle$ and $|11\\cdots1\\rangle$. The first condition is new: the closing
level of Stabilizer Code World did not ask for it. The statement begins with `∃ L`,
\"there exists an `L`\"; the tactic `use` supplies it, as it supplied `X ⊗ X ⊗ X` there. You need the result of
level 8 and two results of Induction World, `tpow_sq` and `tpow_mulVec`, which are in
your list.
"

namespace QI

/-- The repetition code of any length has a logical $X$. -/
Statement logical_X_n (n : Nat) : ∃ L : Mat (cdim 2 n), L * L = 1
    ∧ (∀ i, i + 1 ≤ n → L * (site n i Z * site n (i + 1) Z) = site n i Z * site n (i + 1) Z * L)
    ∧ L *ᵥ kpow ket0 n = kpow ket1 n ∧ L *ᵥ kpow ket1 n = kpow ket0 n := by
  Branch
    use tpow X n
    constructor
    apply tpow_sq
    exact X_sq
    constructor
    intro i h
    apply X_all_comm_check
    exact h
    rw [tpow_mulVec]
    Hint "You rewrote before splitting, and only the first of the two equations changed. Split the goal now."
    Hint (hidden := true) "Type `constructor`."
    constructor
  Hint "Supply the operator that flips every qubit."
  Hint (hidden := true) "Type `use tpow X n`."
  use tpow X n
  Hint (hidden := true) "Four statements are joined by \"and\". Split off the first. Type `constructor`."
  constructor
  Hint "The goal is that `tpow X n` squares to one. That is `tpow_sq` of Induction World. Apply it."
  Hint (hidden := true) "Type `apply tpow_sq`."
  apply tpow_sq
  Hint (hidden := true) "The goal is that `X` squares to one: the fact `X_sq` from Pauli World. Type `exact X_sq`."
  exact X_sq
  Hint (hidden := true) "Split off the next statement. Type `constructor`."
  constructor
  Hint "It speaks of every check. Introduce the qubit `i` and its condition under the name `h`, with one `intro`, as in the last level of Logic World."
  Hint (hidden := true) "Type `intro i h`."
  intro i h
  Hint "Level 8 proved this under the condition that both qubits are in the register. Apply `X_all_comm_check`; the condition is asked for next."
  Hint (hidden := true) "Type `apply X_all_comm_check`."
  apply X_all_comm_check
  Hint (hidden := true) "The condition that `X_all_comm_check` asks for is that `i + 1 ≤ n`. This is the assumption `h`. Type `exact h`."
  exact h
  Hint (hidden := true) "Split the last two statements. Type `constructor`."
  constructor
  Hint "`tpow X n` acts on a product state qubit by qubit: `tpow_mulVec` from Induction World, then `X_ket0`."
  Hint (hidden := true) "Type `rw [tpow_mulVec, X_ket0]`."
  Branch
    rw [tpow_mulVec]
    Hint "The next rule is `X_ket0`, the last of this step."
    Hint (hidden := true) "Type `rw [X_ket0]`."
    rw [X_ket0]
  rw [tpow_mulVec, X_ket0]
  Hint (hidden := true) "Do the same for `|11…1⟩`: use `tpow_mulVec`, then `X_ket1`. Type `rw [tpow_mulVec, X_ket1]`."
  Branch
    rw [tpow_mulVec]
    Hint (hidden := true) "Go on with `X_ket1`. Type `rw [X_ket1]`."
    rw [X_ket1]
  rw [tpow_mulVec, X_ket1]

end QI

Conclusion "
You have carried the core of Stabilizer Code World to a chain of any length: on a chain of
two or more qubits a bit flip changes the sign of a neighbouring check (level 6), and for
every length the stored qubit has a logical $X$ that commutes with the checks. The code protects against bit
flips only. The condition $L^2 = 1$, which the three-qubit level did not ask for, matters: without it, the projector onto the code
states followed by `tpow X n` would also satisfy the other three conditions. That
operator sends every state orthogonal to the code states to zero, so on a chain of two
or more qubits it is no reversible operation on the register.
"

NewTheorem QI.X_all_comm_check

open QI
