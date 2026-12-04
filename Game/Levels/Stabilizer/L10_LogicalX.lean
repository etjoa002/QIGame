import Game.Levels.Stabilizer.L09_LogicalChecks

World "Stabilizer"
Level 9
Title "The logical X"

Introduction "
In this level you do not only prove a statement; you supply the object it is about.

\"There is an `L` such that …\" is written `∃ L, …`. To prove it you name a suitable `L`
with `use`, as you did when you defined an inverse in Logic World, and then prove that your
choice has the required properties.

The properties asked for here say that $L$ acts on the stored qubit as $X$ does on a single
one: it commutes with both checks, so it preserves the code space, and it exchanges
$|000\\rangle$ and $|111\\rangle$.

After `use`, the goal is an \"and\" of four statements. Each `constructor` splits off the
first of them. The first two are the two halves of level 8. That theorem, `XXX_comm`, is
one statement with an \"and\"; `cases XXX_comm with h1 h2` takes it apart, as `cases` took
an assumption apart in Logic World, and puts the halves among your assumptions as `h1`
and `h2`. Do this before you split the goal.
"

namespace QI

/-- There is an operator that commutes with both checks and exchanges $|000\rangle$ and $|111\rangle$. -/
Statement logicalX : ∃ L : Mat (2 * 2 * 2),
    L * (Z ⊗ Z ⊗ (1 : Op)) = (Z ⊗ Z ⊗ (1 : Op)) * L
    ∧ L * ((1 : Op) ⊗ Z ⊗ Z) = ((1 : Op) ⊗ Z ⊗ Z) * L
    ∧ L *ᵥ (ket0 ⊗ᵥ ket0 ⊗ᵥ ket0) = ket1 ⊗ᵥ ket1 ⊗ᵥ ket1
    ∧ L *ᵥ (ket1 ⊗ᵥ ket1 ⊗ᵥ ket1) = ket0 ⊗ᵥ ket0 ⊗ᵥ ket0 := by
  Branch
    use X ⊗ X ⊗ X
    constructor
    Hint (strict := true) "You split first. This equation is the first half of level 8. Take `XXX_comm` apart to have its two halves as assumptions."
    Hint (strict := true) (hidden := true) "Type `cases XXX_comm with h1 h2`."
    cases XXX_comm with h1 h2
    exact h1
    Hint (strict := true) "`h1` and `h2` were assumptions of the first goal only. Take `XXX_comm` apart again; the rest then goes as on the main route."
    Hint (strict := true) (hidden := true) "Type `cases XXX_comm with h1 h2`."
    cases XXX_comm with h1 h2
  Hint "Which operator exchanges `|000⟩` and `|111⟩`? Supply it."
  Hint (hidden := true) "Type `use X ⊗ X ⊗ X`."
  use X ⊗ X ⊗ X
  Hint (strict := true) "The first two properties are the two halves of level 8. Take that result apart: `cases XXX_comm with h1 h2`."
  cases XXX_comm with h1 h2
  Hint (strict := true) (hidden := true) "With `h1` and `h2` among the assumptions, split off the first property. Type `constructor`."
  constructor
  Hint (strict := true) (hidden := true) "The first property is the first half of level 8, now `h1`. Type `exact h1`."
  exact h1
  Hint (hidden := true) "Split off the second property. Type `constructor`."
  constructor
  Hint (hidden := true) "The second property is the second half of level 8, now `h2`. Type `exact h2`."
  exact h2
  Hint (hidden := true) "Split the last two properties. Type `constructor`."
  constructor
  Hint (hidden := true) "Let the three `X` act on `|000⟩`, factor by factor. Type `rw [kron_mulVec, kron_mulVec, X_ket0]`."
  Branch
    rw [kron_mulVec]
    Hint (hidden := true) "Go on with `kron_mulVec`. Type `rw [kron_mulVec]`."
    rw [kron_mulVec]
    Hint (hidden := true) "Go on with `X_ket0`. Type `rw [X_ket0]`."
    rw [X_ket0]
  rw [kron_mulVec, kron_mulVec, X_ket0]
  Hint (hidden := true) "Now `|111⟩`: let the three `X` act on it, factor by factor. Type `rw [kron_mulVec, kron_mulVec, X_ket1]`."
  Branch
    rw [kron_mulVec]
    Hint (hidden := true) "Go on with `kron_mulVec`. Type `rw [kron_mulVec]`."
    rw [kron_mulVec]
    Hint (hidden := true) "Go on with `X_ket1`. Type `rw [X_ket1]`."
    rw [X_ket1]
  rw [kron_mulVec, kron_mulVec, X_ket1]

end QI

Conclusion "
$X \\otimes X \\otimes X$ is the *logical* $X$ of the code: it sends $a|000\\rangle + b|111\\rangle$ to
$a|111\\rangle + b|000\\rangle$. It is not a product of checks, since every check fixes $|000\\rangle$.

What about phase flips? $Z \\otimes 1 \\otimes 1$ commutes with both checks, so its syndrome is
$(+1, +1)$: the code does not notice it. Yet it fixes $|000\\rangle$ and sends $|111\\rangle$ to
$-|111\\rangle$, and so acts as a logical $Z$ on the stored qubit. This code protects against one
bit flip and against no single phase flip. Exchanging the roles of $X$ and $Z$, with checks $X \\otimes X \\otimes 1$ and $1 \\otimes X \\otimes X$,
gives the code against phase flips; Shor's nine-qubit code combines the two.

The rules of this world are equations between operators and between states, and none of
them says that two operators or two states are different. So some statements of this world were made in words only: that $|000\\rangle$ and
$|111\\rangle$ are different states, and that flipping qubits 2 and 3 together, which gives the
same syndrome $(-1, +1)$ as flipping qubit 1, is a different error. The two checks cannot
tell these two errors apart; that is why the code corrects only one flip. Applying the
correction of level 7 after the second error leaves $X \\otimes X \\otimes X$ in all: the stored qubit
is flipped.
"

NewTheorem QI.XXX_comm

open QI
