import Game.Levels.Logic.L09_Define

World "Logic"
Level 10
Title "An error flips the eigenvalue"

Introduction "
A state $\\psi$ is stabilized by $S$ when $S\\psi = \\psi$. Suppose an error $F$ acts on it. If
$F$ anticommutes with $S$, the damaged vector $F\\psi$ satisfies the eigenvalue equation of $S$ for $-1$:
when it is not zero, it is an eigenstate with that eigenvalue.

In a stabilizer code $S$ is a Pauli operator with $S^2 = 1$, $\\psi$ is a normalised code
state and $F$ a Pauli error. Then $F\\psi$ is not zero, and measuring $S$ gives $-1$ with
certainty and leaves the state as it is. The measurement detects that an error flipped
this eigenvalue; telling which error it was needs further stabilizers.

The statement contains two \"for all\" and two \"if … then\". `intro` can take several
names at once: `intro S F`. Here $n$ is the size of the matrices, $2^q$ for $q$ qubits,
and `ψ : Vec n` is a vector with $n$ components, as `S : Mat n` is an $n \\times n$ matrix. The
state of one qubit, `Ket`, is `Vec 2`.
You need one more rule:

`neg_mulVec : (-A) *ᵥ ψ = -(A *ᵥ ψ)`
"

namespace QI

/-- If the error $F$ anticommutes with $S$ and $S\psi = \psi$, then $S(F\psi) = -F\psi$. -/
Statement syndrome {n : Nat} : ∀ S F : Mat n, S * F = -(F * S) → ∀ ψ : Vec n, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = -(F *ᵥ ψ) := by
  Hint "Fix the two operators: `intro S F`."
  intro S F
  Hint "Assume that they anticommute, under the name `hF`."
  Hint (hidden := true) "Type `intro hF`."
  intro hF
  Hint "Fix a state `ψ` and assume that it is stabilized, under the name `hS`."
  Hint (hidden := true) "Type `intro ψ hS`."
  intro ψ hS
  Hint (hidden := true) "Combine `S` and `F` into one operator with `mulVec_mulVec`, then use the anticommutation `hF`. Type `rw [mulVec_mulVec, hF]`."
  Branch
    rw [mulVec_mulVec]
    Hint (hidden := true) "Go on with `hF`. Type `rw [hF]`."
    rw [hF]
  rw [mulVec_mulVec, hF]
  Hint "Pull the sign out with `neg_mulVec` and separate the operators again with `← mulVec_mulVec`."
  Hint (hidden := true) "Type `rw [neg_mulVec, ← mulVec_mulVec]`."
  Branch
    rw [neg_mulVec]
    Hint "The next rule is `← mulVec_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [← mulVec_mulVec]`."
    rw [← mulVec_mulVec]
  rw [neg_mulVec, ← mulVec_mulVec]
  Hint (hidden := true) "The assumption `hS` rewrites `S *ᵥ ψ` into `ψ`. Type `rw [hS]`."
  rw [hS]

end QI

Conclusion "
You have proved the algebraic core of error detection. The proof never asked what $S$,
$F$ or $\\psi$ are: it holds for any number of qubits.

You now know the logical moves of Lean. Two-Qubit World is next.
"

NewDefinition QI.invXZ
NewTheorem QI.neg_mulVec

open QI
