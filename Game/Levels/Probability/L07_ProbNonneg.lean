import Game.Levels.Probability.L06_NotNegative

World "Probability"
Level 7
Title "A weight is not negative"

Introduction "
The squared length of a vector is not negative,

`inner_self_nonneg : 0 ≤ ⟪u, u⟫`.

The Born rule gives the outcome that belongs to a projector $P$ the weight $\\langle \\psi|P|\\psi\\rangle$.
For a normalised $\\psi$ this weight is the probability of the outcome. It is the squared length
of $P\\psi$: because $P^2 = P$ and $P^\\dagger = P$, one factor $P$ can be moved to the left
slot. You did this in level 5 of Measurement World in the other direction.
"

namespace QI

/-- The weight of a Hermitian projector in any vector is not negative. -/
Statement prob_nonneg {n : Nat} {P : Mat n} (ψ : Vec n) (hP : Pᴴ = P) (hPP : P * P = P) : 0 ≤ ⟪ψ, P *ᵥ ψ⟫ := by
  Hint "Write `P` as `P * P` with `← hPP`, split the product into two actions with `← mulVec_mulVec`, and move the outer `P` to the left slot with `inner_mulVec`."
  Hint (hidden := true) "Type `rw [← hPP, ← mulVec_mulVec, inner_mulVec]`."
  Branch
    rw [← hPP]
    Hint "The next rule is `← mulVec_mulVec`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [← mulVec_mulVec]`."
    rw [← mulVec_mulVec]
    Hint "The next rule is `inner_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_mulVec]`."
    rw [inner_mulVec]
  rw [← hPP, ← mulVec_mulVec, inner_mulVec]
  Hint "The left slot contains `Pᴴ`. Use that `P` is Hermitian."
  Hint (hidden := true) "Type `rw [hP]`."
  rw [hP]
  Hint "Both slots now hold the same vector, `P *ᵥ ψ`."
  Hint (hidden := true) "Type `apply inner_self_nonneg`."
  apply inner_self_nonneg

end QI

Conclusion "Level 5 showed from the rules for the inner product that this weight equals its own conjugate. Now it is also not negative."

NewTheorem QI.inner_self_nonneg QI.mixture_nonneg

open QI
