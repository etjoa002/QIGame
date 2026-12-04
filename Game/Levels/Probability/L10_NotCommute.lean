import Game.Levels.Probability.L09_Impossible

World "Probability"
Level 10
Title "X and Z do not commute"

Introduction "
Pauli World began with `X_mul_Z : X * Z = -(Z * X)`. By itself this did not say that $X$
and $Z$ fail to commute: if $ZX$ were zero, both $XZ = -ZX$ and
$XZ = ZX$ would hold.

Now you can prove it. Compare one matrix element of the two products:

$\\langle 1|XZ|0\\rangle = 1$ and $\\langle 1|ZX|0\\rangle = -1$.

If the products were equal, $-1 = 1$ would follow, and then $1 = 0$ by

`eq_zero_of_neg_eq : -x = x → x = 0`.
"

namespace QI

/-- The Pauli operators $X$ and $Z$ do not commute. -/
Statement X_Z_not_comm : X * Z ≠ Z * X := by
  Hint "Assume that the two products are equal. Call the assumption `h`."
  Hint (hidden := true) "Type `intro h`."
  intro h
  Hint (strict := true) "State the matrix element of `X * Z` between `ket1` and `ket0`, `⟪ket1, (X * Z) *ᵥ ket0⟫ = 1`, as a fact `h1`."
  Hint (strict := true) (hidden := true) "Type `have h1 : ⟪ket1, (X * Z) *ᵥ ket0⟫ = 1`."
  have h1 : ⟪ket1, (X * Z) *ᵥ ket0⟫ = 1
  Hint "Split the product into two actions with `← mulVec_mulVec`, let `Z` and then `X` act on the state, and use that `ket1` is normalised."
  Hint (hidden := true) "Type `rw [← mulVec_mulVec, Z_ket0, X_ket0, inner_ket1_ket1]`."
  Branch
    rw [← mulVec_mulVec]
    Hint "The next rule is `Z_ket0`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [Z_ket0]`."
    rw [Z_ket0]
    Hint "The next rule is `X_ket0`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [X_ket0]`."
    rw [X_ket0]
    Hint "The next rule is `inner_ket1_ket1`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_ket1_ket1]`."
    rw [inner_ket1_ket1]
  rw [← mulVec_mulVec, Z_ket0, X_ket0, inner_ket1_ket1]
  Hint "In `{h1}`, replace `X * Z` by `Z * X` with `{h}`, and compute the matrix element again. Now `X` acts first, and `Z` gives a sign, which comes out of the right slot with `inner_neg_right`."
  Hint (hidden := true) "Type `rw [{h}, ← mulVec_mulVec, X_ket0, Z_ket1, inner_neg_right, inner_ket1_ket1] at {h1}`."
  Branch
    rw [h] at h1
    Hint "The next rule is `← mulVec_mulVec`; five rules of this step are left."
    Hint (hidden := true) "Type `rw [← mulVec_mulVec] at {h1}`."
    rw [← mulVec_mulVec] at h1
    Hint "The next rule is `X_ket0`; four rules of this step are left."
    Hint (hidden := true) "Type `rw [X_ket0] at {h1}`."
    rw [X_ket0] at h1
    Hint "The next rule is `Z_ket1`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [Z_ket1] at {h1}`."
    rw [Z_ket1] at h1
    Hint "The next rule is `inner_neg_right`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [inner_neg_right] at {h1}`."
    rw [inner_neg_right] at h1
    Hint "The next rule is `inner_ket1_ket1`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_ket1_ket1] at {h1}`."
    rw [inner_ket1_ket1] at h1
  rw [h, ← mulVec_mulVec, X_ket0, Z_ket1, inner_neg_right, inner_ket1_ket1] at h1
  Hint "`{h1}` says `-1 = 1`. Aim at `1 = 0`, the form in which `eq_zero_of_neg_eq` ends: apply `one_ne_zero`."
  Hint (hidden := true) "Type `apply one_ne_zero`."
  apply one_ne_zero
  Hint "The goal is `1 = 0`. A number that equals its own negative is zero."
  Hint (hidden := true) "Type `apply eq_zero_of_neg_eq`."
  apply eq_zero_of_neg_eq
  Hint (hidden := true) "The goal is `{h1}`. Type `exact {h1}`."
  exact h1

end QI

Conclusion "
The anticommutation of Pauli World now has its usual meaning: $X$ and $Z$ do not commute.
Two operators with a common eigenbasis commute, so $X$ and $Z$ have none.

In this world you proved that vectors are different, that a detected error changes a
state, and that the two weights of a measurement with two outcomes are probabilities.
"

NewTheorem QI.certain_outcome

open QI
