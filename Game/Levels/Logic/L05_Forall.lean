import Game.Levels.Logic.L04_Apply

World "Logic"
Level 5
Title "For all"

Introduction "
\"For every operator $A$, …\" is written `∀ A : Op, …`. An assumption `h : ∀ A, C * A = A * C`
is a whole family of equations. You choose a member by writing the operator after the
name: `h H` is the equation `C * H = H * C`.

The rules you have been using are of the same kind. `mul_assoc` holds for all `A`, `B`,
`C`, and `mul_assoc X Z` is the rule for products that begin with `X * Z`. Naming the
operators tells `rw` where to act when several places would fit.
"

namespace QI

/-- An operator that commutes with everything is unchanged by conjugation with $H$. -/
Statement (C : Op) (h : ∀ A : Op, C * A = A * C) : H * C * H = C := by
  Branch
    rw [← h H]
    Hint "You used `h` from right to left, which brought `C` to the front. Now regroup so that the two factors of `H` stand together, cancel them with `H_sq`, and remove the factor `1` with `mul_one`."
    Hint (hidden := true) "Type `rw [mul_assoc, H_sq, mul_one]`."
    Branch
      rw [mul_assoc]
      Hint (hidden := true) "Go on with `H_sq`. Type `rw [H_sq]`."
      rw [H_sq]
      Hint (hidden := true) "Go on with `mul_one`. Type `rw [mul_one]`."
      rw [mul_one]
    rw [mul_assoc, H_sq, mul_one]
  Hint "Bring `C` next to the second `H` by moving the brackets."
  Hint (hidden := true) "Type `rw [mul_assoc]`."
  rw [mul_assoc]
  Hint "Use the assumption for the operator `H`: `rw [h H]`."
  rw [h H]
  Hint "Now the two factors of `H` can meet."
  Hint (hidden := true) "Type `rw [← mul_assoc, H_sq, one_mul]`."
  Branch
    rw [← mul_assoc]
    Hint "The next rule is `H_sq`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [H_sq]`."
    rw [H_sq]
    Hint "The next rule is `one_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [one_mul]`."
    rw [one_mul]
  rw [← mul_assoc, H_sq, one_mul]

end QI

Conclusion "For complex matrices the operators that commute with everything are the multiples of the identity. They are unchanged by every change of basis."

NewTheorem QI.comm_of_conj

open QI
