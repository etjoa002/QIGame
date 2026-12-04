import Game.Levels.Logic.L06_States

World "Logic"
Level 7
Title "And"

Introduction "
\"$P$ and $Q$\" is written `P ∧ Q`. To prove it you prove both. The tactic `constructor`
splits the goal into the two parts.
"

namespace QI

/-- Conjugation with the Hadamard operator exchanges $X$ and $Z$ in both directions. -/
Statement H_swap : H * X * H = Z ∧ H * Z * H = X := by
  Branch
    rw [H_X_H]
    Hint "You rewrote before splitting, and only the first half changed: it now reads `Z = Z`. Split the goal."
    Hint (hidden := true) "Type `constructor`."
    constructor
    Hint "Both sides are identical, as in the first level of Pauli World."
    Hint (hidden := true) "Type `rfl`."
    rfl
  Hint "Split the goal: `constructor`."
  constructor
  Hint (hidden := true) "The first part is `H_X_H` from Pauli World. Type `exact H_X_H`."
  exact H_X_H
  Hint "For the second part, write `Z` as `H * X * H`: the rule `H_X_H`, read from right to left."
  Hint (hidden := true) "Type `rw [← H_X_H]`."
  rw [← H_X_H]
  Hint "The goal is `H * (H * X * H) * H = X`. Cancel the two factors of `H` on the left."
  Hint (hidden := true) "Type `rw [← mul_assoc, ← mul_assoc, H_sq, one_mul]`."
  Branch
    rw [← mul_assoc]
    Hint "The next rule is `← mul_assoc`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [← mul_assoc]`."
    rw [← mul_assoc]
    Hint "The next rule is `H_sq`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [H_sq]`."
    rw [H_sq]
    Hint "The next rule is `one_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [one_mul]`."
    rw [one_mul]
  rw [← mul_assoc, ← mul_assoc, H_sq, one_mul]
  Hint (hidden := true) "Cancel the two factors of `H` on the right: regroup with `mul_assoc`, use `H_sq`, then remove the factor `1` with `mul_one`. Type `rw [mul_assoc, H_sq, mul_one]`."
  Branch
    rw [mul_assoc]
    Hint (hidden := true) "Go on with `H_sq`. Type `rw [H_sq]`."
    rw [H_sq]
    Hint (hidden := true) "Go on with `mul_one`. Type `rw [mul_one]`."
    rw [mul_one]
  rw [mul_assoc, H_sq, mul_one]

end QI

NewTactic constructor

open QI
