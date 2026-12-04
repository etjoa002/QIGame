import Game.Levels.TwoQubit.L04_Trace

World "TwoQubit"
Level 5
Title "Two signs cancel"

Introduction "
Suppose $A$ and $B$ anticommute on the first qubit, and $C$ and $D$ anticommute on the
second. Then $A \\otimes C$ and $B \\otimes D$ commute, because each qubit contributes a minus sign.

The statement is for factors of any size: $A$ and $B$, or $C$ and $D$, may themselves act on
several qubits.
The two anticommutation relations are the assumptions `h1` and `h2`. A minus sign leaves a
tensor product by

`neg_kron : (-A) ⊗ B = -(A ⊗ B)`

`kron_neg : A ⊗ (-B) = -(A ⊗ B)`

and two signs cancel by `neg_neg : - -A = A`.
"

namespace QI

/-- If the operators anticommute on each of two factors, their tensor products commute. -/
Statement kron_anti_anti {m n : Nat} (A B : Mat m) (C D : Mat n) (h1 : A * B = -(B * A))
    (h2 : C * D = -(D * C)) :
    (A ⊗ C) * (B ⊗ D) = (B ⊗ D) * (A ⊗ C) := by
  Hint (hidden := true) "Multiply site by site on both sides with the mixed-product rule `kron_mul`. Type `rw [kron_mul, kron_mul]`."
  Branch
    rw [kron_mul]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [kron_mul, kron_mul]
  Hint (hidden := true) "The left side now contains `A * B` and `C * D`. Use the two assumptions `h1` and `h2` on them. Type `rw [h1, h2]`."
  Branch
    rw [h1]
    Hint (hidden := true) "Go on with `h2`. Type `rw [h2]`."
    rw [h2]
  rw [h1, h2]
  Hint "The left side is `-(B * A) ⊗ -(D * C)`: the first minus sign belongs to `B * A` and the second to `D * C`. One sits in the left factor and one in the right, so each of the two rules is needed once."
  Hint (hidden := true) "Type `rw [neg_kron, kron_neg]`."
  Branch
    rw [neg_kron]
    Hint "The next rule is `kron_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_neg]`."
    rw [kron_neg]
  rw [neg_kron, kron_neg]
  Hint (hidden := true) "The two minus signs now stand in front of one and the same tensor product. Cancel them with `neg_neg`. Type `rw [neg_neg]`."
  rw [neg_neg]

/-- The two checks `X ⊗ X` and `Z ⊗ Z` commute. -/
theorem XX_comm_ZZ : (X ⊗ X) * (Z ⊗ Z) = (Z ⊗ Z) * (X ⊗ X) := kron_anti_anti X Z X Z X_mul_Z X_mul_Z

end QI

Conclusion "
In general two Pauli strings commute exactly when they anticommute at an even number of
sites.

The first example: $X$ and $Z$ anticommute on one qubit, so $X \\otimes X$ and $Z \\otimes Z$ commute.
That is this level with $X$ and $Z$ on each qubit, where the relation $XZ = -ZX$ of
Pauli World is used twice. From the next level on the rule of this level and this example are both in
your list. Two commuting checks can be measured together, which is the seed of a stabilizer code.
"

NewTheorem QI.neg_kron QI.kron_neg QI.trace_kron_mul

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
