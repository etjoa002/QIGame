import Game.Levels.Stabilizer.L03_Subspace

World "Stabilizer"
Level 4
Title "An error meets the two checks"

Introduction "
Suppose the first qubit is flipped: the error is $X \\otimes 1 \\otimes 1$. The first check has a $Z$ on
that qubit, and $XZ = -ZX$, so the error and the check anticommute.

The sign appears deep inside a tensor product. The rules

`neg_kron : (-A) ⊗ B = -(A ⊗ B)` and `kron_neg : A ⊗ (-B) = -(A ⊗ B)`

move it outward, one `⊗` at a time.

The second check, $1 \\otimes Z \\otimes Z$, does not touch the first qubit. It should commute with the
same error. This level proves both statements.
"

namespace QI

/-- A bit flip on the first qubit anticommutes with the first check and commutes with the second. -/
Statement X1_checks :
    (Z ⊗ Z ⊗ (1 : Op)) * (X ⊗ (1 : Op) ⊗ (1 : Op)) = -((X ⊗ (1 : Op) ⊗ (1 : Op)) * (Z ⊗ Z ⊗ (1 : Op))) ∧
    ((1 : Op) ⊗ Z ⊗ Z) * (X ⊗ (1 : Op) ⊗ (1 : Op)) = (X ⊗ (1 : Op) ⊗ (1 : Op)) * ((1 : Op) ⊗ Z ⊗ Z) := by
  Hint "Two statements joined by \"and\": split them with `constructor`."
  constructor
  Hint "The first check. Multiply qubit by qubit on both sides."
  Hint (hidden := true) "Type `rw [kron_mul, kron_mul, kron_mul, kron_mul]`."
  Branch
    rw [kron_mul]
    Hint "The next rule is `kron_mul`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `kron_mul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `kron_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint "The left side has `Z * X` on the first qubit and the right side `X * Z`. Rewrite with `X_mul_Z`, and move the sign out through both tensor products with `neg_kron`, twice."
  Hint (hidden := true) "Type `rw [X_mul_Z, neg_kron, neg_kron]`."
  Branch
    rw [X_mul_Z]
    Hint "The next rule is `neg_kron`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [neg_kron]`."
    rw [neg_kron]
    Hint "The next rule is `neg_kron`, the last of this step."
    Hint (hidden := true) "Type `rw [neg_kron]`."
    rw [neg_kron]
  rw [X_mul_Z, neg_kron, neg_kron]
  Hint "The right side now has two signs in a row, and only factors of `1` are left besides: routine."
  Hint (hidden := true) "Type `tidy`."
  tidy
  Hint "The second check. Multiply qubit by qubit again."
  Hint (hidden := true) "Type `rw [kron_mul, kron_mul, kron_mul, kron_mul]`."
  Branch
    rw [kron_mul]
    Hint "The next rule is `kron_mul`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `kron_mul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `kron_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint "No sign this time, only factors of `1` in four different products: routine."
  Hint (hidden := true) "Type `tidy`."
  tidy

/-- A bit flip on the first qubit anticommutes with the first check. -/
theorem ZZI_anti_X1 : (Z ⊗ Z ⊗ (1 : Op)) * (X ⊗ (1 : Op) ⊗ (1 : Op)) = -((X ⊗ (1 : Op) ⊗ (1 : Op)) * (Z ⊗ Z ⊗ (1 : Op))) := X1_checks.1
/-- A bit flip on the first qubit commutes with the second check. -/
theorem IZZ_comm_X1 : ((1 : Op) ⊗ Z ⊗ Z) * (X ⊗ (1 : Op) ⊗ (1 : Op)) = (X ⊗ (1 : Op) ⊗ (1 : Op)) * ((1 : Op) ⊗ Z ⊗ Z) := X1_checks.2

end QI

Conclusion "The error and the first check overlap on one qubit, where one has $X$ and the other $Z$: they anticommute. The second check acts on other qubits, and operators that act on different qubits commute. Both results return in the level on the syndrome."

open QI
