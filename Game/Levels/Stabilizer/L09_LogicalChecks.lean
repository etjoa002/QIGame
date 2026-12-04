import Game.Levels.Stabilizer.L08_Recover

World "Stabilizer"
Level 8
Title "An operator on the code space"

Introduction "
How does one act on the stored qubit without leaving the code space? By `comm_fixed`, with
an operator that commutes with both checks. Flipping all three qubits, $X \\otimes X \\otimes X$, is a
candidate.

It meets the first check $Z \\otimes Z \\otimes 1$ on two qubits. Each gives a sign, and two signs
cancel. You compute this as in level 4.

For the second check $1 \\otimes Z \\otimes Z$ there is a shorter way. Lean reads `X ⊗ X ⊗ X` as
`(X ⊗ X) ⊗ X`, a pair of qubits and a single one, and `1 ⊗ Z ⊗ Z` as `(1 ⊗ Z) ⊗ Z`. On the
pair, $X \\otimes X$ and $1 \\otimes Z$ meet only on qubit 2 and so anticommute; on the third qubit, $X$
and $Z$ anticommute too. In Two-Qubit World you proved

`kron_anti_anti : A * B = -(B * A) → C * D = -(D * C) → (A ⊗ C) * (B ⊗ D) = (B ⊗ D) * (A ⊗ C)`

for factors of any size. Here `A = X ⊗ X` and `B = 1 ⊗ Z` act on the pair, and `C = X`,
`D = Z` on the third qubit. Mind the letters: in this rule `A` and `B` belong to the same
part of the system, not to the same operator as in `kron_mul`.
"

namespace QI

/-- $X \otimes X \otimes X$ commutes with both checks. -/
Statement XXX_comm :
    (X ⊗ X ⊗ X) * (Z ⊗ Z ⊗ (1 : Op)) = (Z ⊗ Z ⊗ (1 : Op)) * (X ⊗ X ⊗ X)
    ∧ (X ⊗ X ⊗ X) * ((1 : Op) ⊗ Z ⊗ Z) = ((1 : Op) ⊗ Z ⊗ Z) * (X ⊗ X ⊗ X) := by
  Hint (hidden := true) "The goal is an `∧`. Split it. Type `constructor`."
  constructor
  Hint (hidden := true) "First check. Multiply qubit by qubit. Type `rw [kron_mul, kron_mul, kron_mul, kron_mul]`."
  Branch
    rw [kron_mul]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint "The left side has `X * Z` on the first two qubits. After `X_mul_Z` it contains `-(Z * X) ⊗ -(Z * X)`. Move both signs out of that tensor product, the left one first with `neg_kron` and then the right one with `kron_neg`. In the other order `neg_kron` would act on the outer tensor product."
  Hint (hidden := true) "Type `rw [X_mul_Z, neg_kron, kron_neg]`."
  Branch
    rw [X_mul_Z]
    Hint "The next rule is `neg_kron`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [neg_kron]`."
    rw [neg_kron]
    Hint "The next rule is `kron_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_neg]`."
    rw [kron_neg]
  rw [X_mul_Z, neg_kron, kron_neg]
  Hint (hidden := true) "Two signs in a row, and factors `1` on the third qubit: routine. Type `tidy`."
  tidy
  Hint "Second check. On the pair and on the single qubit the two operators anticommute, so the two signs cancel: that is `kron_anti_anti`. Apply it."
  Hint (hidden := true) "Type `apply kron_anti_anti`."
  apply kron_anti_anti
  Hint "It asks first for the pair: `X ⊗ X` and `1 ⊗ Z` anticommute. Multiply qubit by qubit, exchange `X` and `Z` on the second qubit, and move the sign out of the tensor product with `kron_neg`."
  Hint (hidden := true) "Type `rw [kron_mul, kron_mul, X_mul_Z, kron_neg]`."
  Branch
    rw [kron_mul]
    Hint "The next rule is `kron_mul`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `X_mul_Z`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [X_mul_Z]`."
    rw [X_mul_Z]
    Hint "The next rule is `kron_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_neg]`."
    rw [kron_neg]
  rw [kron_mul, kron_mul, X_mul_Z, kron_neg]
  Hint (hidden := true) "The two sides differ only by factors `1`: routine. Type `tidy`."
  tidy
  Hint (hidden := true) "The last goal says that `X` and `Z` anticommute on the single qubit; that is `X_mul_Z`. Type `exact X_mul_Z`."
  exact X_mul_Z

end QI

Conclusion "$X \\otimes X \\otimes X$ commutes with both checks. By `comm_fixed` it maps code states to code states. Two tensor products of $1$, $X$ and $Z$ commute when the number of qubits on which one has `X` and the other `Z` is even, and anticommute when it is odd."

open QI
