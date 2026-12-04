import Game.Levels.Stabilizer.L07_Syndrome

World "Stabilizer"
Level 7
Title "Undoing the error"

Introduction "
If at most one bit flip occurred, the syndrome $(-1, +1)$ says that the first qubit was
flipped. The correction is to flip it again. This restores every state of the three
qubits, whether it is a code state or not, because $X^2 = 1$.

You need `mulVec_mulVec : A *ᵥ (B *ᵥ ψ) = (A * B) *ᵥ ψ` from Logic World and
`one_kron_one : 1 ⊗ 1 = 1` from Two-Qubit World, which holds for identities of any size.
"

namespace QI

/-- Flipping the first qubit twice restores the state. -/
Statement recover (ψ : Vec (2 * 2 * 2)) :
    (X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ((X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ψ) = ψ := by
  Hint "Combine the two operators into one with `mulVec_mulVec`, multiply qubit by qubit, and use `X_sq` on the first qubit."
  Hint (hidden := true) "Type `rw [mulVec_mulVec, kron_mul, kron_mul, X_sq]`."
  Branch
    rw [mulVec_mulVec]
    Hint "The next rule is `kron_mul`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `kron_mul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `X_sq`, the last of this step."
    Hint (hidden := true) "Type `rw [X_sq]`."
    rw [X_sq]
  rw [mulVec_mulVec, kron_mul, kron_mul, X_sq]
  Hint (hidden := true) "The other two qubits carry `1 * 1`: removing it is routine. Type `tidy`."
  tidy
  Hint (hidden := true) "The operator is now `1 ⊗ 1 ⊗ 1`. Collect the three identities into one with `one_kron_one`, twice. Type `rw [one_kron_one, one_kron_one]`."
  Branch
    rw [one_kron_one]
    Hint (hidden := true) "Go on with `one_kron_one`. Type `rw [one_kron_one]`."
    rw [one_kron_one]
  rw [one_kron_one, one_kron_one]
  Hint (hidden := true) "The identity acting on a state does nothing: removing it is routine. Type `tidy`."
  tidy

end QI

Conclusion "Measure the checks, read the syndrome, apply the matching flip: when at most one bit flip has occurred, that is one round of error correction. Level 6 needed $\\psi$ to be a code state, so that the checks locate the flip; the repair itself works on every state, because $X \\otimes 1 \\otimes 1$ is its own inverse."

open QI
