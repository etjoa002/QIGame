import Game.Levels.Measurement.L09_BellNorm

World "Measurement"
Level 10
Title "Correlations of the Bell state"

Introduction "
The closing level of this world. Measure $X$ on the first qubit of a Bell pair; the
expectation value is $\\langle\\Phi|X \\otimes 1|\\Phi\\rangle$. Measure $X$ on both and multiply the
outcomes; the expectation value is $\\langle\\Phi|X \\otimes X|\\Phi\\rangle$.

The first needs no computation of overlaps. $Z \\otimes Z$ is Hermitian, it fixes the Bell state,
and it anticommutes with $X \\otimes 1$. That is the situation of level 8. You need that $Z$ is
Hermitian, `Z_adjoint : Zᴴ = Z`, and `adjoint_kron` from Two-Qubit World.

The second follows from `XX_Phi` of Two-Qubit World and level 9.
"

namespace QI

/-- In the Bell state $X$ on one qubit has expectation zero and $X \otimes X$ has expectation one. -/
Statement bell_correlation :
    ⟪Phi, (X ⊗ 1) *ᵥ Phi⟫ = 0 ∧ ⟪Phi, (X ⊗ X) *ᵥ Phi⟫ = 1 := by
  Branch
    rw [Phi_def]
    Hint "You unfolded `Phi` in both halves. The results `XX_Phi` and `Phi_norm`, which the second half needs, are stated for `Phi` itself. Fold it back (or delete the line), then split the goal."
    Hint (hidden := true) "Type `rw [← Phi_def]`."
    rw [← Phi_def]
  Hint (hidden := true) "The goal is an \"and\". Split it into the two statements. Type `constructor`."
  constructor
  Hint (strict := true) "For the first, the check is `Z ⊗ Z`. State that it is Hermitian as an intermediate fact, with `have`, under the name `hS`."
  Hint (strict := true) (hidden := true) "Type `have hS : (Z ⊗ Z)ᴴ = Z ⊗ Z`."
  have hS : (Z ⊗ Z)ᴴ = Z ⊗ Z
  Hint (hidden := true) "The adjoint of a tensor product is taken factor by factor with `adjoint_kron`, and `Z` is Hermitian by `Z_adjoint`. Type `rw [adjoint_kron, Z_adjoint]`."
  Branch
    rw [adjoint_kron]
    Hint (hidden := true) "Go on with `Z_adjoint`. Type `rw [Z_adjoint]`."
    rw [Z_adjoint]
  rw [adjoint_kron, Z_adjoint]
  Hint "Now use `error_orth` of level 8 with this check: give it `hS`, as level 8 gave `hS` to `eigen_orth`."
  Hint (hidden := true) "Type `apply error_orth hS`."
  apply error_orth hS
  Hint "First goal: `Z ⊗ Z` and `X ⊗ 1` anticommute. Multiply qubit by qubit on both sides. On the first qubit exchange `X` and `Z`, and move the sign out of the tensor product."
  Hint (hidden := true) "Type `rw [kron_mul, kron_mul, X_mul_Z, neg_kron]`."
  Branch
    rw [kron_mul]
    Hint "The next rule is `kron_mul`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint "The next rule is `X_mul_Z`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [X_mul_Z]`."
    rw [X_mul_Z]
    Hint "The next rule is `neg_kron`, the last of this step."
    Hint (hidden := true) "Type `rw [neg_kron]`."
    rw [neg_kron]
  rw [kron_mul, kron_mul, X_mul_Z, neg_kron]
  Hint (hidden := true) "Two signs in a row and factors `1` are left: routine. Type `tidy`."
  tidy
  Hint "Second goal: `Z ⊗ Z` fixes the Bell state. Unfold `Phi` and let the operator act on each product state."
  Hint (hidden := true) "Type `rw [Phi_def, mulVec_smul, mulVec_add, kron_mulVec, kron_mulVec]`."
  Branch
    rw [Phi_def]
    Hint "The next rule is `mulVec_smul`; four rules of this step are left."
    Hint (hidden := true) "Type `rw [mulVec_smul]`."
    rw [mulVec_smul]
    Hint "The next rule is `mulVec_add`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [mulVec_add]`."
    rw [mulVec_add]
    Hint "The next rule is `kron_mulVec`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mulVec]`."
    rw [kron_mulVec]
    Hint "The next rule is `kron_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_mulVec]`."
    rw [kron_mulVec]
  rw [Phi_def, mulVec_smul, mulVec_add, kron_mulVec, kron_mulVec]
  Hint "`Z` fixes `ket0`, and gives a sign on `ket1` in both factors of the second term. Move both signs out of the tensor product."
  Hint (hidden := true) "Type `rw [Z_ket0, Z_ket1, neg_kprod, kprod_neg]`."
  Branch
    rw [Z_ket0]
    Hint "The next rule is `Z_ket1`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [Z_ket1]`."
    rw [Z_ket1]
    Hint "The next rule is `neg_kprod`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [neg_kprod]`."
    rw [neg_kprod]
    Hint "The next rule is `kprod_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [kprod_neg]`."
    rw [kprod_neg]
  rw [Z_ket0, Z_ket1, neg_kprod, kprod_neg]
  Hint (hidden := true) "The two signs cancel: routine. Type `tidy`."
  tidy
  Hint (hidden := true) "The second statement: `X ⊗ X` fixes the Bell state by Two-Qubit World, and the Bell state is normalised by level 9. Type `rw [XX_Phi, Phi_norm]`."
  Branch
    rw [XX_Phi]
    Hint (hidden := true) "Go on with `Phi_norm`. Type `rw [Phi_norm]`."
    rw [Phi_norm]
  rw [XX_Phi, Phi_norm]

end QI

Conclusion "
The outcomes of $X$ are $+1$ and $-1$. Expectation zero on one qubit means that the two are
equally likely. Expectation one for the product means that the two qubits always give the
same outcome. So measuring `X` on both qubits of a Bell pair gives `++` or `--`, each with
probability one half: each local result is equally likely, and either result determines
the other.

The same holds for $Z$, by the same argument with the two checks exchanged: $X \\otimes X$ is
Hermitian, fixes the Bell state and anticommutes with $Z \\otimes 1$, and you showed in this
level that $Z \\otimes Z$ fixes the Bell state. That a single qubit of the pair gives equally
likely outcomes in every basis is a statement about its reduced state, which is half the
identity; Quantum Channel World knows how to form a reduced state.
"

NewTheorem QI.Z_adjoint QI.Phi_norm

open QI
