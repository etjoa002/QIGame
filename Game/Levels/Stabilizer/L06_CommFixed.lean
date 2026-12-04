import Game.Levels.Stabilizer.L04_ErrorChecks

World "Stabilizer"
Level 5
Title "Commuting keeps a state fixed"

Introduction "
In Logic World you proved `syndrome`: if $F$ anticommutes with $S$, and $S$ fixes $\\psi$, then
$S$ sends $F\\psi$ to its negative. Here is the companion statement for an $F$ that
commutes with $S$: then $F\\psi$ is still fixed.

The statement begins with \"for all\" and has two premises, so the proof begins with `intro`.
Recall `mulVec_mulVec : A *ᵥ (B *ᵥ ψ) = (A * B) *ᵥ ψ`.
"

namespace QI

/-- If $F$ commutes with $S$ and $S$ fixes $\psi$, then $S$ fixes $F\psi$. -/
Statement comm_fixed {n : Nat} : ∀ S F : Mat n, S * F = F * S →
    ∀ ψ : Vec n, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = F *ᵥ ψ := by
  Hint "Introduce the operators, the commutation relation, the state, and the fact that it is fixed, all with one `intro`. Call them `S`, `F`, `h`, `ψ` and `hψ`."
  Hint (hidden := true) "Type `intro S F h ψ hψ`."
  intro S F h ψ hψ
  Hint (hidden := true) "Combine the two operators into a product with `mulVec_mulVec` and exchange them with `h`. Type `rw [mulVec_mulVec, h]`."
  Branch
    rw [mulVec_mulVec]
    Hint (hidden := true) "Go on with `h`. Type `rw [h]`."
    rw [h]
  rw [mulVec_mulVec, h]
  Hint (hidden := true) "Split the product `F * S` again with `← mulVec_mulVec`, so that `S` acts on `ψ` first, and use `hψ`. Type `rw [← mulVec_mulVec, hψ]`."
  Branch
    rw [← mulVec_mulVec]
    Hint (hidden := true) "Go on with `hψ`. Type `rw [hψ]`."
    rw [hψ]
  rw [← mulVec_mulVec, hψ]

end QI

Conclusion "An operator that commutes with every check maps the code space to itself. You will use `comm_fixed` in the next level and its idea at the end of the world."

open QI
