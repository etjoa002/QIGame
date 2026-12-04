import Game.Levels.TwoQubit.L05_TwoSigns

World "TwoQubit"
Level 6
Title "Unitaries on two sites"

Introduction "
The example at the end of level 5, that $X \\otimes X$ and $Z \\otimes Z$ commute, is in your list as
`XX_comm_ZZ`.

The adjoint $U^\\dagger$ of an operator $U$ is written `Uᴴ`. An operator is unitary when its adjoint
undoes it from both sides: $U^\\dagger U = 1$ and $U U^\\dagger = 1$. For square matrices each of the two
implies the other, but the rules of this game do not prove that, so both are stated.

The unitarity of $U$ and of $V$ is given as the assumptions `hU` and `hV`. Each is an
\"and\" of two equations, and so is the goal. As in Logic World, `cases hU with h1 h2`
takes an assumption apart and `constructor` splits the goal.

The adjoint of a tensor product is taken site by site, $(A \\otimes B)^\\dagger = A^\\dagger \\otimes B^\\dagger$:

`adjoint_kron : (A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`
"

namespace QI

/-- The tensor product of two unitaries is unitary. -/
Statement kron_unitary (U V : Op) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (U ⊗ V)ᴴ * (U ⊗ V) = 1 ∧ (U ⊗ V) * (U ⊗ V)ᴴ = 1 := by
  Branch
    constructor
    Hint "You split the goal first, so `hU` and `hV` are still statements with \"and\". Take `hU` apart."
    Hint (hidden := true) "Type `cases hU with h1 h2`."
    cases hU with h1 h2
    Hint "Now take `hV` apart."
    Hint (hidden := true) "Type `cases hV with h3 h4`."
    cases hV with h3 h4
    rw [adjoint_kron, kron_mul]
    rw [h1, h3, one_kron_one]
    Hint "The four equations were assumptions of the first goal only. Here `hU` and `hV` are still in one piece: take `hU` apart again."
    Hint (hidden := true) "Type `cases hU with h1 h2`."
    cases hU with h1 h2
    Hint "And `hV` again."
    Hint (hidden := true) "Type `cases hV with h3 h4`."
    cases hV with h3 h4
  Hint (hidden := true) "Take `hU` apart into its two equations. Call them `h1` and `h2`. Type `cases hU with h1 h2`."
  cases hU with h1 h2
  Hint (hidden := true) "Take `hV` apart into its two equations. Call them `h3` and `h4`. Type `cases hV with h3 h4`."
  cases hV with h3 h4
  Branch
    rw [adjoint_kron]
    Hint "You rewrote before splitting, and the adjoint is now distributed in both halves. Split the goal now, or first multiply site by site in both halves with `rw [kron_mul, kron_mul]`."
    Hint (hidden := true) "Type `constructor`."
    Branch
      rw [kron_mul]
      Hint (hidden := true) "Go on with `kron_mul`, for the second half. Type `rw [kron_mul]`."
      rw [kron_mul]
    rw [kron_mul, kron_mul]
    Hint "Both halves are ready for your four equations: after the split, `{h1}` and `{h3}` serve the first half, `{h2}` and `{h4}` the second. Split the goal."
    Hint (hidden := true) "Type `constructor`."
    constructor
  Hint (hidden := true) "The goal is an \"and\". Split it. Type `constructor`."
  constructor
  Hint "First equation. Distribute the adjoint over the sites, then multiply site by site."
  Hint (hidden := true) "Type `rw [adjoint_kron, kron_mul]`."
  Branch
    rw [adjoint_kron]
    Hint "The next rule is `kron_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [adjoint_kron, kron_mul]
  Hint (hidden := true) "The sites carry `Uᴴ * U` and `Vᴴ * V`. Two of your four equations say what they are; then both sites carry the identity, which `one_kron_one` turns into `1`. Type `rw [{h1}, {h3}, one_kron_one]`."
  Branch
    rw [h1]
    Hint (hidden := true) "Go on with `{h3}`. Type `rw [{h3}]`."
    rw [h3]
    Hint (hidden := true) "Go on with `one_kron_one`. Type `rw [one_kron_one]`."
    rw [one_kron_one]
  rw [h1, h3, one_kron_one]
  Hint (hidden := true) "Second equation. Distribute the adjoint over the sites with `adjoint_kron`, then multiply site by site with `kron_mul`. Type `rw [adjoint_kron, kron_mul]`."
  Branch
    rw [adjoint_kron]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [adjoint_kron, kron_mul]
  Hint (hidden := true) "This time the sites carry `U * Uᴴ` and `V * Vᴴ`. Use the other two equations, `{h2}` and `{h4}`, then `one_kron_one`. Type `rw [{h2}, {h4}, one_kron_one]`."
  Branch
    rw [h2]
    Hint (hidden := true) "Go on with `{h4}`. Type `rw [{h4}]`."
    rw [h4]
    Hint (hidden := true) "Go on with `one_kron_one`. Type `rw [one_kron_one]`."
    rw [one_kron_one]
  rw [h2, h4, one_kron_one]

end QI

Conclusion "
Gates applied in parallel to different qubits form a unitary.
"

NewTheorem QI.adjoint_kron QI.kron_anti_anti QI.XX_comm_ZZ
NewDefinition QI.adjoint

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
