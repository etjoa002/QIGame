import Game.Levels.Probability.L02_NotZero

World "Probability"
Level 3
Title "Two different states"

Introduction "
The states $|0\\rangle$ and $|1\\rangle$ are orthogonal, and $|0\\rangle$ is normalised. If they were the same
vector, the overlaps $\\langle 0|1\\rangle = 0$ and $\\langle 0|0\\rangle = 1$ would be the same number.

This time work forwards. State the known overlap as a fact with `have`, and change it with
`rw … at` until it says `1 = 0`. For a fact named `h1`, the line `rw [ket0_ket1] at h1`
rewrites inside `h1` and leaves the goal alone, as in level 1 of Logic World.
"

namespace QI

/-- The two basis states of a qubit are different vectors. -/
Statement ket0_ne_ket1 : ket0 ≠ ket1 := by
  Hint "Assume that the two states are equal. Call the assumption `h`."
  Hint (hidden := true) "Type `intro h`."
  intro h
  Hint (strict := true) "State the overlap that is known to be zero, `⟪ket0, ket1⟫ = 0`, as a fact `h1`."
  Hint (strict := true) (hidden := true) "Type `have h1 : ⟪ket0, ket1⟫ = 0`."
  have h1 : ⟪ket0, ket1⟫ = 0
  Hint "This is a fact from Measurement World."
  Hint (hidden := true) "Type `exact inner_ket0_ket1`."
  exact inner_ket0_ket1
  Hint "In `{h1}`, replace `ket1` by `ket0`, using `{h}` from right to left. The overlap of `ket0` with itself is known."
  Hint (hidden := true) "Type `rw [← {h}, inner_ket0_ket0] at {h1}`."
  Branch
    rw [← h] at h1
    Hint "The next rule is `inner_ket0_ket0`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_ket0_ket0] at {h1}`."
    rw [inner_ket0_ket0] at h1
  rw [← h, inner_ket0_ket0] at h1
  Hint "`{h1}` now says `1 = 0`. That is impossible: apply `one_ne_zero`."
  Hint (hidden := true) "Type `apply one_ne_zero`."
  apply one_ne_zero
  Hint "The goal is `1 = 0`, which is `{h1}`."
  Hint (hidden := true) "Type `exact {h1}`."
  exact h1

end QI

Conclusion "Two orthogonal normalised vectors are different: the same proof works for any such pair."

NewTheorem QI.ne_zero_of_norm

open QI
