import Game.Levels.TwoQubit.L09_BellXX

World "TwoQubit"
Level 9
Title "An operator crosses the Bell pair"

Introduction "
The closing level of this world. Two parties share the Bell state, one qubit each. If the
first flips their qubit, the state of the pair is the same as if the second had flipped
theirs: $X \\otimes 1$ and $1 \\otimes X$ do the same to $|\\Phi\\rangle$.

No new computation with kets is needed. The previous level says that flipping both qubits
does nothing, and $X^2 = 1$. So flip both, and then the first once more.

The tools are those of Logic World: state an intermediate fact with `have`, rewrite inside
it with `rw [...] at`, and close the goal with `exact`.
"

namespace QI

/-- A bit flip on one half of the Bell state equals a bit flip on the other half. -/
Statement slide_X : (X ⊗ 1) *ᵥ Phi = (1 ⊗ X) *ᵥ Phi := by
  Hint (strict := true) "State an intermediate fact with `have h : …`: flipping both qubits and then the
  first again, `(X ⊗ 1) *ᵥ ((X ⊗ X) *ᵥ Phi)`, is the same as flipping the second,
  `(1 ⊗ X) *ᵥ Phi`. Type `⊗` as `\\otimes` and `*ᵥ` as `*\\_v`, or click them in the Symbols tab of the inventory."
  Hint (strict := true) (hidden := true) "Type `have h : (X ⊗ 1) *ᵥ ((X ⊗ X) *ᵥ Phi) = (1 ⊗ X) *ᵥ Phi`."
  have h : (X ⊗ 1) *ᵥ ((X ⊗ X) *ᵥ Phi) = (1 ⊗ X) *ᵥ Phi
  Hint (hidden := true) "First prove `h`. Combine the two operators into one with `mulVec_mulVec`, multiply site by site with `kron_mul`, and simplify `X * X` with `X_sq`. Type `rw [mulVec_mulVec, kron_mul, X_sq]`."
  Branch
    rw [mulVec_mulVec]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint (hidden := true) "Go on with `X_sq`. Type `rw [X_sq]`."
    rw [X_sq]
  rw [mulVec_mulVec, kron_mul, X_sq]
  Hint (hidden := true) "What is left is the factor `1` in `1 * X`. That is routine: `tidy`, the tool of level 1."
  tidy
  Hint "You now have `h`. It contains `(X ⊗ X) *ᵥ Phi`, which the previous level says is
  `Phi`. Rewrite inside `h`."
  Hint (hidden := true) "Type `rw [XX_Phi] at h`."
  rw [XX_Phi] at h
  Hint (hidden := true) "`h` now says exactly what the goal says. Hand it over. Type `exact h`."
  exact h

end QI

Conclusion "
For a general operator the rule is $(A \\otimes 1)|\\Phi\\rangle = (1 \\otimes A^T)|\\Phi\\rangle$, with the transpose of $A$;
for $X$ the transpose changes nothing. So what one party does to their half can be
described as done to the other half, and if $A$ is a unitary gate the other party can undo its
action on the pair by applying the inverse of $A^T$.
Teleportation and dense coding rest on this; Quantum Circuit World ends with an example.

The Bell state is also unchanged by $Z \\otimes Z$, which commutes with $X \\otimes X$ by level 5. A
state fixed by every member of a set of commuting Pauli strings is said to be stabilized
by them, and when the set singles out one state up to a factor, as these two do, it is
called a stabilizer state. The Bell state is the smallest entangled one. Measurement World checks
the claim about $Z \\otimes Z$.
"

NewTheorem QI.XX_Phi

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
