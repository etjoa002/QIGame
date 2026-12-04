import Game.Levels.Channel.L08_FirstHalf

World "Channel"
Level 9
Title "The joint state"

Introduction "
Now the gate on the right. A product of two sums has four terms. To obtain them in the
order of the goal, distribute with `add_mul` first and then with `mul_add`, twice.

At the end one bracket must be moved in a chosen place. As in level 2, you can say what
the letters of a rule stand for: `mul_assoc P1 X X` is the rule
`P1 * X * X = P1 * (X * X)` and is used nowhere else.
"

namespace QI

/-- The state of system and environment after the interaction. -/
Statement joint (ρ : Op) : CNOT * (ρ ⊗ P0) * CNOT =
    (P0 * ρ * P0) ⊗ P0 + (P0 * ρ * P1) ⊗ (P0 * X) + ((P1 * ρ * P0) ⊗ (P1 * X) + (P1 * ρ * P1) ⊗ P1) := by
  Hint "Insert the result of level 8, `CNOT_env`, unfold the remaining gate and distribute."
  Hint (hidden := true) "Type `rw [CNOT_env, CNOT_def, add_mul, mul_add, mul_add]`."
  Branch
    rw [CNOT_env]
    Hint "The next rule is `CNOT_def`; four rules of this step are left."
    Hint (hidden := true) "Type `rw [CNOT_def]`."
    rw [CNOT_def]
    Hint "The next rule is `add_mul`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [add_mul]`."
    rw [add_mul]
    Hint "The next rule is `mul_add`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [mul_add]`."
    rw [mul_add]
    Hint "The next rule is `mul_add`, the last of this step."
    Hint (hidden := true) "Type `rw [mul_add]`."
    rw [mul_add]
  rw [CNOT_env, CNOT_def, add_mul, mul_add, mul_add]
  Hint (hidden := true) "Four products of tensor products: use the mixed-product rule `kron_mul`, four times. Type `rw [kron_mul, kron_mul, kron_mul, kron_mul]`."
  Branch
    rw [kron_mul]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
    Hint (hidden := true) "Go on with `kron_mul`. Type `rw [kron_mul]`."
    rw [kron_mul]
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint (hidden := true) "Two of the second factors are a product with `1`, namely `P0 * 1` and `P1 * X * 1`: routine. Type `tidy`."
  tidy
  Hint "The last term has `P1 * X * X` as its second factor. Move the bracket there and use `X_sq`. Give `mul_assoc` its three factors, so that it moves this bracket and no other."
  Hint (hidden := true) "Type `rw [mul_assoc P1 X X, X_sq]`."
  Branch
    rw [mul_assoc P1 X X]
    Hint "The next rule is `X_sq`, the last of this step."
    Hint (hidden := true) "Type `rw [X_sq]`."
    rw [X_sq]
  rw [mul_assoc P1 X X, X_sq]
  Hint (hidden := true) "That leaves `P1 * 1`: routine again. Type `tidy`."
  tidy

end QI

Conclusion "
Read the four terms. The second factors are matrices with a single entry $1$: $P_0$ in the
upper left corner, $P_0X$ in the upper right, $P_1X$ in the lower left and $P_1$ in the
lower right; in bra-ket notation $|0\\rangle\\langle 0|$, $|0\\rangle\\langle 1|$, $|1\\rangle\\langle 0|$, $|1\\rangle\\langle 1|$. The diagonal blocks
of the qubit, $P_0\\rho P_0$ and $P_1\\rho P_1$, which carry its populations, stand beside
the records $|0\\rangle\\langle 0|$ and $|1\\rangle\\langle 1|$ of the environment. The off-diagonal blocks,
$P_0\\rho P_1$ and $P_1\\rho P_0$, which carry its coherences, stand beside $|0\\rangle\\langle 1|$ and
$|1\\rangle\\langle 0|$. The coherences have not disappeared: they have become coherences of the pair. If
the qubit starts in $(|0\\rangle + |1\\rangle)/\\sqrt{2}$, this joint state is the density operator of the Bell
state $(|00\\rangle + |11\\rangle)/\\sqrt{2}$, the state $|\\Phi\\rangle$ of Two-Qubit World.
"

NewTheorem QI.CNOT_env

open QI
