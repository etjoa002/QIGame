import Game.Levels.Pauli.L09_HSq

World "Pauli"
Level 10
Title "Hadamard exchanges X and Z"

Introduction "
The closing level of this world: conjugating $X$ by $H$ gives $Z$, that is $HXH = Z$. The Hadamard operator
changes between the two bases in which $X$ and $Z$ are diagonal.

The proof has two steps. First show that $H$ can be moved through $X$ if $X$ is turned
into $Z$, that is $HX = ZH$. Then use $H^2 = 1$.

To prove an intermediate fact, write

`have h : H * X = Z * H`

The goal changes to that fact. Prove it as usual. When it is done, the original goal
returns and `h` is listed among your assumptions, ready for `rw [h]`.

You will need `smul_mul_assoc : (z • A) * B = z • (A * B)` and `add_comm : A + B = B + A`.
"

namespace QI

/-- Conjugation by the Hadamard operator turns $X$ into $Z$: $HXH = Z$. -/
Statement H_X_H : H * X * H = Z := by
  Hint (strict := true) "Start with `have h : H * X = Z * H`."
  have h : H * X = Z * H
  Hint "Unfold `H` on both sides and move the number `c` to the front of each side, with `smul_mul_assoc` on the left and `mul_smul_comm` on the right."
  Hint (hidden := true) "Type `rw [H_def, smul_mul_assoc, mul_smul_comm]`."
  Branch
    rw [H_def]
    Hint "The next rule is `smul_mul_assoc`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [smul_mul_assoc]`."
    rw [smul_mul_assoc]
    Hint "The next rule is `mul_smul_comm`, the last of this step."
    Hint (hidden := true) "Type `rw [mul_smul_comm]`."
    rw [mul_smul_comm]
  rw [H_def, smul_mul_assoc, mul_smul_comm]
  Hint "Expand both products with `add_mul` and `mul_add`, then simplify the squares."
  Hint (hidden := true) "Type `rw [add_mul, mul_add, X_sq, Z_sq]`."
  Branch
    rw [add_mul]
    Hint "The next rule is `mul_add`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [mul_add]`."
    rw [mul_add]
    Hint "The next rule is `X_sq`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [X_sq]`."
    rw [X_sq]
    Hint "The next rule is `Z_sq`, the last of this step."
    Hint (hidden := true) "Type `rw [Z_sq]`."
    rw [Z_sq]
  rw [add_mul, mul_add, X_sq, Z_sq]
  Hint "The two sides differ only in the order of the terms, and addition is commutative: `add_comm`."
  Hint (hidden := true) "Type `rw [add_comm]`."
  rw [add_comm]
  Hint "You now have `h`. Rewrite with it, then bring the two factors of `H` together."
  Hint (hidden := true) "Type `rw [h, mul_assoc, H_sq, mul_one]`."
  Branch
    rw [h]
    Hint "The next rule is `mul_assoc`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [mul_assoc]`."
    rw [mul_assoc]
    Hint "The next rule is `H_sq`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [H_sq]`."
    rw [H_sq]
    Hint "The next rule is `mul_one`, the last of this step."
    Hint (hidden := true) "Type `rw [mul_one]`."
    rw [mul_one]
  rw [h, mul_assoc, H_sq, mul_one]

end QI

Conclusion "
You have derived these identities from three relations between $X$ and $Z$, the
normalisation of `c`, and the definitions of $Y$ and $H$, without computing a matrix entry. Logic World comes next: assumptions, implications and statements about every state. After it, in Two-Qubit World, the same operators act on two qubits.
"

NewTactic «have»
NewTheorem QI.smul_mul_assoc QI.add_comm QI.H_sq

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
