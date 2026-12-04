import Game.Levels.MPS2.L01_OneQubit

World "MPS2"
Level 2
Title "The same projector at both ends"

Introduction "
When a qubit is added, a projector of the GHZ tensor will stand at each end of the product
under the trace. Two cases occur. In this level the two projectors are the same.

Let $P$ be equal to its own square. Then

$\\operatorname{tr}(PBP) = \\operatorname{tr}(BP)$,

because the trace is cyclic, `trace_mul_comm : trace (A * B) = trace (B * A)`: the $P$ at the
back moves to the front and meets the other one.
"

namespace QI

/-- If $P^2 = P$, then $\operatorname{tr}(PBP) = \operatorname{tr}(BP)$. -/
Statement trace_same {n : Nat} {P : Mat n} (h : P * P = P) (B : Mat n) : trace (P * B * P) = trace (B * P) := by
  Hint "Move the last factor `P` to the front with `trace_mul_comm`."
  Hint (hidden := true) "Type `rw [trace_mul_comm]`."
  rw [trace_mul_comm]
  Hint "The goal contains `P * (P * B)`. Bring the two `P` together with `← mul_assoc` and use the assumption `h`."
  Hint (hidden := true) "Type `rw [← mul_assoc, h]`."
  Branch
    rw [← mul_assoc]
    Hint "The next rule is `h`, the last of this step."
    Hint (hidden := true) "Type `rw [h]`."
    rw [h]
  rw [← mul_assoc, h]
  Hint "The two sides differ by the order under the trace."
  Hint (hidden := true) "Type `rw [trace_mul_comm]`."
  rw [trace_mul_comm]

end QI

Conclusion "You will use this as `trace_same P0_sq`: the name of the rule, followed by the fact that the projector equals its own square."

NewTheorem QI.ghz_one_site QI.trace_mul_comm

open QI
