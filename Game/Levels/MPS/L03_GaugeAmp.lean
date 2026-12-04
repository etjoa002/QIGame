import Game.Levels.MPS.L02_Gauge

World "MPS"
Level 3
Title "Gauge freedom"

Introduction "
On a ring the two remaining factors $T$ and $T'$ meet under the trace and cancel as well.
The tensors $A$ and $B$ of the last level therefore describe the same state.

Level 2 is in your list as `gauge_wprod`. It has three assumptions. First state what you
want from it with `have`. Then use it as you used `kron_sq` in Two-Qubit World: apply it,
and hand over the three assumptions it asks for.
"

namespace QI

/-- Two tensors related by a change of gauge have the same amplitudes. -/
Statement gauge_amp {d D : Nat} (A B : Fin d → Mat D) (T T' : Mat D) (h1 : T * T' = 1) (h2 : T' * T = 1)
    (hB : ∀ s, B s = T * A s * T') (w : List (Fin d)) : amp B w = amp A w := by
  Hint (strict := true) "State as a fact `h` what level 2 says about the ordered product of `B` along `w`."
  Hint (strict := true) (hidden := true) "Type `have h : wprod B w = T * wprod A w * T'`."
  have h : wprod B w = T * wprod A w * T'
  Hint "This is the statement of level 2, `gauge_wprod`. Apply it: Lean reads the tensors and the gauge matrices off the goal and asks for the three assumptions of that level, in their order."
  Hint (hidden := true) "Type `apply gauge_wprod`."
  apply gauge_wprod
  Hint "The first is `T * T' = 1`, which is `h1`."
  Hint (hidden := true) "Type `exact h1`."
  exact h1
  Hint "Then `T' * T = 1`."
  Hint (hidden := true) "Type `exact h2`."
  exact h2
  Hint "And the relation between `B` and `A`, for every `s`. The assumption `hB` is that whole statement, so nothing has to be introduced."
  Hint (hidden := true) "Type `exact hB`."
  exact hB
  Hint (strict := true) "You now have `h`. Write the amplitudes as traces and use `h`."
  Hint (strict := true) (hidden := true) "Type `rw [amp_def, amp_def, h]`."
  Branch
    rw [amp_def]
    Hint "The next rule is `amp_def`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [amp_def]`."
    rw [amp_def]
    Hint "The next rule is `h`, the last of this step."
    Hint (hidden := true) "Type `rw [h]`."
    rw [h]
  rw [amp_def, amp_def, h]
  Hint "Move `T'` to the front with `trace_mul_comm`, then cancel it against `T`."
  Hint (hidden := true) "Type `rw [trace_mul_comm, ← mul_assoc, h2, one_mul]`."
  Branch
    rw [trace_mul_comm]
    Hint "The next rule is `← mul_assoc`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [← mul_assoc]`."
    rw [← mul_assoc]
    Hint "The next rule is `h2`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [h2]`."
    rw [h2]
    Hint "The next rule is `one_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [one_mul]`."
    rw [one_mul]
  rw [trace_mul_comm, ← mul_assoc, h2, one_mul]

end QI

Conclusion "This freedom is what canonical forms use: one looks for a $T$ that makes the matrices satisfy a convenient condition. Level 6 starts from a tensor that satisfies such a condition; when one can be reached is a separate question."

NewTheorem QI.gauge_wprod

open QI
