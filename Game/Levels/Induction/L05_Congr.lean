import Game.Levels.Induction.L04_Sum

World "Induction"
Level 5
Title "Rewriting inside a sum"

Introduction "
`rw` cannot reach a term inside a sum when that term depends on the index `s`. The way
in is the rule

`finSum_congr h : (∑ s, f s) = ∑ s, g s`

where `h` is a proof of `∀ s, f s = g s`. You first prove the equation for every `s` with
`have` and `intro`, and then rewrite the whole sum with `finSum_congr h`.

The trace of a sum is the sum of the traces:

`trace_finSum : trace (∑ s, f s) = ∑ s, trace (f s)`

In this level you state a fact for every index yourself. Type `∀` as `\\forall`, or click it
in the Symbols tab of the inventory. It is followed by the index and a comma: `∀ s, …`.
"

namespace QI

/-- Under the trace, the right factor of every term of a sum can be moved to the front. -/
Statement sum_cyclic {d D : Nat} (A B : Fin d → Mat D) (M : Mat D) :
    trace (∑ s, A s * M * B s) = trace ((∑ s, B s * A s) * M) := by
  Branch
    rw [trace_finSum]
    Hint (strict := true) "You moved the trace inside the sum first. Each term is now `trace (A s * M * B s)`. State as a fact `h`, beginning with `∀ s`, that it equals `trace (B s * A s * M)`."
    Hint (strict := true) (hidden := true) "Type `have h : ∀ s, trace (A s * M * B s) = trace (B s * A s * M)`."
    have h : ∀ s, trace (A s * M * B s) = trace (B s * A s * M)
  Hint (strict := true) "State what cyclicity does to one term, as a fact `h` that begins with `∀ s`: the trace of `A s * M * B s` equals the trace of `B s * A s * M`."
  Hint (strict := true) (hidden := true) "Type `have h : ∀ s, trace (A s * M * B s) = trace (B s * A s * M)`."
  have h : ∀ s, trace (A s * M * B s) = trace (B s * A s * M)
  Hint (hidden := true) "The fact to prove begins with `∀ s`. Fix an index. Type `intro s`."
  intro s
  Hint (hidden := true) "Cyclicity of the trace moves `B s` to the front. Then regroup so that `B s * A s` stands together. Type `rw [trace_mul_comm, ← mul_assoc]`."
  Branch
    rw [trace_mul_comm]
    Hint (hidden := true) "Go on with `← mul_assoc`. Type `rw [← mul_assoc]`."
    rw [← mul_assoc]
  rw [trace_mul_comm, ← mul_assoc]
  Hint "You have `h`. Move the trace inside the sum and rewrite every term: `rw [trace_finSum, finSum_congr h]`."
  Branch
    rw [trace_finSum]
    Hint "The next rule is `finSum_congr h`, the last of this step."
    Hint (hidden := true) "Type `rw [finSum_congr h]`."
    rw [finSum_congr h]
  rw [trace_finSum, finSum_congr h]
  Hint "Take the trace out again, and then the factor `M`."
  Hint (hidden := true) "Type `rw [← trace_finSum, ← finSum_mul]`."
  Branch
    rw [← trace_finSum]
    Hint "The next rule is `← finSum_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [← finSum_mul]`."
    rw [← finSum_mul]
  rw [← trace_finSum, ← finSum_mul]

end QI

Conclusion "
This identity returns in Matrix Product State World, for a tensor in canonical form. The
same algebra is the reason a quantum channel preserves the trace.

The remaining levels of this world build registers of any number of qubits.
"

NewTheorem QI.finSum_congr QI.trace_finSum

open QI
