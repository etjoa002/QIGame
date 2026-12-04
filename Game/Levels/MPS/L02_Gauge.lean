import Game.Levels.MPS.L01_Rotate

World "MPS"
Level 2
Title "A change of gauge"

Introduction "
Let $T$ be an invertible matrix with inverse $T'$, and replace every matrix $A_s$ by
$B_s = T A_s T'$. In a product along a chain each $T'$ meets the $T$ of the next
site and they cancel. Only the $T$ at the left end and the $T'$ at the right end remain.

The assumption `hB` holds for every `s`; `rw [hB]` uses it like any other equation.
"

namespace QI

/-- Under a change of gauge the ordered product is conjugated as a whole. -/
Statement gauge_wprod {d D : Nat} (A B : Fin d → Mat D) (T T' : Mat D) (h1 : T * T' = 1) (h2 : T' * T = 1)
    (hB : ∀ s, B s = T * A s * T') (w : List (Fin d)) :
    wprod B w = T * wprod A w * T' := by
  Hint "Induction on the chain `w`, as in Induction World. Call the first site `s` and the hypothesis `ih`."
  Hint (hidden := true) "Type `induction w with s w ih`."
  induction w with s w ih
  Hint "The empty chain: both ordered products are `1`."
  Hint (hidden := true) "Type `rw [wprod_nil, wprod_nil]`."
  Branch
    rw [wprod_nil]
    Hint "The next rule is `wprod_nil`, the last of this step."
    Hint (hidden := true) "Type `rw [wprod_nil]`."
    rw [wprod_nil]
  rw [wprod_nil, wprod_nil]
  Hint "The goal is `1 = T * 1 * T'`. The factor `1` is routine."
  Hint (hidden := true) "Type `tidy`."
  tidy
  Hint "What is left is `1 = T * T'`. The assumption `h1` has the two sides the other way round, so `exact h1` does not fit; rewriting with `h1` turns the right side into `1`."
  Hint (hidden := true) "Type `rw [h1]`."
  rw [h1]
  Hint "Peel off the first site on both sides, then use `ih` and `hB`."
  Hint (hidden := true) "Type `rw [wprod_cons, wprod_cons, ih, hB]`."
  Branch
    rw [wprod_cons]
    Hint "The next rule is `wprod_cons`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [wprod_cons]`."
    rw [wprod_cons]
    Hint "The next rule is `ih`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [ih]`."
    rw [ih]
    Hint "The next rule is `hB`, the last of this step."
    Hint (hidden := true) "Type `rw [hB]`."
    rw [hB]
  rw [wprod_cons, wprod_cons, ih, hB]
  Hint "The left side is `T * A s * T' * (T * wprod A w * T')`. Bring `T'` next to `T` by naming the factors: `mul_assoc` with `(T * A s)` as its first factor, in brackets because it is a product, then `← mul_assoc` with `T'`, twice."
  Hint (hidden := true) "Type `rw [mul_assoc (T * A s), ← mul_assoc T', ← mul_assoc T']`."
  Branch
    rw [mul_assoc (T * A s)]
    Hint "The next rule is `← mul_assoc T'`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [← mul_assoc T']`."
    rw [← mul_assoc T']
    Hint "The next rule is `← mul_assoc T'`, the last of this step."
    Hint (hidden := true) "Type `rw [← mul_assoc T']`."
    rw [← mul_assoc T']
  rw [mul_assoc (T * A s), ← mul_assoc T', ← mul_assoc T']
  Hint "Now `T' * T` appears. Cancel it with `h2` and `one_mul`."
  Hint (hidden := true) "Type `rw [h2, one_mul]`."
  Branch
    rw [h2]
    Hint "The next rule is `one_mul`, the last of this step."
    Hint (hidden := true) "Type `rw [one_mul]`."
    rw [one_mul]
  rw [h2, one_mul]
  Hint "Only brackets differ. Move them to the left, then one back, naming `T` as its first factor."
  Hint (hidden := true) "Type `rw [← mul_assoc, mul_assoc T]`."
  Branch
    rw [← mul_assoc]
    Hint "The next rule is `mul_assoc T`, the last of this step."
    Hint (hidden := true) "Type `rw [mul_assoc T]`."
    rw [mul_assoc T]
  rw [← mul_assoc, mul_assoc T]

end QI

Conclusion "The inner factors cancelled in pairs. This is why the matrices of a matrix product state are not unique."

NewTheorem QI.amp_rotate

open QI
