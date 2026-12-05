module

public import Erdos1162.BinaryExtraspecialStabilizers

/-!
# Head-two mask table for the extraspecial top

`headTwoMasks` lists three pairs of 256-bit masks for an eight-point module and its augmentation
with head dimension two. For a vector outside the module in any listed row,
`fixingWords_length_le_eight_of_headTwoMasks` bounds by eight the number of extraspecial group words
that fix the vector modulo the augmentation.
-/

@[expose] public section

namespace Erdos1162.ExtraspecialBinaryModule

/-- The candidate stable module and augmentation pairs with binary head dimension two. -/
def headTwoMasks : List (BitVec 256 × BitVec 256) := [
  (57897811465722901857340597828782551627230612660980129322754812863859918929921, 57896044618658097711785492504343953926634992332820282019728792003956564819969),
  (65148951819573596840297220043180506291367780280461426260392528241360132673545, 57897811465722901857340597828782551627230612660980129322754812863859918929921),
  (68033174967769840440887906939858451149105560803546820641877549596291376780905, 65148951819573596840297220043180506291367780280461426260392528241360132673545)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- Every outside vector in a head-two row has at most eight qualifying group words. -/
theorem fixingWords_length_le_eight_of_headTwoMasks (a : BitVec 8)
    (row : BitVec 256 × BitVec 256) (hrow : row ∈ headTwoMasks)
    (ha : inMask row.1 a = false) : (fixingWords row.2 a).length ≤ 8 := by
  have check : ∀ i : Fin 256, (headTwoMasks.all fun row =>
      inMask row.1 (BitVec.ofFin i) || decide ((fixingWords row.2 (BitVec.ofFin i)).length ≤ 8)) =
      true := by decide +kernel
  have h := List.all_eq_true.mp (check a.toFin) row hrow
  simpa [ha] using h

end Erdos1162.ExtraspecialBinaryModule
