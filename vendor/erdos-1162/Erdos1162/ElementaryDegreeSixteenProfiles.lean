module

public import Erdos1162.NumberedBinaryPairFrame
public import Erdos1162.ElementaryEightKernelBound
public import Erdos1162.BinaryDegreeSixteenTopProfiles
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Normal generation of transitive binary groups of degree sixteen

A normal subgroup of order at most `2^k` in a finite `2`-group needs at most `k` normal generators.
For a permutation `2`-group on eight pairs with transitive elementary abelian top, the top has order
eight. Under `RegularEightSeedBound`, a normal subgroup that needs at least five ambient normal
generators and has proper top image has top image of index two. Under the same seed bound, every
normal subgroup of a transitive degree-sixteen `2`-group needs at most six normal generators
(`normalGenerationNumber_le_six_of_card_eq_sixteen`).
-/

public section

open Equiv MulAction

namespace Erdos1162

/-- A binary normal subgroup of cardinality at most `2^k` needs at most `k`
ambient normal generators. -/
theorem normalGen_le_of_binary_card_le_pow {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] {k : ℕ} (hn : Nat.card N ≤ 2^k) : normalGenerationNumber N ≤ k := by
  have hpos : 1 ≤ Nat.card (Subgroup.normalClosure (relativeBurnsideDefects N)) := Nat.card_pos
  exact normalGen_le_of_card_le_relativeBurnside_card hG N
    (hn.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2^k) hpos))

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

omit [Finite X] in
/-- The elementary top of a transitive eight-block pair frame has order eight. -/
theorem card_top_eq_eight_of_elementary (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) :
    Nat.card F.blockPerm.range = 8 := by
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq u)
  obtain ⟨_,c,_⟩ := elementaryBinary_action_chart (0 : Fin 8) 3 (by simp) ht
  rw [Nat.card_congr c.toEquiv]
  change Nat.card (Fin 3 → ZMod 2) = 8
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The regular eight-point seed bound supplies the elementary half of the
original sixteen-point ceiling. -/
theorem normalGen_le_six_of_elementary_top
    (hRegular : RegularEightSeedBound) (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ 6 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ 3 := by
    rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _]
    exact F.normalGen_le_three_of_elementary_eight_top hRegular hsq _ inf_le_right
  have htop : normalGenerationNumber (N.map f) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective f hf)
    exact (Subgroup.card_le_card_group _).trans_eq (F.card_top_eq_eight_of_elementary hsq)
  exact normalGenerationNumber_le_add_of_le f hf N hker htop

/-- A rank-five normal above a proper actual elementary top image saturates
both bounds, and its actual top image has index two. -/
theorem elementary_top_rank_five_saturates_of_proper_image
    (hRegular : RegularEightSeedBound) (hU : IsPGroup 2 U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hnot : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    normalGenerationNumber (N ⊓ F.blockKernel) = 3 ∧ normalGenerationNumber (N.map F.blockPerm.rangeRestrict) = 2 ∧
      (N.map F.blockPerm.rangeRestrict).index = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance _ hf
  have hTop := hU.of_surjective f hf
  have hk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hker : normalGenerationNumber (N ⊓ f.ker) ≤ 3 := by
    rw [hk]
    exact F.normalGen_le_three_of_elementary_eight_top hRegular hsq _ inf_le_right
  have htCard := F.card_top_eq_eight_of_elementary hsq
  have hPidx := (N.map f).one_lt_index_of_ne_top hnot
  have hPsize := (N.map f).index_mul_card
  rw [htCard] at hPsize
  have hPsize₂ := Nat.mul_le_mul_right (Nat.card (N.map f)) hPidx
  rw [hPsize] at hPsize₂
  have hPcard : Nat.card (N.map f) ≤ 4 := by omega
  have hP : normalGenerationNumber (N.map f) ≤ 2 := normalGen_le_of_binary_card_le_pow hTop _ hPcard
  have hsum := normalGenerationNumber_le_inf_ker_add_map f hf N
  have hke : normalGenerationNumber (N ⊓ f.ker) = 3 := by omega
  have hpe : normalGenerationNumber (N.map f) = 2 := by omega
  have hPbig : 2 < Nat.card (N.map f) := by
    by_contra! hsmall
    have h := normalGen_le_of_binary_card_le_pow hTop (N.map f) (k := 1) hsmall
    omega
  have hindex : (N.map f).index = 2 := by nlinarith
  exact ⟨hk ▸ hke,hpe,hindex⟩

end CyclicBlockCoordinates

/-- In a transitive binary action on sixteen points, the regular eight-point
seed bound gives at most six ambient normal generators for every normal subgroup. -/
theorem normalGenerationNumber_le_six_of_card_eq_sixteen {X : Type} [Finite X]
    (hRegular : RegularEightSeedBound) (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ 6 := by
  obtain ⟨F, hF⟩ := exists_transitive_binary_frame_fin U hU 8 (by decide +kernel) hX
  let : IsPretransitive F.blockPerm.range (Fin 8) := hF
  by_cases hsq : ∀ g : U, (F.blockPerm g)^2 = 1
  · exact F.normalGen_le_six_of_elementary_top hRegular hU hsq N
  · exact F.normalGen_le_six_of_nontrivial_square hU hsq N

/-- info: 'Erdos1162.normalGenerationNumber_le_six_of_card_eq_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGenerationNumber_le_six_of_card_eq_sixteen

end Erdos1162
