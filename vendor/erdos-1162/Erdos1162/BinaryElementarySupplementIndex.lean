module

public import Erdos1162.RelativeBurnsideExact
public import Erdos1162.CyclicBlockCoordinateExistence
public import Mathlib.GroupTheory.Rank

/-!
# Index two from an elementary binary supplement

If a normal subgroup `N` has a supplement `E` of exponent two, then `N` and `G` have the same
relative Burnside denominator, and for a 2-group with `[G : N] = 2^j` the normal generation numbers
satisfy `ngen(N) + j = ngen(G)`
(`normalGen_add_indexExponent_eq_top_of_binary_elementary_supplement`). Hence a proper such `N` with
at least `r` normal generators in a group of rank at most `r + 1` has index two, which applies to
normal subgroups with full image in a pair block action
(`CyclicBlockCoordinates.index_two_of_full_top_image`).
-/

public section

open Equiv
open scoped commutatorElement

namespace Erdos1162

/-- An elementary binary supplement gives the same relative Frattini denominator
for the normal subgroup and for the whole group. -/
theorem relativeBurnsideDenominator_top_eq_of_binary_elementary_supplement
    {G : Type*} [Group G] (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤)
    (hexp : ∀ e : E, e^2 = 1) :
    relativeBurnsideDenominator (⊤ : Subgroup G) = relativeBurnsideDenominator N := by
  let D := relativeBurnsideDenominator N
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
  let Q := G ⧸ D
  let q : G →* Q := QuotientGroup.mk' D
  have hcomm (g n : G) (hn : n ∈ N) : Commute (q g) (q n) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    change ((⁅g,n⁆ : G) : Q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  have hsq (x : Q) : x^2 = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D x
    obtain ⟨e,he,n,hn,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
    have he₂ : e^2 = 1 := congrArg Subtype.val (hexp ⟨e,he⟩)
    have hn₂ : (q n)^2 = 1 := by
      rw [← map_pow]
      change ((n^2 : G) : Q) = 1
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure (Or.inr ⟨⟨n,hn⟩,rfl⟩)
    change (q (e*n))^2 = 1
    rw [map_mul,(hcomm e n hn).mul_pow,← map_pow,he₂,map_one,hn₂,one_mul]
  have hinv (x : Q) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq x)
  have hQ : IsMulCommutative Q := IsMulCommutative.of_comm fun x y => by
    calc
      x*y = (x*y)⁻¹ := (hinv _).symm
      _ = y*x := by rw [mul_inv_rev,hinv y,hinv x]
  have hc : commutator G ≤ D := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ
  apply le_antisymm _ (relativeBurnsideDenominator_mono le_top)
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,n⟩,rfl⟩ | ⟨n,rfl⟩)
  · exact hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.property)
  · change (n.val)^2 ∈ D
    apply (QuotientGroup.eq_one_iff (N := D) _).mp
    change q (n.val^2) = 1
    rw [map_pow]
    exact hsq _

/-- Relative normal generation and the index exponent add to the ambient
normal generator number when the normal subgroup has an elementary supplement. -/
theorem normalGen_add_indexExponent_eq_top_of_binary_elementary_supplement
    {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤) (hexp : ∀ e : E, e^2 = 1)
    {j : ℕ} (hidx : N.index = 2^j) : normalGenerationNumber N + j = normalGenerationNumber (⊤ : Subgroup G) := by
  have hD := relativeBurnsideDenominator_top_eq_of_binary_elementary_supplement E N hsup hexp
  apply Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
  change (2 : ℕ)^(normalGenerationNumber N+j) = 2^normalGenerationNumber (⊤ : Subgroup G)
  rw [pow_add,← hidx,← relativeBurnside_relIndex_eq_pow_normalGen hG N,
    ← relativeBurnside_relIndex_eq_pow_normalGen hG (⊤ : Subgroup G),hD,Subgroup.relIndex_top_right]
  exact (relativeBurnsideDenominator N).relIndex_mul_index (relativeBurnsideDenominator_le N)

/-- The ambient rank budget leaves index two for a proper normal subgroup with
an elementary binary supplement and at least `r` ambient normal generators. -/
theorem index_two_of_binary_elementary_supplement {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤)
    (hexp : ∀ e : E, e^2 = 1) (hproper : N ≠ ⊤) {r : ℕ}
    (hN : r ≤ normalGenerationNumber N) (hG_rank : Group.rank G ≤ r+1) : N.index = 2 := by
  obtain ⟨j,hidx⟩ := hG.index N
  obtain ⟨s,hcard,hspan⟩ := Group.rank_spec G
  have hnormal : Subgroup.normalClosure (s : Set G) = ⊤ :=
    top_unique (hspan ▸ Subgroup.closure_le_normalClosure)
  have hbudget : normalGenerationNumber (⊤ : Subgroup G) ≤ r+1 :=
    (normalGenerationNumber_le_card hnormal).trans (hcard.trans_le hG_rank)
  have hj_le : j ≤ 1 := Nat.le_of_add_le_add_left <| calc
    r+j ≤ normalGenerationNumber N+j := Nat.add_le_add_right hN j
    _ = normalGenerationNumber (⊤ : Subgroup G) :=
      normalGen_add_indexExponent_eq_top_of_binary_elementary_supplement hG E N hsup hexp hidx
    _ ≤ r+1 := hbudget
  have hj_ne : j ≠ 0 := by
    intro hj
    apply hproper
    exact Subgroup.index_eq_one.mp (by simpa only [hj,pow_zero] using hidx)
  have hj : j = 1 := le_antisymm hj_le (Nat.one_le_iff_ne_zero.mpr hj_ne)
  simpa only [hj,pow_one] using hidx

/-- A full image in the actual block action supplies the elementary kernel as
an actual supplement. -/
theorem CyclicBlockCoordinates.index_two_of_full_top_image {X I : Type} [Finite X]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) (hU : IsPGroup 2 U)
    (N : Subgroup U) [N.Normal] (himage : N.map F.blockPerm.rangeRestrict = ⊤) (hproper : N ≠ ⊤)
    {r : ℕ} (hN : r ≤ normalGenerationNumber N) (hU_rank : Group.rank U ≤ r+1) : N.index = 2 := by
  have hsup : F.blockKernel ⊔ N = ⊤ := by
    rw [CyclicBlockCoordinates.blockKernel,← MonoidHom.ker_rangeRestrict F.blockPerm,sup_comm,← Subgroup.comap_map_eq,himage,Subgroup.comap_top]
  have hexp (e : F.blockKernel) : e^2 = 1 := by
    apply F.displacementVector_injective
    rw [map_pow,map_one]
    change (2 : ℕ) • (F.displacementVector e).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
  exact index_two_of_binary_elementary_supplement hU F.blockKernel N hsup hexp hproper hN hU_rank

/-- info: 'Erdos1162.relativeBurnsideDenominator_top_eq_of_binary_elementary_supplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relativeBurnsideDenominator_top_eq_of_binary_elementary_supplement

/-- info: 'Erdos1162.CyclicBlockCoordinates.index_two_of_full_top_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CyclicBlockCoordinates.index_two_of_full_top_image

end Erdos1162
