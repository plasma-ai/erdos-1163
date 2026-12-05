module

public import Erdos1162.NormalGenerationNumber
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Schreier

/-!
# Abelianization across a binary elementary kernel

For a surjection `f : G → H`, the kernel of the induced map of abelianizations is the image of
`ker f` (`ker_abelianization_map_of_surjective`). When `ker f` has exponent two,
`card_abelianization_le_of_binary_elementary_kernel` gives
`|G^ab| ≤ 2^(normalGenerationNumber (ker f)) · |H^ab|`.
-/

public section

namespace Erdos1162

private theorem card_le_pow_normalGen_of_central_binary {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hc : K ≤ Subgroup.center G) (hexp : ∀ k : K, k^2 = 1) :
    Nat.card K ≤ 2^normalGenerationNumber K := by
  classical
  obtain ⟨s,hs,hgen,hcard⟩ := exists_finset_card_eq_normalGenerationNumber K
  let t : Finset K := s.attach.image (fun x => ⟨x.val,hs x.property⟩)
  have htcard : t.card ≤ s.card := Finset.card_image_le.trans_eq Finset.card_attach
  have himage : K.subtype '' (t : Set K) = (s : Set G) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hy
      change y.val ∈ s
      exact (congrArg Subtype.val hz) ▸ z.property
    · intro hx
      refine ⟨⟨x,hs hx⟩,?_,rfl⟩
      exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩
  have hcl : Subgroup.closure (s : Set G) = K := by
    let : (Subgroup.closure (s : Set G)).Normal :=
      Subgroup.normal_of_le_center ((Subgroup.closure_le _).mpr (hs.trans hc))
    calc
      _ = Subgroup.normalClosure (Subgroup.closure (s : Set G) : Set G) :=
        (Subgroup.normalClosure_eq_self _).symm
      _ = _ := Subgroup.normalClosure_closure_eq_normalClosure.trans hgen
  have ht : Subgroup.closure (t : Set K) = ⊤ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [MonoidHom.map_closure,himage,hcl,← MonoidHom.range_eq_map,K.range_subtype]
  let gK : Group K := inferInstance
  let : CommGroup K :=
    { gK with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x.val) }
  have hr : Group.rank K ≤ normalGenerationNumber K := (Group.rank_le ht).trans (htcard.trans_eq hcard)
  exact (Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' K hexp)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr)

/-- For an onto map, the abelianization map has kernel equal to the image of the original kernel. -/
theorem ker_abelianization_map_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    (Abelianization.map f).ker = f.ker.map (Abelianization.of : G →* Abelianization G) := by
  let qG : G →* Abelianization G := Abelianization.of
  let qH : H →* Abelianization H := Abelianization.of
  have hqG : Function.Surjective qG := QuotientGroup.mk'_surjective (commutator G)
  apply le_antisymm
  · intro x hx
    obtain ⟨a,rfl⟩ := hqG x
    have ha := MonoidHom.mem_ker.mp hx
    change qH (f a) = 1 at ha
    have ha' : f a ∈ commutator H := by
      rw [← Abelianization.ker_of H]
      exact MonoidHom.mem_ker.mpr ha
    rw [← map_commutator_of_surjective hf] at ha'
    obtain ⟨b,hb,he⟩ := ha'
    have hker : a / b ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_div,he,div_self']
    have hb' : qG b = 1 := MonoidHom.mem_ker.mp ((Abelianization.ker_of G).symm ▸ hb)
    refine ⟨a / b,hker,?_⟩
    change qG (a / b) = qG a
    rw [map_div,hb',div_one]
  · rintro _ ⟨a,ha,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change qH (f a) = 1
    rw [MonoidHom.mem_ker.mp ha,map_one]

/-- A binary elementary abelian kernel contributes at most one binary digit
per ambient normal generator to the cardinality of the abelianization. -/
theorem card_abelianization_le_of_binary_elementary_kernel {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f)
    (hexp : ∀ k : f.ker, k^2 = 1) :
    Nat.card (Abelianization G) ≤ 2^normalGenerationNumber f.ker * Nat.card (Abelianization H) := by
  let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  let : Finite (Abelianization H) := inferInstanceAs (Finite (H ⧸ commutator H))
  let q : G →* Abelianization G := Abelianization.of
  let L := f.ker.map q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective (commutator G)
  have hLcentral : L ≤ Subgroup.center (Abelianization G) := by
    rw [Subgroup.center_eq_top]
    exact le_top
  let : L.Normal := Subgroup.normal_of_le_center hLcentral
  have hLsq : ∀ x : L, x^2 = 1 := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,rfl⟩ := hx
    have h := congrArg Subtype.val (hexp ⟨y,hy⟩)
    change y^2 = 1 at h
    apply Subtype.ext
    change (q y)^2 = 1
    rw [← map_pow,h,map_one]
  have hLcard : Nat.card L ≤ 2^normalGenerationNumber f.ker :=
    (card_le_pow_normalGen_of_central_binary L hLcentral hLsq).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (normalGenerationNumber_map_le q hq f.ker))
  have hfs : Function.Surjective (Abelianization.map f) := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
    obtain ⟨z,rfl⟩ := hf y
    exact ⟨q z,rfl⟩
  have htotal := Subgroup.card_ker_mul_card_of_surjective hfs
  rw [ker_abelianization_map_of_surjective f hf] at htotal
  rw [← htotal]
  exact Nat.mul_le_mul_right _ hLcard

/-- info: 'Erdos1162.card_abelianization_le_of_binary_elementary_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_abelianization_le_of_binary_elementary_kernel

end Erdos1162
