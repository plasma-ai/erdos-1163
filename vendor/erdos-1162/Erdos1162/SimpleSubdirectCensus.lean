module

public import Erdos1162.CenterlessSimpleProduct
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Full subdirect subgroups of a power of a simple group

A subgroup of `S^I` is full subdirect when every coordinate map onto `S` is surjective. For a
centerless simple group `S`, every full subdirect subgroup is self-normalizing in `S^I`
(`full_subdirect_self_normalizing`), and there are at most `(|I| |Aut(S)|)^|I|` of them
(`card_full_subdirect_le`), since each is described by its classes of coordinates with equal kernels
and one automorphism of `S` per coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162


local instance normalOfLabel {G : Type*} [Group G]
    (N : {N : Subgroup G // N.Normal}) : N.val.Normal := N.property

section Subdirect

variable {I S : Type} [Finite I] [Group S]

/-- All coordinate maps of the subgroup onto the simple factor are surjective. -/
def IsFullSubdirect (K : Subgroup (I → S)) : Prop :=
  ∀ i : I, Function.Surjective ((Pi.evalMonoidHom (fun _ : I => S) i).comp K.subtype)

private theorem subdirect_diagonal_description [IsSimpleGroup S] (hZ : IsCenterless S)
    (K : Subgroup (I → S)) (hK : IsFullSubdirect K) :
    ∃ (r : I → I) (a : I → MulAut S),
      (∀ z : I → S, z ∈ K ↔ ∀ i, z i = a i (z (r i))) ∧
        (∀ z : I → S, ∃ k ∈ K, ∀ i, k (r i) = z (r i)) := by
  classical
  let : Fintype I := Fintype.ofFinite _
  let p (i : I) := (Pi.evalMonoidHom (fun _ : I => S) i).comp K.subtype
  let label (i : I) : {N : Subgroup K // N.Normal} := ⟨(p i).ker,inferInstance⟩
  let labels := Finset.univ.image label
  have hrep (L : {N : Subgroup K // N.Normal}) (hL : L ∈ labels) :
      ∃ i, label i = L := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hL
    exact ⟨i,hi⟩
  let rep (L : labels) := (hrep L.val L.property).choose
  have hrep_eq (L : labels) : label (rep L) = L.val := (hrep L.val L.property).choose_spec
  let mk (i : I) : labels := ⟨label i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let r (i : I) := rep (mk i)
  have hr (i : I) : label (r i) = label i := hrep_eq (mk i)
  have hker (i : I) : (p (r i)).ker = (p i).ker := congrArg Subtype.val (hr i)
  let a (i : I) := (QuotientGroup.liftEquiv (p (r i)).ker (hK (r i)) rfl).symm.trans
    (QuotientGroup.liftEquiv (p (r i)).ker (hK i) (hker i))
  have hdiag (g : K) (i : I) : g.val i = a i (g.val (r i)) := by
    let e₁ := QuotientGroup.liftEquiv (p (r i)).ker (hK (r i)) rfl
    let e₂ := QuotientGroup.liftEquiv (p (r i)).ker (hK i) (hker i)
    have hr' : e₁ (g : K ⧸ (p (r i)).ker) = g.val (r i) := rfl
    change g.val i = e₂ (e₁.symm (g.val (r i)))
    rw [← hr',MulEquiv.symm_apply_apply]
    rfl
  let q (L : labels) : (K ⧸ L.val.val) ≃* S :=
    QuotientGroup.liftEquiv L.val.val (hK (rep L)) (congrArg Subtype.val (hrep_eq L)).symm
  have hind (z : I → S) : ∃ g : K, ∀ i, g.val (r i) = z (r i) := by
    let v (L : {N : Subgroup K // N.Normal}) : K ⧸ L.val :=
      if h : L ∈ labels then (q ⟨L,h⟩).symm (z (rep ⟨L,h⟩)) else 1
    have hs (L : {N : Subgroup K // N.Normal}) (hL : L ∈ labels) :
        IsSimpleGroup (K ⧸ L.val) := (q ⟨L,hL⟩).isSimpleGroup
    have hz (L : {N : Subgroup K // N.Normal}) (hL : L ∈ labels) :
        IsCenterless (K ⧸ L.val) := by
      let Q := q ⟨L,hL⟩
      refine isCenterless_iff.mpr fun x hx => ?_
      apply Q.injective
      rw [map_one]
      apply isCenterless_iff.mp hZ
      intro y
      obtain ⟨t,rfl⟩ := Q.surjective y
      show Q x * Q t = Q t * Q x
      rw [← map_mul,← map_mul,hx t]
    have : ∀ L : labels, IsSimpleGroup (K ⧸ L.1.1) := fun L => hs L.1 L.2
    have : ∀ L : labels, IsCenterless (K ⧸ L.1.1) := fun L => hz L.1 L.2
    obtain ⟨g,hg⟩ := pi_mk'_surjective (ι := labels) (K := fun L => L.1.1)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun L => v L.1)
    refine ⟨g,fun i => ?_⟩
    let L := mk i
    have he := congrArg (q L) (congrFun hg L)
    change g.val (r i) = q L (v L.val) at he
    simpa only [v,dite_eq_left L.property,MulEquiv.apply_symm_apply,L,r] using he
  refine ⟨r,a,fun z => ?_,fun z => ?_⟩
  · refine ⟨fun hz => hdiag ⟨z,hz⟩,?_⟩
    intro hz
    obtain ⟨g,hg⟩ := hind z
    have he : g.val = z := funext fun i => by rw [hdiag g i,hg i,← hz i]
    exact he ▸ g.property
  · obtain ⟨g,hg⟩ := hind z
    exact ⟨g.val,g.property,hg⟩

/-- A full subdirect subgroup of a power of a centerless simple group is
self-normalizing inside the direct power. -/
theorem full_subdirect_self_normalizing [IsSimpleGroup S] (hZ : IsCenterless S)
    (K : Subgroup (I → S)) (hK : IsFullSubdirect K) : Subgroup.normalizer K = K := by
  classical
  obtain ⟨r,a,hdiag,hind⟩ := subdirect_diagonal_description hZ K hK
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  obtain ⟨k,hk,he⟩ := hind g
  let d := g*k⁻¹
  have hd : d ∈ Subgroup.normalizer K := by
    change g*k⁻¹ ∈ Subgroup.normalizer (K : Set (I → S))
    exact (Subgroup.normalizer (K : Set (I → S))).mul_mem hg
      ((Subgroup.normalizer (K : Set (I → S))).inv_mem (Subgroup.le_normalizer hk))
  have hrep (i : I) : d (r i) = 1 := by
    change g (r i) * (k (r i))⁻¹ = 1
    rw [he i,mul_inv_cancel]
  have hcentral (i : I) (y : S) : d i*y = y*d i := by
    obtain ⟨t,ht⟩ := hK i y
    change t.val i = y at ht
    have hc : d*t.val*d⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hd) _ |>.mp t.property
    have he' := (hdiag _).mp hc i
    change d i*t.val i*(d i)⁻¹ = a i (d (r i)*t.val (r i)*(d (r i))⁻¹) at he'
    rw [hrep,inv_one,one_mul,mul_one,← (hdiag _).mp t.property i,ht] at he'
    exact (mul_inv_eq_iff_eq_mul.mp he')
  have hone : d = 1 := funext fun i => isCenterless_iff.mp hZ _ (hcentral i)
  have hgk : g = k := mul_inv_eq_one.mp hone
  exact hgk ▸ hk

/-- Partitions into equal-kernel classes and one factor automorphism per
coordinate encode all full subdirect subgroups. -/
theorem card_full_subdirect_le [Finite S] [IsSimpleGroup S] (hZ : IsCenterless S) :
    Nat.card {K : Subgroup (I → S) // IsFullSubdirect K} ≤
      (Nat.card I * Nat.card (MulAut S))^Nat.card I := by
  classical
  let X := {K : Subgroup (I → S) // IsFullSubdirect K}
  let choice (K : X) := subdirect_diagonal_description hZ K.val K.property
  let c (K : X) (i : I) := ((choice K).choose i,(choice K).choose_spec.choose i)
  have hi : Function.Injective c := by
    intro K L he
    apply Subtype.ext
    ext x
    have hm (N : X) : x ∈ N.val ↔ ∀ i, x i = (c N i).2 (x (c N i).1) :=
      (choice N).choose_spec.choose_spec.1 x
    rw [hm K,hm L,he]
  simpa only [Nat.card_fun,Nat.card_prod] using Nat.card_le_card_of_injective c hi

end Subdirect

end Erdos1162

/-- info: 'Erdos1162.full_subdirect_self_normalizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.full_subdirect_self_normalizing

/-- info: 'Erdos1162.card_full_subdirect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_full_subdirect_le
