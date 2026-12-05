module

public import Erdos1162.OddKernelFixedImage
import all Erdos1162.OddKernelFixedImage
import Mathlib.Data.SetLike.Fintype

/-!
# Restricted lifts through odd-kernel extensions

For a surjection `f : G → Q` from a finite group `G` with odd-order kernel, fix a 2-subgroup `T ≤ Q`
and a predicate `P` on subgroups of `ker f`. `card_fixed_image_subgroups_with_kernel_le_of_odd_ker`
bounds the number of subgroups `H ≤ G` with image `T` and `P (H ∩ ker f)` by `|ker f|` times the
number of subgroups of `ker f` satisfying `P`. `card_full_image_subgroups_with_kernel_le_of_odd_ker`
gives the full-image bound when `Q` is a 2-group.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {G Q : Type*} [Group G] [Group Q] [Finite G]

/-- Count only full-image lifts whose kernel subgroups have a prescribed property. -/
theorem card_full_image_subgroups_with_kernel_le_of_odd_ker (f : G →* Q) (hf : Function.Surjective f)
    (hQ : IsPGroup 2 Q) (hodd : Odd (Nat.card f.ker)) (P : Subgroup f.ker → Prop) :
    Nat.card {H : Subgroup G // H.map f = ⊤ ∧ P (H.subgroupOf f.ker)} ≤
      Nat.card {K // P K} * Nat.card f.ker := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd' : ¬ 2 ∣ Nat.card f.ker :=
    fun he => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr he)
  let F := {H : Subgroup G // H.map f = ⊤ ∧ P (H.subgroupOf f.ker)}
  have hchoose (H : {H : Subgroup G // H.map f = ⊤}) :
      ∃ S : Sylow 2 G, S.toSubgroup ≤ H.val ∧ S.toSubgroup.map f = ⊤ := by
    let P : Sylow 2 H.val := Classical.choice inferInstance
    let fH := f.domRestrict H.val
    have hfH : Function.Surjective fH := by
      apply MonoidHom.range_eq_top.mp
      change (f.domRestrict H.val).range = ⊤
      rw [MonoidHom.domRestrict_range]
      exact H.property
    let U := P.mapSurjective hfH
    have hP : P.toSubgroup.map fH = ⊤ := by
      change U.toSubgroup = ⊤
      exact (U.is_maximal' (hQ.to_subgroup (⊤ : Subgroup Q)) le_top).symm
    let T := P.toSubgroup.map H.val.subtype
    have hTmap : T.map f = ⊤ := by
      change (P.toSubgroup.map H.val.subtype).map f = ⊤
      rw [Subgroup.map_map]
      exact hP
    have hT : IsPGroup 2 T := P.isPGroup'.map H.val.subtype
    have hi : ¬ 2 ∣ T.index := by
      rw [index_eq_card_ker_of_binary_full_image f hf hodd' hT hTmap]
      exact hodd'
    exact ⟨hT.toSylow hi, Subgroup.map_subtype_le _, hTmap⟩
  let S (H : F) := (hchoose ⟨H.val, H.property.1⟩).choose
  let encode (H : F) : {K // P K} × Sylow 2 G := (⟨H.val.subgroupOf f.ker, H.property.2⟩, S H)
  let recover (x : {K // P K} × Sylow 2 G) := x.2.toSubgroup ⊔ x.1.val.map f.ker.subtype
  have hrecover (H : F) : recover (encode H) = H.val := by
    obtain ⟨hS, hmap⟩ := (hchoose ⟨H.val, H.property.1⟩).choose_spec
    change (S H).toSubgroup ⊔ (H.val.subgroupOf f.ker).map f.ker.subtype = H.val
    rw [Subgroup.subgroupOf_map_subtype]
    apply le_antisymm (sup_le hS inf_le_left)
    intro x hx
    have hm : f x ∈ (S H).toSubgroup.map f := by rw [hmap]; trivial
    obtain ⟨s, hs, he⟩ := hm
    have hdiff : s⁻¹ * x ∈ H.val ⊓ f.ker := by
      refine ⟨H.val.mul_mem (H.val.inv_mem (hS hs)) hx, ?_⟩
      change f (s⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    rw [← mul_inv_cancel_left s x]
    exact Subgroup.mul_mem_sup hs hdiff
  have hinj : Function.Injective encode := fun H K he =>
    Subtype.ext ((hrecover H).symm.trans ((congrArg recover he).trans (hrecover K)))
  let H₀ : {H : Subgroup G // H.map f = ⊤} := ⟨⊤, Subgroup.map_top_of_surjective _ hf⟩
  let S₀ := (hchoose H₀).choose
  let : Finite (Sylow 2 G) := S₀.finite_of_finiteIndex
  let : Finite (Subgroup f.ker) :=
    Finite.of_injective (fun K : Subgroup f.ker => (K : Set f.ker)) SetLike.coe_injective
  have hindex : S₀.toSubgroup.index = Nat.card f.ker :=
    index_eq_card_ker_of_binary_full_image f hf hodd' S₀.isPGroup' (hchoose H₀).choose_spec.2
  have hS : Nat.card (Sylow 2 G) ≤ Nat.card f.ker := by
    apply Nat.le_of_dvd Nat.card_pos
    exact hindex ▸ S₀.card_dvd_index
  calc
    Nat.card F ≤ Nat.card ({K // P K} × Sylow 2 G) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {K // P K} * Nat.card (Sylow 2 G) := Nat.card_prod _ _
    _ ≤ Nat.card {K // P K} * Nat.card f.ker := Nat.mul_le_mul_left _ hS

/-- For a fixed binary image, a lift is determined by its permitted subgroup
of the original kernel and a Sylow two-subgroup of the image preimage. -/
theorem card_fixed_image_subgroups_with_kernel_le_of_odd_ker (f : G →* Q)
    (hf : Function.Surjective f) (hodd : Odd (Nat.card f.ker))
    (T : Subgroup Q) (hT : IsPGroup 2 T) (P : Subgroup f.ker → Prop) :
    Nat.card {H : Subgroup G // H.map f = T ∧ P (H.subgroupOf f.ker)} ≤
      Nat.card {K // P K} * Nat.card f.ker := by
  classical
  let C := T.comap f
  let g : C →* T := (f.domRestrict C).codRestrict T (fun x => x.property)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    have hxC : x ∈ C := by
      change f x ∈ T
      rw [hx]
      exact y.property
    exact ⟨⟨x, hxC⟩, Subtype.ext hx⟩
  have hkernel : g.ker.map C.subtype = f.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
    · intro hx
      refine ⟨⟨x,f.ker_le_comap T hx⟩, ?_,rfl⟩
      exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx))
  let e : g.ker ≃* f.ker :=
    (g.ker.equivMapOfInjective C.subtype C.subtype_injective).trans
      (MulEquiv.subgroupCongr hkernel)
  have hker : Nat.card g.ker = Nat.card f.ker := Nat.card_congr e.toEquiv
  let F := {H : Subgroup G // H.map f = T ∧ P (H.subgroupOf f.ker)}
  let P' (K : Subgroup g.ker) := P (K.map e.toMonoidHom)
  have hle (H : F) : H.val ≤ C :=
    Subgroup.map_le_iff_le_comap.mp H.property.1.le
  have hrestricted (H : F) :
      ((H.val.subgroupOf C).subgroupOf g.ker).map e.toMonoidHom = H.val.subgroupOf f.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have he : (((e.symm x).val : C) : G) = (x : G) :=
        congrArg Subtype.val (e.apply_symm_apply x)
      change (((e.symm x).val : C) : G) ∈ H.val
      rw [he]
      exact hx
  let encode (H : F) : {L : Subgroup C // L.map g = ⊤ ∧ P' (L.subgroupOf g.ker)} := by
    refine ⟨H.val.subgroupOf C, top_unique ?_, ?_⟩
    · intro y _
      have hy : y.val ∈ H.val.map f := H.property.1.symm ▸ y.property
      obtain ⟨x, hx, hfx⟩ := hy
      exact ⟨⟨x, hle H hx⟩, hx, Subtype.ext hfx⟩
    · change P (((H.val.subgroupOf C).subgroupOf g.ker).map e.toMonoidHom)
      rw [hrestricted]
      exact H.property.2
  have hinj : Function.Injective encode := by
    intro H K hHK
    apply Subtype.ext
    have he := congrArg (fun L : {L : Subgroup C // L.map g = ⊤ ∧
      P' (L.subgroupOf g.ker)} => L.val.map C.subtype) hHK
    change (H.val.subgroupOf C).map C.subtype = (K.val.subgroupOf C).map C.subtype at he
    simpa only [Subgroup.map_subgroupOf_eq_of_le (hle H),
      Subgroup.map_subgroupOf_eq_of_le (hle K)] using he
  have hsubgroups : Nat.card {K // P' K} ≤ Nat.card {K // P K} := by
    let p (K : {K // P' K}) : {K // P K} := ⟨K.val.map e.toMonoidHom, K.property⟩
    refine Nat.card_le_card_of_injective p ?_
    intro K L hKL
    apply Subtype.ext
    exact Subgroup.map_injective (f := e.toMonoidHom) e.injective (congrArg Subtype.val hKL)
  have hcount := card_full_image_subgroups_with_kernel_le_of_odd_ker g hg hT
    (hker.symm ▸ hodd) P'
  rw [hker] at hcount
  exact (Nat.card_le_card_of_injective encode hinj).trans
    (hcount.trans (Nat.mul_le_mul_right _ hsubgroups))

end Erdos1162
