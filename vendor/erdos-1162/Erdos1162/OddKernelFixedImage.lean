module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.SetLike.Fintype

/-!
# Full-image subgroups of odd-kernel extensions of 2-groups

For a surjection `f : G → Q` of finite groups with odd-order kernel,
`card_full_image_subgroups_le_of_odd_ker` bounds the number of subgroups mapping onto a 2-group `Q`
by `|ker f|` times the number of subgroups of `ker f`. Each full-image subgroup `H` is determined by
a Sylow 2-subgroup of `H` together with `H ∩ ker f`. For arbitrary `Q`,
`card_binary_image_subgroups_le_of_odd_ker` bounds the number with 2-group image by the same product
times the number of subgroups of `Q`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1162

variable {G Q : Type*} [Group G] [Group Q] [Finite G]

private theorem index_eq_card_ker_of_binary_full_image (f : G →* Q)
    (hf : Function.Surjective f) (hodd : ¬ 2 ∣ Nat.card f.ker)
    {P : Subgroup G} (hP : IsPGroup 2 P) (hmap : P.map f = ⊤) :
    P.index = Nat.card f.ker := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hintersection : P ⊓ f.ker = ⊥ := by
    apply Subgroup.card_eq_one.mp
    have hp : IsPGroup 2 (P ⊓ f.ker : Subgroup G) := hP.to_le inf_le_left
    obtain ⟨k, hk⟩ := hp.exists_card_eq
    cases k with
    | zero => simpa using hk
    | succ k =>
      have hd : 2 ∣ Nat.card (P ⊓ f.ker : Subgroup G) := by
        rw [hk, pow_succ]
        exact dvd_mul_left 2 (2 ^ k)
      exact (hodd (hd.trans (Subgroup.card_dvd_of_le inf_le_right))).elim
  have hinj : Function.Injective (f.domRestrict P) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : x.val ∈ P ⊓ f.ker := ⟨x.property, hx⟩
    rw [hintersection, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx')
  have hsurj : Function.Surjective (f.domRestrict P) := by
    apply MonoidHom.range_eq_top.mp
    rwa [MonoidHom.domRestrict_range]
  have hcard : Nat.card P = Nat.card Q :=
    Nat.card_eq_of_bijective (f.domRestrict P) ⟨hinj, hsurj⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
  calc
    Nat.card P * P.index = Nat.card G := Subgroup.card_mul_index P
    _ = Nat.card f.ker * Nat.card Q := (Subgroup.card_ker_mul_card_of_surjective hf).symm
    _ = Nat.card P * Nat.card f.ker := by rw [hcard, mul_comm]

/-- A full-image subgroup of an odd-kernel extension of a finite two-group
is determined by a Sylow two-subgroup and its intersection with the kernel. -/
theorem card_full_image_subgroups_le_of_odd_ker (f : G →* Q) (hf : Function.Surjective f)
    (hQ : IsPGroup 2 Q) (hodd : Odd (Nat.card f.ker)) :
    Nat.card {H : Subgroup G // H.map f = ⊤} ≤
      Nat.card (Subgroup f.ker) * Nat.card f.ker := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd' : ¬ 2 ∣ Nat.card f.ker :=
    fun he => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr he)
  let F := {H : Subgroup G // H.map f = ⊤}
  have hchoose (H : F) :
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
  let S (H : F) := (hchoose H).choose
  let encode (H : F) : Subgroup f.ker × Sylow 2 G := (H.val.subgroupOf f.ker, S H)
  let recover (x : Subgroup f.ker × Sylow 2 G) := x.2.toSubgroup ⊔ x.1.map f.ker.subtype
  have hrecover (H : F) : recover (encode H) = H.val := by
    obtain ⟨hS, hmap⟩ := (hchoose H).choose_spec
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
  let H₀ : F := ⟨⊤, Subgroup.map_top_of_surjective _ hf⟩
  let S₀ := S H₀
  let : Finite (Sylow 2 G) := S₀.finite_of_finiteIndex
  let : Finite (Subgroup f.ker) :=
    Finite.of_injective (fun K : Subgroup f.ker => (K : Set f.ker)) SetLike.coe_injective
  have hindex : S₀.toSubgroup.index = Nat.card f.ker :=
    index_eq_card_ker_of_binary_full_image f hf hodd' S₀.isPGroup' (hchoose H₀).choose_spec.2
  have hS : Nat.card (Sylow 2 G) ≤ Nat.card f.ker := by
    apply Nat.le_of_dvd Nat.card_pos
    exact hindex ▸ S₀.card_dvd_index
  calc
    Nat.card F ≤ Nat.card (Subgroup f.ker × Sylow 2 G) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card (Subgroup f.ker) * Nat.card (Sylow 2 G) := Nat.card_prod _ _
    _ ≤ Nat.card (Subgroup f.ker) * Nat.card f.ker := Nat.mul_le_mul_left _ hS

/-- The same fixed-image bound applies to each binary image separately. -/
theorem card_binary_image_subgroups_le_of_odd_ker (f : G →* Q)
    (hf : Function.Surjective f) (hodd : Odd (Nat.card f.ker)) :
    Nat.card {H : Subgroup G // IsPGroup 2 (H.map f)} ≤
      Nat.card (Subgroup Q) * (Nat.card (Subgroup f.ker) * Nat.card f.ker) := by
  classical
  let : Finite Q := Finite.of_surjective f hf
  let : Fintype (Subgroup Q) := Fintype.ofFinite _
  let A := {H : Subgroup G // IsPGroup 2 (H.map f)}
  let image (H : A) := H.val.map f
  let Fibre (T : Subgroup Q) := {H : A // image H = T}
  have hbound (T : Subgroup Q) :
      Nat.card (Fibre T) ≤ Nat.card (Subgroup f.ker) * Nat.card f.ker := by
    by_cases hT : IsPGroup 2 T
    · let C := T.comap f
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
      have hsubgroups : Nat.card (Subgroup g.ker) ≤ Nat.card (Subgroup f.ker) :=
        Nat.card_le_card_of_injective _ (Subgroup.map_injective (f := e.toMonoidHom) e.injective)
      have hle (H : Fibre T) : H.val.val ≤ C :=
        Subgroup.map_le_iff_le_comap.mp H.property.le
      let encode (H : Fibre T) : {L : Subgroup C // L.map g = ⊤} := by
        refine ⟨H.val.val.subgroupOf C, top_unique ?_⟩
        intro y _
        have hHT : H.val.val.map f = T := H.property
        have hy : y.val ∈ H.val.val.map f := by
          rw [hHT]
          exact y.property
        obtain ⟨x, hx, hfx⟩ := hy
        exact ⟨⟨x, hle H hx⟩, hx, Subtype.ext hfx⟩
      have hinj : Function.Injective encode := by
        intro H K hHK
        apply Subtype.ext
        apply Subtype.ext
        have he := congrArg (fun L : {L : Subgroup C // L.map g = ⊤} => L.val.map C.subtype) hHK
        change (H.val.val.subgroupOf C).map C.subtype = (K.val.val.subgroupOf C).map C.subtype at he
        simpa only [Subgroup.map_subgroupOf_eq_of_le (hle H),
          Subgroup.map_subgroupOf_eq_of_le (hle K)] using he
      have hcount := card_full_image_subgroups_le_of_odd_ker g hg hT (hker.symm ▸ hodd)
      rw [hker] at hcount
      exact (Nat.card_le_card_of_injective encode hinj).trans
        (hcount.trans (Nat.mul_le_mul_right _ hsubgroups))
    · let : IsEmpty (Fibre T) := ⟨fun H => hT (H.property ▸ H.val.property)⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  calc
    Nat.card A = Nat.card (Σ T : Subgroup Q, Fibre T) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv image)).symm
    _ = ∑ T : Subgroup Q, Nat.card (Fibre T) := Nat.card_sigma
    _ ≤ ∑ _T : Subgroup Q, Nat.card (Subgroup f.ker) * Nat.card f.ker :=
      Finset.sum_le_sum (fun T _ => hbound T)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      Nat.card_eq_fintype_card]

end Erdos1162
