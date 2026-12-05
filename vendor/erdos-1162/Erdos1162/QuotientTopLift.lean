module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Top maps of quotient groups

For a surjection `top : G → T` and a normal subgroup `N ⊴ G`, `quotientImageTop` is the induced
surjection `G ⧸ N → T ⧸ top(N)`. Every element of `G ⧸ N` has a representative with any prescribed
lift of its projected top (`exists_representative_with_top`), and the kernel of `quotientImageTop`
is the image of the kernel of `top` (`quotientImageTop_ker`).
-/

public section

set_option autoImplicit false

namespace Erdos1162

section QuotientTop

variable {G T : Type*} [Group G] [Group T]
  (top : G →* T) (hsurj : Function.Surjective top) (N : Subgroup G) [N.Normal]

/-- The literal top of a quotient is the original top modulo the image of
the denominator. -/
noncomputable abbrev quotientImageTop :=
  letI : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  QuotientGroup.map N (N.map top) top (Subgroup.le_comap_map top N)

/-- The quotient projection on the original top. -/
noncomputable abbrev imageTopProjection :=
  letI : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  QuotientGroup.mk' (N.map top)

theorem quotientImageTop_surjective : Function.Surjective (quotientImageTop top hsurj N) := by
  let : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  exact QuotientGroup.map_surjective_of_surjective N (N.map top) top
    ((QuotientGroup.mk'_surjective (N.map top)).comp hsurj) (Subgroup.le_comap_map top N)

/-- A literal quotient element has a representative with any specified lift
of its projected top. -/
theorem exists_representative_with_top (z : G ⧸ N)
    (t : T) (h : quotientImageTop top hsurj N z = imageTopProjection top hsurj N t) :
    ∃ u : G, QuotientGroup.mk' N u = z ∧ top u = t := by
  let : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  let q := QuotientGroup.mk' N
  let p := QuotientGroup.mk' (N.map top)
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N z
  have h' : p (top v) = p t := h
  have hm : (top v)⁻¹*t ∈ N.map top := by
    apply (QuotientGroup.eq_one_iff (N := N.map top) _).mp
    change p ((top v)⁻¹*t) = 1
    rw [map_mul,map_inv,h',inv_mul_cancel]
  obtain ⟨n,hn,hnt⟩ := hm
  have hq : q n = 1 := (QuotientGroup.eq_one_iff (N := N) n).mpr hn
  refine ⟨v*n,?_,?_⟩
  · change q (v*n) = q v
    rw [map_mul,hq,mul_one]
  · rw [map_mul,hnt,mul_inv_cancel_left]

/-- The top kernel of the quotient is the actual image of the original top
kernel. -/
theorem quotientImageTop_ker :
    letI : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
    (quotientImageTop top hsurj N).ker = top.ker.map (QuotientGroup.mk' N) := by
  let : (N.map top).Normal := (inferInstance : N.Normal).map top hsurj
  let p := QuotientGroup.mk' (N.map top)
  ext z
  constructor
  · intro hz
    have he : quotientImageTop top hsurj N z = p 1 :=
      (MonoidHom.mem_ker.mp hz).trans (map_one p).symm
    obtain ⟨u,hu,hut⟩ := exists_representative_with_top top hsurj N z 1 he
    exact ⟨u,MonoidHom.mem_ker.mpr hut,hu⟩
  · rintro ⟨u,hu,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change p (top u) = 1
    rw [MonoidHom.mem_ker.mp hu,map_one]

end QuotientTop

/-- info: 'Erdos1162.quotientImageTop_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotientImageTop_ker

end Erdos1162
