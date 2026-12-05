module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Normalizer membership via conjugation

`mem_normalizer_iff_map_conj` shows that `g` lies in the normalizer of a subgroup `H` exactly when
the image of `H` under conjugation by `g` is `H`.
-/

public section

namespace Erdos1162

/-- A group element normalizes a subgroup exactly when conjugation maps the subgroup to itself. -/
theorem mem_normalizer_iff_map_conj {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g).toMonoidHom = H :=
  Subgroup.mem_normalizer_iff_conj_image_eq.trans
    (SetLike.ext'_iff (p := H.map (MulAut.conj g).toMonoidHom) (q := H)).symm

end Erdos1162
