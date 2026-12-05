module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Wreath products

The wreath product `W(B, Q, I)` of a group `B` by a group `Q` acting on a set `I` is the
semidirect product of the full direct power `I → B` by `Q`, where `Q` permutes the coordinates by
`(q • b) j = b (q⁻¹ • j)`. An element `w` is a pair with base coordinates `w.left j` and block
projection `w.right`.
-/

@[expose] public section

namespace Erdos1162

/-- The wreath product of `B` by `Q` over an action of `Q` on `I`: the semidirect product
`(I → B) ⋊ Q`, where `Q` permutes the coordinates by `(q • b) j = b (q⁻¹ • j)`. -/
abbrev WreathProduct (B Q I : Type*) [Group B] [Group Q] [MulAction Q I] :=
  (I → B) ⋊[mulAutArrow] Q

namespace WreathProduct

variable {B Q I : Type*} [Group B] [Group Q] [MulAction Q I]

/-- Two elements are equal when their base coordinates and block projections agree. -/
theorem ext {w v : WreathProduct B Q I} (hleft : ∀ j, w.left j = v.left j)
    (hright : w.right = v.right) : w = v :=
  SemidirectProduct.ext (funext hleft) hright

/-- The base coordinates of the identity are the identity. -/
@[simp]
theorem one_left_apply (j : I) : (1 : WreathProduct B Q I).left j = 1 :=
  rfl

/-- The base coordinate of `(b, q) * (d, r)` at `j` is `b j * d (q⁻¹ • j)`. -/
@[simp]
theorem mul_left_apply (w v : WreathProduct B Q I) (j : I) :
    (w * v).left j = w.left j * v.left (w.right⁻¹ • j) :=
  rfl

/-- The base coordinate of `(b, q)⁻¹` at `j` is `(b (q • j))⁻¹`. -/
@[simp]
theorem inv_left_apply (w : WreathProduct B Q I) (j : I) :
    w⁻¹.left j = (w.left (w.right • j))⁻¹ := by
  show (w.left (w.right⁻¹⁻¹ • j))⁻¹ = _
  rw [inv_inv]

/-- The block projection `(b, q) ↦ q`. -/
def blockProjection : WreathProduct B Q I →* Q :=
  SemidirectProduct.rightHom

/-- The block projection of `(b, q)` is `q`. -/
@[simp]
theorem blockProjection_apply (w : WreathProduct B Q I) : blockProjection w = w.right :=
  rfl

/-- The block projection is split by `q ↦ (1, q)`. -/
theorem blockProjection_comp_inr :
    (blockProjection : WreathProduct B Q I →* Q).comp SemidirectProduct.inr = MonoidHom.id Q :=
  SemidirectProduct.rightHom_comp_inr

variable (B Q I) in
/-- The base group: the elements `(b, 1)`, the image of `I → B` under `inl`. -/
def baseGroup : Subgroup (WreathProduct B Q I) :=
  MonoidHom.range (SemidirectProduct.inl : (I → B) →* WreathProduct B Q I)

/-- The base group is the kernel of the block projection. -/
theorem ker_blockProjection :
    (blockProjection : WreathProduct B Q I →* Q).ker = baseGroup B Q I :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

/-- An element lies in the base group exactly when its block projection is trivial. -/
theorem mem_baseGroup {w : WreathProduct B Q I} : w ∈ baseGroup B Q I ↔ w.right = 1 := by
  rw [← ker_blockProjection]
  exact MonoidHom.mem_ker

/-- A wreath product of finite groups over a finite set is finite. -/
instance finite [Finite B] [Finite Q] [Finite I] : Finite (WreathProduct B Q I) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- The order of a wreath product over a finite set is `|B| ^ |I| * |Q|`. -/
theorem card [Finite I] :
    Nat.card (WreathProduct B Q I) = Nat.card B ^ Nat.card I * Nat.card Q := by
  rw [SemidirectProduct.card, Nat.card_fun]

/-- Conjugating an element `x = (d, 1)` of the base group by `w = (b, q)` gives the element of the
base group with coordinate `b j * d (q⁻¹ • j) * (b j)⁻¹` at `j`. -/
theorem conj_eq_inl (w : WreathProduct B Q I) {x : WreathProduct B Q I} (hx : x.right = 1) :
    w * x * w⁻¹ =
      SemidirectProduct.inl fun j => w.left j * x.left (w.right⁻¹ • j) * (w.left j)⁻¹ := by
  refine ext (fun j => ?_) ?_
  · simp only [mul_left_apply, inv_left_apply, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, hx, mul_one, smul_inv_smul]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl, hx, mul_one, mul_inv_cancel]

/-- Conjugation by `(b, q)` moves the coordinate of a base group element at `i` to `q • i`, where
it is conjugated by `b (q • i)`. -/
theorem conj_left_smul (w : WreathProduct B Q I) {x : WreathProduct B Q I} (hx : x.right = 1)
    (i : I) :
    (w * x * w⁻¹).left (w.right • i) =
      w.left (w.right • i) * x.left i * (w.left (w.right • i))⁻¹ := by
  simp only [conj_eq_inl w hx, SemidirectProduct.left_inl, inv_smul_smul]

/-- If `q` fixes `i`, conjugation by `(b, q)` conjugates the coordinate of a base group element at
`i` by `b i`. -/
theorem conj_left_of_smul_eq (w : WreathProduct B Q I) {x : WreathProduct B Q I}
    (hx : x.right = 1) {i : I} (hi : w.right • i = i) :
    (w * x * w⁻¹).left i = w.left i * x.left i * (w.left i)⁻¹ := by
  simpa only [hi] using conj_left_smul w hx i

end WreathProduct

end Erdos1162
