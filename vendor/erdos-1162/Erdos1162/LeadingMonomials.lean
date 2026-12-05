module

public import Erdos1162.AlgebraicNormalForm
public import Erdos1162.LeadingPositionCriteria

/-! Leading monomials of coefficient vectors on `𝔽₂⁴`.

The leading position of a coefficient vector in `Fin 16 → ZMod 2` is its leading
monomial. A derivative `∂_i` deletes the variable `i` from a leading monomial
containing it, multiplication by a monomial disjoint from the leading monomial
adds its variables, and the product of two vectors with disjoint leading
monomials has their union as leading monomial. On two stacked layers, with every
upper monomial above every lower one, the operators `(z, s) ↦ (∂_i z + A s, ∂_i s)`
lower a leading monomial within its layer, and `(z, s) ↦ (μ_b s, 0)` moves an
upper leading monomial down to the lower layer, raised by `b`. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

section OneLayer

/-- A derivative lowers the leading monomial: if `v` has leading position `a` and `i ∈ S(a)`,
then `∂_i v` has leading position `a \ i`. -/
theorem isLeadingPosition_derivative {v : Fin 16 → ZMod 2} {a : Fin 16} {i : Fin 4}
    (hv : IsLeadingPosition v a) (hi : i ∈ digitSet a) :
    IsLeadingPosition (derivative i v) (digitErase a i) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [derivative_apply_digitErase hi]
    exact hv.apply_ne_zero
  · rw [derivative_apply]
    split_ifs with hic
    · rfl
    · exact hv.apply_eq_zero_of_lt (lt_translate_of_digitErase_lt hi hic hc)

/-- Multiplication by a disjoint monomial: if `v` has leading position `a` and
`S(b) ∩ S(a) = ∅`, then `μ_b(v)` has leading position `a ∪ b`. -/
theorem isLeadingPosition_monomialMul {v : Fin 16 → ZMod 2} {a b : Fin 16}
    (hv : IsLeadingPosition v a) (hab : Disjoint (digitSet b) (digitSet a)) :
    IsLeadingPosition (monomialMul b v) (digitUnion a b) := by
  have hval : (digitUnion a b).val = a.val + b.val := val_digitUnion_of_disjoint hab.symm
  refine hv.map_of_column ?_ (fun j hj => ?_) (fun j hj c hc => ?_)
  · rw [monomialMul_single, Pi.single_eq_same]
    exact one_ne_zero
  · rw [monomialMul_single, Pi.single_apply]
    refine ite_eq_right fun h => ?_
    have h₁ := val_digitUnion_le j b
    have h₂ := congrArg Fin.val h
    rw [Fin.lt_def] at hj
    omega
  · rw [monomialMul_single, Pi.single_apply]
    refine ite_eq_right fun h => ?_
    subst h
    have h₁ := val_digitUnion_le j b
    rw [Fin.le_def] at hj
    rw [Fin.lt_def] at hc
    omega

/-- The leading monomial of a product: if `u` has leading position `b`, `v` has leading
position `a` and `S(b) ∩ S(a) = ∅`, then `u ⋆ v` has leading position `a ∪ b`. -/
theorem isLeadingPosition_coeffMul {u v : Fin 16 → ZMod 2} {a b : Fin 16}
    (hu : IsLeadingPosition u b) (hv : IsLeadingPosition v a)
    (hab : Disjoint (digitSet b) (digitSet a)) :
    IsLeadingPosition (coeffMul u v) (digitUnion a b) := by
  have hval : (digitUnion a b).val = a.val + b.val := val_digitUnion_of_disjoint hab.symm
  -- A term `u_i v_j` at a position `c ≥ a ∪ b` vanishes unless `(i, j, c) = (b, a, a ∪ b)`.
  have hzero (i j c : Fin 16) (hc : digitUnion a b ≤ c)
      (hne : i ≠ b ∨ j ≠ a ∨ c ≠ digitUnion a b) :
      (if digitUnion i j = c then u i * v j else 0) = 0 := by
    split_ifs with h
    · by_contra hne₀
      have hib := hu.le_of_apply_ne_zero (left_ne_zero_of_mul hne₀)
      have hja := hv.le_of_apply_ne_zero (right_ne_zero_of_mul hne₀)
      have h₁ := val_digitUnion_le i j
      have h₂ := congrArg Fin.val h
      rw [Fin.le_def] at hib hja hc
      rcases hne with hne | hne | hne <;> have := mt Fin.ext hne <;> omega
    · rfl
  refine ⟨?_, fun c hc => ?_⟩
  · rw [coeffMul_apply_eq_sum,
      Fintype.sum_eq_single b fun i hi =>
        Finset.sum_eq_zero fun j _ => hzero i j _ le_rfl (Or.inl hi),
      Fintype.sum_eq_single a fun j hj => hzero b j _ le_rfl (Or.inr (Or.inl hj)),
      ite_eq_left (digitUnion_comm b a)]
    exact mul_ne_zero hu.apply_ne_zero hv.apply_ne_zero
  · rw [coeffMul_apply_eq_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      hzero i j c hc.le (Or.inr (Or.inr hc.ne'))

end OneLayer

section TwoLayers

/-- The layer of a two-layer monomial. -/
inductive Layer where
  /-- The lower layer, at the positions `0, …, 15` of a stacked vector. -/
  | lower
  /-- The upper layer, at the positions `16, …, 31` of a stacked vector. -/
  | upper
  deriving DecidableEq

/-- The two layers form a finite type. -/
instance Layer.instFintype : Fintype Layer :=
  ⟨{.lower, .upper}, fun x => by cases x <;> simp⟩

/-- A two-layer monomial `(ℓ, a)`: a layer `ℓ` and an index `a`. There are `32`. -/
abbrev TwoLayerMonomial : Type :=
  Layer × Fin 16

/-- The position of a two-layer monomial in a stacked vector `(z | s)`: `(lower, a)` is at
position `a` and `(upper, a)` at position `16 + a`. -/
def TwoLayerMonomial.position : TwoLayerMonomial → Fin (16 + 16)
  | (.lower, a) => Fin.castAdd 16 a
  | (.upper, a) => Fin.natAdd 16 a

/-- The lower monomial `(lower, a)` is at position `a`. -/
@[simp]
theorem TwoLayerMonomial.position_lower (a : Fin 16) :
    TwoLayerMonomial.position (.lower, a) = Fin.castAdd 16 a :=
  rfl

/-- The upper monomial `(upper, a)` is at position `16 + a`. -/
@[simp]
theorem TwoLayerMonomial.position_upper (a : Fin 16) :
    TwoLayerMonomial.position (.upper, a) = Fin.natAdd 16 a :=
  rfl

/-- Every upper monomial lies above every lower one. -/
theorem TwoLayerMonomial.position_lower_lt_position_upper (a b : Fin 16) :
    TwoLayerMonomial.position (.lower, a) < TwoLayerMonomial.position (.upper, b) := by
  rw [position_lower, position_upper, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

open TwoLayerMonomial

/-- On two layers, `(z, s) ↦ (∂_i z + A s, ∂_i s)` lowers an upper leading monomial: if
`i ∈ S(a)` and `(z | s)` has leading position `(upper, a)`, then the stacked vector of the
image has leading position `(upper, a \ i)`. -/
theorem isLeadingPosition_append_derivative_of_upper {i : Fin 4}
    (A : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2) {z s : Fin 16 → ZMod 2} {a : Fin 16}
    (hi : i ∈ digitSet a) (h : IsLeadingPosition (Fin.append z s) (position (.upper, a))) :
    IsLeadingPosition (Fin.append (derivative i z + A s) (derivative i s))
      (position (.upper, digitErase a i)) := by
  rw [position_upper, isLeadingPosition_append_natAdd_iff] at h ⊢
  exact isLeadingPosition_derivative h hi

/-- On two layers, `(z, s) ↦ (∂_i z + A s, ∂_i s)` lowers a lower leading monomial: if
`i ∈ S(a)` and `(z | s)` has leading position `(lower, a)`, then the stacked vector of the
image has leading position `(lower, a \ i)`. -/
theorem isLeadingPosition_append_derivative_of_lower {i : Fin 4}
    (A : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2) {z s : Fin 16 → ZMod 2} {a : Fin 16}
    (hi : i ∈ digitSet a) (h : IsLeadingPosition (Fin.append z s) (position (.lower, a))) :
    IsLeadingPosition (Fin.append (derivative i z + A s) (derivative i s))
      (position (.lower, digitErase a i)) := by
  rw [position_lower, isLeadingPosition_append_castAdd_iff] at h ⊢
  obtain ⟨hz, rfl⟩ := h
  rw [map_zero, map_zero, add_zero]
  exact ⟨isLeadingPosition_derivative hz hi, rfl⟩

/-- On two layers, `(z, s) ↦ (μ_b s, 0)` moves an upper leading monomial to the lower layer:
if `S(b) ∩ S(a) = ∅` and `(z | s)` has leading position `(upper, a)`, then `(μ_b s | 0)` has
leading position `(lower, a ∪ b)`. -/
theorem isLeadingPosition_append_monomialMul_of_upper {z s : Fin 16 → ZMod 2} {a b : Fin 16}
    (hab : Disjoint (digitSet b) (digitSet a))
    (h : IsLeadingPosition (Fin.append z s) (position (.upper, a))) :
    IsLeadingPosition (Fin.append (monomialMul b s) 0) (position (.lower, digitUnion a b)) := by
  rw [position_upper, isLeadingPosition_append_natAdd_iff] at h
  rw [position_lower, isLeadingPosition_append_castAdd_iff]
  exact ⟨isLeadingPosition_monomialMul h hab, rfl⟩

end TwoLayers

end Erdos1162.AlgebraicNormalForm
