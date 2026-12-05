module

public import Erdos1162.LabelledBlockSystem
public import Erdos1162.WreathProductAction
public import Erdos1162.WreathProductMap

/-!
# The imprimitive embedding

Let `(X, b, x₀)` be a labelled block system of an action of `A` on `Ω`, with base block `B₀`, the
group `L` induced on `B₀` by its setwise stabilizer through `r`, and the group `T` induced on `X`
through `τ`. A normalized transversal `(g_x)` gives the point bijection `Φ : B₀ × X ≃ Ω`,
`Φ(ω, x) = g_x • ω`, and the imprimitive embedding `θ : A →* W(L, T, X)` with block projection
`τ(a)` and base coordinate `r(g_x⁻¹ a g_{a⁻¹ x})` at `x`. The point bijection carries the
imprimitive action of `θ(a)` to the action of `a`, which determines `θ(a)`. The embedding is onto
each block stabilizer coordinate, and it is injective when `A` acts faithfully on `Ω`.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

/-- A normalized transversal for the action of `A` on `X` with base point `x₀`: a family `g_x` of
elements of `A` with `g_x • x₀ = x` for every `x` and `g_{x₀} = 1`. -/
structure Transversal (A : Type*) {X : Type*} [Group A] [MulAction A X] (x₀ : X) where
  /-- The family `x ↦ g_x`. -/
  toFun : X → A
  /-- `g_x • x₀ = x`. -/
  apply_smul : ∀ x, toFun x • x₀ = x
  /-- `g_{x₀} = 1`. -/
  apply_base : toFun x₀ = 1

namespace Transversal

variable {A X : Type*} [Group A] [MulAction A X] {x₀ : X}

/-- A transversal is applied as the function `x ↦ g_x`. -/
instance instCoeFun : CoeFun (Transversal A x₀) fun _ => X → A :=
  ⟨toFun⟩

attribute [simp] apply_smul apply_base

/-- A transitive action has a normalized transversal. -/
instance nonempty [IsPretransitive A X] : Nonempty (Transversal A x₀) := by
  classical
  refine ⟨⟨fun x => if x = x₀ then 1 else (exists_smul_eq A x₀ x).choose, fun x => ?_,
    ite_eq_left rfl⟩⟩
  by_cases h : x = x₀
  · rw [ite_eq_left h, one_smul, h]
  · rw [ite_eq_right h]
    exact (exists_smul_eq A x₀ x).choose_spec

end Transversal

namespace LabelledBlockSystem

variable {A Ω X : Type*} [Group A] [MulAction A Ω] [MulAction A X]
  (S : LabelledBlockSystem A Ω X) (g : Transversal A S.baseLabel)

/-- The point bijection `Φ : B₀ × X ≃ Ω`, `Φ(ω, x) = g_x • ω`, with inverse
`ω ↦ (g_{b ω}⁻¹ • ω, b ω)`. -/
def pointEquiv : S.baseBlock × X ≃ Ω where
  toFun p := g p.2 • (p.1 : Ω)
  invFun ω := (⟨(g (S.blockMap ω))⁻¹ • ω, by
    rw [S.mem_baseBlock_iff, map_smul, inv_smul_eq_iff, g.apply_smul]⟩, S.blockMap ω)
  left_inv := by
    rintro ⟨⟨ω, hω⟩, x⟩
    have hx : S.blockMap (g x • ω) = x := by
      rw [map_smul, S.mem_baseBlock_iff.mp hω, g.apply_smul]
    refine Prod.ext (Subtype.ext ?_) hx
    simp only [hx, inv_smul_smul]
  right_inv ω := smul_inv_smul _ ω

/-- `Φ(ω, x) = g_x • ω`. -/
@[simp]
theorem pointEquiv_eq_smul (p : S.baseBlock × X) : S.pointEquiv g p = g p.2 • (p.1 : Ω) :=
  rfl

/-- `Φ(ω, x₀) = ω`. -/
theorem pointEquiv_apply_baseLabel (ω : S.baseBlock) : S.pointEquiv g (ω, S.baseLabel) = ω := by
  simp

/-- The block map sends `Φ(ω, x)` to `x`. -/
@[simp]
theorem blockMap_pointEquiv (p : S.baseBlock × X) : S.blockMap (S.pointEquiv g p) = p.2 := by
  rw [pointEquiv_eq_smul, map_smul, S.mem_baseBlock_iff.mp p.1.2, g.apply_smul]

/-- The point component of `Φ⁻¹(ω)` is `g_{b ω}⁻¹ • ω`. -/
@[simp]
theorem coe_pointEquiv_symm_apply_fst (ω : Ω) :
    (((S.pointEquiv g).symm ω).1 : Ω) = (g (S.blockMap ω))⁻¹ • ω :=
  rfl

/-- The label component of `Φ⁻¹(ω)` is `b ω`. -/
@[simp]
theorem pointEquiv_symm_apply_snd (ω : Ω) : ((S.pointEquiv g).symm ω).2 = S.blockMap ω :=
  rfl

/-- The degree product `|B₀| |X| = |Ω|` when `A` is transitive on `X`. -/
theorem card_baseBlock_mul_card [IsPretransitive A X] :
    Nat.card S.baseBlock * Nat.card X = Nat.card Ω := by
  obtain ⟨g⟩ : Nonempty (Transversal A S.baseLabel) := inferInstance
  rw [← Nat.card_prod, Nat.card_congr (S.pointEquiv g)]

/-- The element `g_x⁻¹ a g_{a⁻¹ x}` fixes the base label, so it stabilizes the base block. -/
theorem inv_mul_mul_mem_stabilizer_baseBlock (a : A) (x : X) :
    (g x)⁻¹ * a * g (a⁻¹ • x) ∈ stabilizer A S.baseBlock :=
  S.mem_stabilizer_baseBlock_of_smul_eq (by
    rw [mul_smul, mul_smul, g.apply_smul, smul_inv_smul, inv_smul_eq_iff, g.apply_smul])

/-- If `a` fixes `x`, then `g_x⁻¹ a g_x` stabilizes the base block. -/
theorem inv_mul_mul_mem_stabilizer_baseBlock_of_smul_eq {a : A} {x : X} (hax : a • x = x) :
    (g x)⁻¹ * a * g x ∈ stabilizer A S.baseBlock :=
  S.mem_stabilizer_baseBlock_of_smul_eq (by
    rw [mul_smul, mul_smul, g.apply_smul, hax, inv_smul_eq_iff, g.apply_smul])

/-- The imprimitive embedding `θ : A →* W(L, T, X)` into the wreath product of the group `L`
induced on the base block by the group `T` induced on the labels: `θ(a)` has block projection
`τ(a)` and base coordinate `r(g_x⁻¹ a g_{a⁻¹ x})` at `x`. -/
def imprimitiveEmbedding : A →* WreathProduct (inducedGroup (stabilizer A S.baseBlock) S.baseBlock)
    (inducedGroup A X) X where
  toFun a := ⟨fun x => toInducedGroup _ _ ⟨_, S.inv_mul_mul_mem_stabilizer_baseBlock g a x⟩,
    toInducedGroup A X a⟩
  map_one' := by
    refine WreathProduct.ext (fun x => ?_) (map_one _)
    rw [WreathProduct.one_left_apply, ← map_one (toInducedGroup _ _)]
    ext
    simp
  map_mul' a b := by
    refine WreathProduct.ext (fun x => ?_) (map_mul _ a b)
    rw [WreathProduct.mul_left_apply, ← map_mul]
    ext
    simp [mul_assoc, mul_smul, ← map_inv]

/-- The block projection of `θ(a)` is `τ(a)`. -/
@[simp]
theorem imprimitiveEmbedding_right (a : A) :
    (S.imprimitiveEmbedding g a).right = toInducedGroup A X a :=
  rfl

/-- The block projection of `θ` is `τ`. -/
theorem blockProjection_comp_imprimitiveEmbedding :
    WreathProduct.blockProjection.comp (S.imprimitiveEmbedding g) = toInducedGroup A X :=
  rfl

/-- The base coordinate of `θ(a)` at `x` is `r(g_x⁻¹ a g_{a⁻¹ x})`. -/
theorem imprimitiveEmbedding_left_apply (a : A) (x : X) :
    (S.imprimitiveEmbedding g a).left x =
      toInducedGroup _ _ ⟨_, S.inv_mul_mul_mem_stabilizer_baseBlock g a x⟩ :=
  rfl

/-- The point bijection carries the imprimitive action of `θ(a)` to the action of `a`:
`Φ(θ(a) • (ω, x)) = a • Φ(ω, x)`. -/
theorem pointEquiv_imprimitiveEmbedding_smul (a : A) (p : S.baseBlock × X) :
    S.pointEquiv g (S.imprimitiveEmbedding g a • p) = a • S.pointEquiv g p := by
  obtain ⟨ω, x⟩ := p
  simp [imprimitiveEmbedding_left_apply, mul_smul]

/-- `θ(a)` is the only element of the wreath product that the point bijection carries to the action
of `a`. -/
theorem eq_imprimitiveEmbedding [Nonempty Ω] {a : A}
    {w : WreathProduct (inducedGroup (stabilizer A S.baseBlock) S.baseBlock) (inducedGroup A X) X}
    (hw : ∀ p, S.pointEquiv g (w • p) = a • S.pointEquiv g p) : w = S.imprimitiveEmbedding g a := by
  have : Nonempty S.baseBlock := ⟨((S.pointEquiv g).symm (Classical.arbitrary Ω)).1⟩
  refine FaithfulSMul.eq_of_smul_eq_smul fun p => (S.pointEquiv g).injective ?_
  rw [hw, pointEquiv_imprimitiveEmbedding_smul]

/-- If `a` fixes `x`, the base coordinate of `θ(a)` at `x` is `r(g_x⁻¹ a g_x)`. -/
theorem imprimitiveEmbedding_left_of_smul_eq {a : A} {x : X} (hax : a • x = x) :
    (S.imprimitiveEmbedding g a).left x =
      toInducedGroup _ _ ⟨_, S.inv_mul_mul_mem_stabilizer_baseBlock_of_smul_eq g hax⟩ := by
  have h : a⁻¹ • x = x := by rw [inv_smul_eq_iff, hax]
  rw [imprimitiveEmbedding_left_apply]
  congr 1
  ext
  simp only [h]

/-- If `a` fixes the base label, the base coordinate of `θ(a)` at the base label is `r(a)`. -/
theorem imprimitiveEmbedding_left_baseLabel {a : A} (ha : a • S.baseLabel = S.baseLabel) :
    (S.imprimitiveEmbedding g a).left S.baseLabel =
      toInducedGroup _ _ ⟨a, S.mem_stabilizer_baseBlock_of_smul_eq ha⟩ := by
  rw [S.imprimitiveEmbedding_left_of_smul_eq g ha]
  congr 1
  ext
  simp

/-- The imprimitive embedding satisfies the surjectivity condition on block stabilizers: for every
label `x` and every `ℓ ∈ L`, some `a` with `a • x = x` has base coordinate `ℓ` at `x`. -/
theorem surjectiveOnBlockStabilizers_imprimitiveEmbedding :
    WreathProduct.SurjectiveOnBlockStabilizers (S.imprimitiveEmbedding g) := by
  intro x ℓ
  obtain ⟨s, rfl⟩ := toInducedGroup_surjective ℓ
  rcases S.baseBlock.eq_empty_or_nonempty with h | ⟨ω, hω⟩
  · have : IsEmpty S.baseBlock := Set.isEmpty_coe_sort.mpr h
    exact ⟨⟨1, by simp⟩, Subsingleton.elim _ _⟩
  · have hs : (s : A) • S.baseLabel = S.baseLabel := by
      have hsω := Set.smul_mem_smul_set (a := (s : A)) hω
      rw [mem_stabilizer_iff.mp s.2, S.mem_baseBlock_iff] at hsω
      rw [S.mem_baseBlock_iff] at hω
      rw [← hω, ← map_smul, hsω, hω]
    have hax : (g x * s * (g x)⁻¹) • x = x := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr (g.apply_smul x).symm, hs, g.apply_smul]
    refine ⟨⟨g x * s * (g x)⁻¹, hax⟩, ?_⟩
    rw [WreathProduct.blockCoordinate_apply, S.imprimitiveEmbedding_left_of_smul_eq g hax]
    congr 1
    ext
    simp [mul_assoc]

/-- The imprimitive embedding is injective when `A` acts faithfully on `Ω`. -/
theorem imprimitiveEmbedding_injective [FaithfulSMul A Ω] :
    Function.Injective (S.imprimitiveEmbedding g) := by
  intro a a' h
  refine FaithfulSMul.eq_of_smul_eq_smul fun ω : Ω => ?_
  obtain ⟨p, rfl⟩ := (S.pointEquiv g).surjective ω
  rw [← pointEquiv_imprimitiveEmbedding_smul, h, pointEquiv_imprimitiveEmbedding_smul]

end LabelledBlockSystem

variable {A Ω : Type*} [Group A] [MulAction A Ω] [IsPretransitive A Ω] {B : Set Ω}

/-- The degree product `|B| |Σ_B| = |Ω|` for a nonempty block `B` of a transitive action. -/
theorem card_mul_card_blockSystem (hB : IsBlock A B) (hne : B.Nonempty) :
    Nat.card B * Nat.card (blockSystem A B) = Nat.card Ω :=
  (canonicalLabelling hB hne).card_baseBlock_mul_card

end Erdos1162
