module

public import Erdos1162.ElementaryCompressionKernel
public import Erdos1162.RelativeWreathCensus
public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Coinduction chart for elementary compression kernels

For `ρ : A → W(D,Q,I)` and `φ : D → D′`, suppose the local kernel `ker φ` and the compression kernel
`ker(WreathProduct.map φ ∘ ρ)` are abelian and killed by `p`. Conjugating and evaluating at `i` maps
the compression kernel into the representation coinduced from `compressionCoordinateStabilizer ρ i`
(`elementaryCompressionToCoind`). If `ρ` is injective, its projection onto `Q` is surjective and `Q`
acts transitively on `I`, the stabilizer has index `|I|` and the map is injective, as is the
induced-representation chart at finite index.
-/

@[expose] public section

set_option autoImplicit false

open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

section

variable {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
  (ρ : A →* WreathProduct D Q I) (φ : D →* D')

/-- The subgroup whose top component fixes the chosen block. -/
def compressionCoordinateStabilizer (i : I) : Subgroup A :=
  (MulAction.stabilizer Q i).comap (rightHom.comp ρ)

theorem compressionCoordinateStabilizer_fixed (i : I)
    (a : compressionCoordinateStabilizer ρ i) : (ρ a.val).right • i = i :=
  MulAction.mem_stabilizer_iff.mp a.property

/-- The index of the coordinate stabilizer is the number of blocks in a
transitive full-top chart. -/
theorem compressionCoordinateStabilizer_index [MulAction.IsPretransitive Q I]
    (hTop : Function.Surjective fun a => (ρ a).right) (i : I) :
    (compressionCoordinateStabilizer ρ i).index = Nat.card I := by
  let : MulAction A I := MulAction.compHom I (rightHom.comp ρ)
  let : MulAction.IsPretransitive A I := ⟨fun j k => by
    obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q j k
    obtain ⟨a,ha⟩ := hTop q
    change (ρ a).right = q at ha
    exact ⟨a,show (ρ a).right • j = k by rw [ha,hq]⟩⟩
  let e : MulAction.orbit A i ≃ I :=
    { toFun := Subtype.val
      invFun := fun j => ⟨j, by rw [MulAction.orbit_eq_univ A i]; exact Set.mem_univ j⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  change (MulAction.stabilizer A i).index = Nat.card I
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr ((MulAction.orbitEquivQuotientStabilizer A i).symm.trans e)

/-- The chosen local component is a homomorphism on the block stabilizer. -/
def compressionStabilizerComponent (i : I) : compressionCoordinateStabilizer ρ i →* D where
  toFun a := (ρ a.val).left i
  map_one' := by simp
  map_mul' a b := by
    have h : (ρ a.val).right⁻¹ • i = i :=
      inv_smul_eq_iff.mpr (compressionCoordinateStabilizer_fixed ρ i a).symm
    change (ρ (a.val * b.val)).left i = (ρ a.val).left i * (ρ b.val).left i
    simp [h]

variable [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
  {p : ℕ} (hLocal : ∀ x : φ.ker, x^p = 1)
  (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)

/-- The block stabilizer acts on the chosen local kernel by conjugation
through its literal component homomorphism. -/
def elementaryCompressionStabilizerRep (i : I) :
    letI := zmodModule hLocal
    Representation (ZMod p) (compressionCoordinateStabilizer ρ i) (Additive φ.ker) :=
  letI := zmodModule hLocal
  (conjRepresentation φ.ker p).comp (compressionStabilizerComponent ρ i)

/-- Coordinate evaluation intertwines the two stabilizer actions. -/
theorem elementaryCompressionCoordinate_equivariant (i : I)
    (a : compressionCoordinateStabilizer ρ i) (x : Additive ((WreathProduct.map φ).comp ρ).ker) :
    letI := zmodModule hKernel
    elementaryCompressionCoordinate ρ φ hLocal hKernel i
      (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p a.val x) =
    elementaryCompressionStabilizerRep ρ φ hLocal i a
      (elementaryCompressionCoordinate ρ φ hLocal hKernel i x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have hx : (ρ x.toMul.val).right = 1 := (mem_ker_map_comp.mp x.toMul.property).1
  change (ρ (a.val * x.toMul.val * a.val⁻¹)).left i =
    (ρ a.val).left i * (ρ x.toMul.val).left i * ((ρ a.val).left i)⁻¹
  rw [map_mul, map_mul, map_inv]
  exact conj_left_of_smul_eq _ hx (compressionCoordinateStabilizer_fixed ρ i a)

/-- Evaluation at one coordinate after every ambient conjugation is a map
into coinduction from its stabilizer. -/
def elementaryCompressionToCoind (i : I) :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).IntertwiningMap
      (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
        (elementaryCompressionStabilizerRep ρ φ hLocal i)) := by
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  let S := compressionCoordinateStabilizer ρ i
  let τ := conjRepresentation ((WreathProduct.map φ).comp ρ).ker p
  let σ := elementaryCompressionStabilizerRep ρ φ hLocal i
  let c := elementaryCompressionCoordinate ρ φ hLocal hKernel i
  refine
    { toFun := fun x => ⟨fun a => c (τ a x), ?_⟩
      map_add' := ?_
      map_smul' := ?_
      isIntertwining' := ?_ }
  · intro b a
    change c (τ (b.val * a) x) = σ b (c (τ a x))
    rw [map_mul, Module.End.mul_apply]
    exact elementaryCompressionCoordinate_equivariant ρ φ hLocal hKernel i b _
  · intro x y
    apply Subtype.ext
    funext a
    change c (τ a (x + y)) = c (τ a x) + c (τ a y)
    rw [map_add, map_add]
  · intro t x
    apply Subtype.ext
    funext a
    change c (τ a (t • x)) = t • c (τ a x)
    rw [map_smul, map_smul]
  · intro a
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext b
    change c (τ b (τ a x)) = c (τ (b * a) x)
    rw [map_mul, Module.End.mul_apply]

@[simp]
theorem elementaryCompressionToCoind_apply (i : I)
    (x : Additive ((WreathProduct.map φ).comp ρ).ker) (a : A) :
    letI := zmodModule hKernel
    (elementaryCompressionToCoind ρ φ hLocal hKernel i x).val a =
      elementaryCompressionCoordinate ρ φ hLocal hKernel i
        (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p a x) :=
  rfl

/-- A faithful full-top chart determines the elementary kernel from the
conjugates of any one block evaluation. -/
theorem elementaryCompressionToCoind_injective [MulAction.IsPretransitive Q I]
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right) (i : I) :
    Function.Injective (elementaryCompressionToCoind ρ φ hLocal hKernel i) := by
  intro x y hxy
  apply Additive.toMul.injective
  apply WreathProduct.pi_kernelCoordinate_injective hρ φ
  funext j
  obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q j i
  obtain ⟨a,ha⟩ := hTop q
  have haj : (ρ a).right⁻¹ • i = j := inv_smul_eq_iff.mpr (ha.symm ▸ hq).symm
  have hx : (ρ x.toMul.val).right = 1 := (mem_ker_map_comp.mp x.toMul.property).1
  have hy : (ρ y.toMul.val).right = 1 := (mem_ker_map_comp.mp y.toMul.property).1
  have h := congrArg (fun f => f.val a) hxy
  simp only [elementaryCompressionToCoind_apply, elementaryCompressionCoordinate_apply,
    conjRepresentation_apply_eq_ofMul] at h
  have hf := congrArg (fun z : Additive φ.ker => z.toMul.val) h
  change (ρ (a * x.toMul.val * a⁻¹)).left i = (ρ (a * y.toMul.val * a⁻¹)).left i at hf
  simp only [map_mul, map_inv, conj_eq_inl _ hx, conj_eq_inl _ hy, SemidirectProduct.left_inl,
    haj] at hf
  apply Subtype.ext
  exact mul_left_cancel (mul_right_cancel hf)

open CategoryTheory in
/-- The forward chart expressed in the induced representation at finite
stabilizer index. -/
noncomputable def elementaryCompressionToInd (i : I)
    [(compressionCoordinateStabilizer ρ i).FiniteIndex] :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    Rep.of (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p) ⟶
      Rep.ind (compressionCoordinateStabilizer ρ i).subtype
        (Rep.of (elementaryCompressionStabilizerRep ρ φ hLocal i)) := by
  classical
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  exact Rep.ofHom (elementaryCompressionToCoind ρ φ hLocal hKernel i) ≫
    (Rep.indCoindIso (Rep.of (elementaryCompressionStabilizerRep ρ φ hLocal i))).inv

/-- Passing through the finite-index induction isomorphism preserves the
injectivity of coordinate evaluation. -/
theorem elementaryCompressionToInd_injective [MulAction.IsPretransitive Q I]
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right) (i : I)
    [(compressionCoordinateStabilizer ρ i).FiniteIndex] :
    Function.Injective (elementaryCompressionToInd ρ φ hLocal hKernel i).hom := by
  classical
  let := zmodModule hLocal
  let := zmodModule hKernel
  have h := elementaryCompressionToCoind_injective ρ φ hLocal hKernel hρ hTop i
  let e := Rep.indCoindIso (Rep.of (elementaryCompressionStabilizerRep ρ φ hLocal i))
  have hi : Function.Injective e.inv.hom := (Rep.mono_iff_injective e.inv).mp inferInstance
  exact hi.comp h

end

/-- info: 'Erdos1162.elementaryCompressionToInd_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementaryCompressionToInd_injective

end Erdos1162
