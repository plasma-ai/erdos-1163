module

public import Erdos1162.WreathCoordinateRepresentation
public import Erdos1162.DualKernelSeparation
public import Mathlib.Algebra.Module.ZMod

/-!
# Vector coordinates on elementary wreath kernels

For `ρ : A → W(D,Q,I)` and `φ : D → L`, suppose `ker φ` has vector coordinates in `V` that
intertwine conjugation with an `L`-representation. Then `vectorKernelCoordinates` maps the
compression kernel equivariantly into `I → V`, with image a subrepresentation. When `ρ` is injective
this identifies the kernel with its image, and a uniform generator bound for every subrepresentation
of the dual coordinate representation gives the same bound on the character tests for each invariant
kernel quotient (`elementary_wreath_separates_of_ambient_dual`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open WreathProduct

variable {A D Q I L V : Type} [Group A] [Group D] [Group Q] [MulAction Q I]
  [Group L] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
  (ρ : A →* WreathProduct D Q I) (φ : D →* L)
  (E : φ.ker ≃* Multiplicative V) (τ : Representation (ZMod p) L V)
  (hτ : ∀ d : D, ∀ k : φ.ker, (E (MulAut.conjNormal d k)).toAdd = τ (φ d) (E k).toAdd)

/-- The kernel coordinates in a vector space: `κ(k)_i = E(c_i(k))` on the kernel of
`F_φ ∘ ρ`, written multiplicatively. -/
def vectorKernelCoordinates : ((WreathProduct.map φ).comp ρ).ker →* Multiplicative (I → V) where
  toFun k := Multiplicative.ofAdd fun i => (E (kernelCoordinate ρ φ i k)).toAdd
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp only [map_one, toAdd_ofAdd, toAdd_one, Pi.zero_apply]
  map_mul' k l := by
    apply Multiplicative.toAdd.injective
    funext i
    simp only [map_mul, toAdd_ofAdd, toAdd_mul, Pi.add_apply]

@[simp] theorem vectorKernelCoordinates_apply (k : ((WreathProduct.map φ).comp ρ).ker) (i : I) :
    (vectorKernelCoordinates ρ φ E k).toAdd i = (E (kernelCoordinate ρ φ i k)).toAdd := rfl

theorem vectorKernelCoordinates_injective (hρ : Function.Injective ρ) :
    Function.Injective (vectorKernelCoordinates ρ φ E) := by
  intro a b h
  apply pi_kernelCoordinate_injective hρ φ
  funext i
  rw [MonoidHom.pi_apply,MonoidHom.pi_apply]
  apply E.injective
  apply Multiplicative.toAdd.injective
  exact congrFun (congrArg Multiplicative.toAdd h) i

include hτ in
/-- Actual conjugation acts on each kernel coordinate by the compressed
monomial action, including the original correlation between coordinates. -/
theorem vectorKernelCoordinates_conj (a : A) (k : ((WreathProduct.map φ).comp ρ).ker) :
    (vectorKernelCoordinates ρ φ E (MulAut.conjNormal a k)).toAdd =
      wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ
        (QuotientGroup.mk' _ a) (vectorKernelCoordinates ρ φ E k).toAdd := by
  funext i
  let c := WreathProduct.kernelCoordinate ρ φ
  have htop : (ρ k.val).right = 1 := (mem_ker_map_comp.mp k.property).1
  have hc : c i (MulAut.conjNormal a k) =
      MulAut.conjNormal ((ρ a).left i) (c ((ρ a).right⁻¹ • i) k) := by
    apply Subtype.ext
    change (ρ (a*k.val*a⁻¹)).left i =
      (ρ a).left i * (ρ k.val).left ((ρ a).right⁻¹ • i) * ((ρ a).left i)⁻¹
    simp only [map_mul, map_inv, mul_left_apply, SemidirectProduct.mul_right, inv_left_apply,
      htop, mul_one, smul_inv_smul]
  change (E (c i (MulAut.conjNormal a k))).toAdd =
    τ (φ ((ρ a).left i)) (E (c ((ρ a).right⁻¹ • i) k)).toAdd
  rw [hc]
  exact hτ _ _

/-- The image of the actual elementary kernel is a subrepresentation of the
coordinate product under its compressed quotient. -/
noncomputable def elementaryWreathSubrepresentation :
    Subrepresentation (wreathCoordinateRepresentation
      (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ) := by
  let e := vectorKernelCoordinates ρ φ E
  let S : AddSubgroup (I → V) := e.range.toAddSubgroup
  refine ⟨AddSubgroup.toZModSubmodule p S,?_⟩
  intro g v hv
  change Multiplicative.ofAdd v ∈ e.range at hv
  obtain ⟨k,hk⟩ := hv
  have hkv : (e k).toAdd = v := congrArg Multiplicative.toAdd hk
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective _ g
  change Multiplicative.ofAdd (wreathCoordinateRepresentation
    (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ g v) ∈ e.range
  refine ⟨MulAut.conjNormal a k,?_⟩
  apply Multiplicative.toAdd.injective
  change (e (MulAut.conjNormal a k)).toAdd =
    wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ g v
  rw [← ha, ← hkv]
  exact vectorKernelCoordinates_conj ρ φ E τ hτ a k

/-- The subrepresentation retains the group law of the entire actual kernel. -/
noncomputable def elementaryWreathKernelEquiv (hρ : Function.Injective ρ) :
    ((WreathProduct.map φ).comp ρ).ker ≃*
      Multiplicative (elementaryWreathSubrepresentation ρ φ E τ hτ).toSubmodule := by
  let e := vectorKernelCoordinates ρ φ E
  let S := elementaryWreathSubrepresentation ρ φ E τ hτ
  let f : ((WreathProduct.map φ).comp ρ).ker →* Multiplicative S.toSubmodule := {
    toFun k := Multiplicative.ofAdd ⟨(e k).toAdd,⟨k,rfl⟩⟩
    map_one' := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_one e))
    map_mul' k l := by
      apply Multiplicative.toAdd.injective
      exact Subtype.ext (congrArg Multiplicative.toAdd (map_mul e k l)) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    apply vectorKernelCoordinates_injective ρ φ E hρ
    apply Multiplicative.toAdd.injective
    exact congrArg Subtype.val (congrArg Multiplicative.toAdd h)
  · intro v
    have hmem := v.toAdd.property
    change Multiplicative.ofAdd v.toAdd.val ∈ e.range at hmem
    obtain ⟨k,hk⟩ := hmem
    refine ⟨k,?_⟩
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (congrArg Multiplicative.toAdd hk)

include E hτ in
/-- A bound on every ambient dual submodule transfers to separating characters
of every invariant quotient of the actual elementary wreath kernel. -/
theorem elementary_wreath_separates_of_ambient_dual (hρ : Function.Injective ρ) {t : ℕ}
    (hgen : SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation
        (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ).dual t) :
    OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' ((WreathProduct.map φ).comp ρ).ker)
      (Multiplicative (ZMod p)) t := by
  classical
  let R := A ⧸ ((WreathProduct.map φ).comp ρ).ker
  let π : A →* R := QuotientGroup.mk' _
  let σ := wreathCoordinateRepresentation (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)) τ
  let S := elementaryWreathSubrepresentation ρ φ E τ hτ
  let d : σ.dual.IntertwiningMap S.toRepresentation.dual := {
    toLinearMap := S.toSubmodule.subtype.dualMap
    isIntertwining' _ := rfl }
  have hd : Function.Surjective d := LinearMap.dualMap_surjective_of_injective Subtype.val_injective
  let e :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' ((WreathProduct.map φ).comp ρ).ker)).trans
    (elementaryWreathKernelEquiv ρ φ E τ hτ hρ)
  let lift (g : R) := (QuotientGroup.mk'_surjective ((WreathProduct.map φ).comp ρ).ker g).choose
  apply separates_of_dual_generators p π e S.toRepresentation lift _
    (SubrepresentationsGeneratedByAtMost.of_surjective_intertwining hgen d hd)
  intro g k
  apply Subtype.ext
  let k' : ((WreathProduct.map φ).comp ρ).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' ((WreathProduct.map φ).comp ρ).ker)) k
  have h := vectorKernelCoordinates_conj ρ φ E τ hτ (lift g) k'
  have he : π (lift g) = g :=
    (QuotientGroup.mk'_surjective ((WreathProduct.map φ).comp ρ).ker g).choose_spec
  change (vectorKernelCoordinates ρ φ E (MulAut.conjNormal (lift g) k')).toAdd =
    σ (π (lift g)) (vectorKernelCoordinates ρ φ E k').toAdd at h
  rw [he] at h
  exact h

/-- info: 'Erdos1162.elementary_wreath_separates_of_ambient_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementary_wreath_separates_of_ambient_dual

end Erdos1162
