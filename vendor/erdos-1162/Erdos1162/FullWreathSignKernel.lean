module

public import Erdos1162.CompressedSubgroupCensus

/-!
# Full subdirect simple kernels of wreath subgroups

For an injective `ρ : A → P ≀ Q` with surjective top onto a transitive `Q` and full image on block
stabilizers, and `φ : P → T` with simple kernel, a nontrivial kernel of the induced map has full
image on each kernel coordinate (`compression_kernelCoordinate_surjective_of_nontrivial`).
Transported to the direct product of copies of a simple group `S ≃ ker φ`, the nontrivial kernel of
such a subgroup of the wreath product is full subdirect (`wreath_sign_kernel_full_subdirect`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open WreathProduct MulAction

section Wreath

variable {P T Q I A : Type} [Group P] [Group T] [Group Q] [MulAction Q I]

variable [Group A] [IsPretransitive Q I]

/-- A nontrivial actual compression kernel has full image on each simple
coordinate when the top is transitive and every original component is full. -/
theorem compression_kernelCoordinate_surjective_of_nontrivial
    (ρ : A →* WreathProduct P Q I) (hρ : Function.Injective ρ)
    (ht : Function.Surjective (fun a : A => (ρ a).right))
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (φ : P →* T) [IsSimpleGroup φ.ker] [Nontrivial ((WreathProduct.map φ).comp ρ).ker] (j : I) :
    Function.Surjective (WreathProduct.kernelCoordinate ρ φ j) := by
  classical
  let E := ((WreathProduct.map φ).comp ρ).ker
  let p := WreathProduct.kernelCoordinate ρ φ
  obtain ⟨k,hk⟩ := exists_ne (1 : E)
  have hc : ∃ i, p i k ≠ 1 := by
    by_contra! h
    apply hk
    apply pi_kernelCoordinate_injective hρ φ
    funext i
    change p i k = p i 1
    rw [h i,map_one]
  obtain ⟨i,hi⟩ := hc
  have hs (i : I) : (p i).range = ⊥ ∨ (p i).range = ⊤ := by
    let : (p i).range.Normal := hfull.normal_range_kernelCoordinate φ i
    exact Subgroup.Normal.eq_bot_or_eq_top _
  have hpi : Function.Surjective (p i) := by
    apply MonoidHom.range_eq_top.mp
    refine (hs i).resolve_left (fun h => hi ?_)
    exact Subgroup.mem_bot.mp (h ▸ (show p i k ∈ (p i).range from ⟨k,rfl⟩))
  obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q i j
  obtain ⟨a,ha⟩ := ht q
  change (ρ a).right = q at ha
  have ha' : (ρ a).right • i = j := by rw [ha,hq]
  intro c
  let d : φ.ker := ⟨((ρ a).left j)⁻¹*c.val*(ρ a).left j,by
    change φ (((ρ a).left j)⁻¹*c.val*(ρ a).left j) = 1
    simp [show φ c.val = 1 from c.property]⟩
  obtain ⟨z,hz⟩ := hpi d
  let e : E :=
    ⟨a*z.val*a⁻¹,((WreathProduct.map φ).comp ρ).normal_ker.conj_mem z.val z.property a⟩
  refine ⟨e,?_⟩
  apply Subtype.ext
  change (ρ (a*z.val*a⁻¹)).left j = c.val
  rw [map_mul,map_mul,map_inv,← ha']
  have hzright := (mem_ker_map_comp.mp z.property).1
  rw [conj_left_smul _ hzright i,ha']
  have he : (ρ z.val).left i = d.val := congrArg Subtype.val hz
  rw [he]
  dsimp only [d]
  group

/-- The actual kernel, transported to the literal direct product of local
simple kernels, is full subdirect as soon as it is nontrivial. -/
theorem wreath_sign_kernel_full_subdirect
    (φ : P →* T) {S : Type} [Group S] [IsSimpleGroup S]
    (eK : φ.ker ≃* S) (H : Subgroup (WreathProduct P Q I))
    (ht : Function.Surjective (fun a : H => a.val.right))
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers H.subtype)
    (hK : subgroupKernelRestriction (WreathProduct.map φ) H ≠ ⊥) :
    IsFullSubdirect ((subgroupKernelRestriction (WreathProduct.map φ) H).map
      ((wreath_base_kernel_equiv φ).trans (MulEquiv.piCongrRight (fun _ : I => eK))).toMonoidHom) := by
  let ρ := H.subtype
  let E := ((WreathProduct.map φ).comp ρ).ker
  have ne : Nontrivial E := by
    obtain ⟨x,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
    refine ⟨⟨1,⟨⟨x.val.val,x.property⟩,x.val.property⟩,?_⟩⟩
    intro he
    exact hne (Subtype.ext (Subtype.ext (congrArg (fun y : E => y.val.val) he.symm)))
  let : Nontrivial E := ne
  let : IsSimpleGroup φ.ker := eK.isSimpleGroup
  intro i y
  obtain ⟨k,hk⟩ := compression_kernelCoordinate_surjective_of_nontrivial ρ Subtype.val_injective
    ht hfull φ i (eK.symm y)
  let z : (WreathProduct.map (Q := Q) (I := I) φ).ker := ⟨k.val.val,k.property⟩
  have hz : z ∈ subgroupKernelRestriction (WreathProduct.map φ) H := k.val.property
  let e := (wreath_base_kernel_equiv (Q := Q) (I := I) φ).trans (MulEquiv.piCongrRight (fun _ : I => eK))
  refine ⟨⟨e z,⟨z,hz,rfl⟩⟩,?_⟩
  change eK (WreathProduct.kernelCoordinate ρ φ i k) = y
  rw [hk,MulEquiv.apply_symm_apply]

end Wreath

end Erdos1162

/-- info: 'Erdos1162.wreath_sign_kernel_full_subdirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.wreath_sign_kernel_full_subdirect
