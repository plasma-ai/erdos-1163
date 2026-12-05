module

public import Erdos1162.NaturalAlternatingBlockComparison
public import Erdos1162.SimpleSubdirectCensus

/-!
# Census of subgroups through compressed images

`subgroup_eq_of_compressed_image_and_self_normalizing` recovers a subgroup from its image under `π`
and its intersection with `ker π`, when that intersection is self-normalizing in the kernel.
`wreath_base_kernel_equiv` identifies the kernel of the compression `WreathProduct.map φ` with
`I → ker φ`. For a kernel `I → S` with `S` simple and centerless, `card_full_subdirect_preimages_le`
bounds the subgroups with a prescribed image whose kernel part is full subdirect by
`(|I| · |Aut S|)^|I|`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open WreathProduct

/-- The intersection with a homomorphism's kernel, regarded inside that kernel. -/
def subgroupKernelRestriction {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (H : Subgroup G) : Subgroup π.ker :=
  H.comap π.ker.subtype

/-- A subgroup is recovered from its projected subgroup and its intersection
with the kernel if that intersection is self-normalizing inside the kernel. -/
theorem subgroup_eq_of_compressed_image_and_self_normalizing
    {G Q : Type} [Group G] [Group Q] (π : G →* Q) {H L : Subgroup G}
    (him : H.map π = L.map π)
    (hrest : subgroupKernelRestriction π H = subgroupKernelRestriction π L)
    (hn : Subgroup.normalizer (subgroupKernelRestriction π H : Set π.ker) =
      subgroupKernelRestriction π H) :
    H = L := by
  have hle {A B : Subgroup G} (hπ : A.map π = B.map π)
      (hr : subgroupKernelRestriction π A = subgroupKernelRestriction π B)
      (hNorm : Subgroup.normalizer (subgroupKernelRestriction π A : Set π.ker) =
        subgroupKernelRestriction π A) : A ≤ B := by
    intro x hx
    have hy : π x ∈ B.map π := hπ ▸ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hy
    let k : π.ker := ⟨x*y⁻¹,by change π (x*y⁻¹) = 1; simp [he]⟩
    have hk : k ∈ Subgroup.normalizer (subgroupKernelRestriction π A : Set π.ker) := by
      apply Subgroup.mem_normalizer_iff.mpr
      have stab (R : Subgroup G) (z : G) (hz : z ∈ R)
          (g : π.ker) (hg : g ∈ subgroupKernelRestriction π R) :
          z*g.val*z⁻¹ ∈ R := R.mul_mem (R.mul_mem hz hg) (R.inv_mem hz)
      intro g
      constructor
      · intro hg
        have hg' : g ∈ subgroupKernelRestriction π B := hr ▸ hg
        let t : π.ker := ⟨y⁻¹*g.val*y,by change π (y⁻¹*g.val*y) = 1; simp [show π g.val = 1 from g.property]⟩
        have ht : t ∈ subgroupKernelRestriction π B := by
          change y⁻¹*g.val*y ∈ B
          simpa only [inv_inv] using stab B y⁻¹ (B.inv_mem hy) g hg'
        have ht' : t ∈ subgroupKernelRestriction π A := hr.symm ▸ ht
        have h := stab A x hx t ht'
        change k.val*g.val*k.val⁻¹ ∈ A
        simpa only [k,t,mul_inv_rev,inv_inv,mul_assoc] using h
      · intro hg
        let t : π.ker := ⟨x⁻¹*(k*g*k⁻¹).val*x,by
          change π (x⁻¹*(k*g*k⁻¹).val*x) = 1
          simp [show π k.val = 1 from k.property,show π g.val = 1 from g.property]⟩
        have ht : t ∈ subgroupKernelRestriction π A := by
          change x⁻¹*(k*g*k⁻¹).val*x ∈ A
          simpa only [inv_inv] using stab A x⁻¹ (A.inv_mem hx) _ hg
        have ht' : t ∈ subgroupKernelRestriction π B := hr ▸ ht
        have h := stab B y hy t ht'
        have hval : y*t.val*y⁻¹ = g.val := by
          change y*(x⁻¹*(x*y⁻¹*g.val*(x*y⁻¹)⁻¹)*x)*y⁻¹ = g.val
          group
        rw [hval] at h
        exact hr.symm ▸ (show g ∈ subgroupKernelRestriction π B from h)
    rw [hNorm,hr] at hk
    have hprod := B.mul_mem (show k.val ∈ B from hk) hy
    simpa only [k,inv_mul_cancel_right] using hprod
  exact le_antisymm (hle him hrest hn) (hle him.symm hrest.symm (hrest ▸ hn))

/-- The ambient sign-compression kernel is the direct product of the local
sign kernels. -/
def wreath_base_kernel_equiv {D M Q I : Type} [Group D] [Group M] [Group Q]
    [MulAction Q I] (φ : D →* M) :
    (WreathProduct.map (Q := Q) (I := I) φ).ker ≃* (I → φ.ker) where
  toFun a i := ⟨a.val.left i,(mem_ker_map.mp a.property).2 i⟩
  invFun f := ⟨⟨fun i => (f i).val,1⟩,mem_ker_map.mpr ⟨rfl,fun i => (f i).property⟩⟩
  left_inv a := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact (mem_ker_map.mp a.property).1.symm
  right_inv _ := rfl
  map_mul' a b := by
    funext i
    apply Subtype.ext
    change a.val.left i * b.val.left (a.val.right⁻¹ • i) = a.val.left i * b.val.left i
    rw [(mem_ker_map.mp a.property).1,inv_one,one_smul]

/-- For a prescribed compressed image, the preimages whose kernels project
onto every simple local factor are bounded by the number of subdirect kernels. -/
theorem card_full_subdirect_preimages_le {G Q I S : Type} [Group G] [Group Q]
    [Finite G] [Finite Q] [Finite I] [Group S] [Finite S] [IsSimpleGroup S] (hZ : IsCenterless S)
    (π : G →* Q) (e : π.ker ≃* (I → S)) (L : Subgroup Q) :
    Nat.card {H : Subgroup G // H.map π = L ∧
      IsFullSubdirect ((subgroupKernelRestriction π H).map e.toMonoidHom)} ≤
        (Nat.card I * Nat.card (MulAut S))^Nat.card I := by
  let f (H : {H : Subgroup G // H.map π = L ∧
      IsFullSubdirect ((subgroupKernelRestriction π H).map e.toMonoidHom)}) :
      {K : Subgroup (I → S) // IsFullSubdirect K} :=
    ⟨(subgroupKernelRestriction π H.val).map e.toMonoidHom,H.property.2⟩
  have hi : Function.Injective f := by
    intro H H' he
    apply Subtype.ext
    have hrest := Subgroup.map_injective (f := e.toMonoidHom) e.injective (congrArg Subtype.val he)
    apply subgroup_eq_of_compressed_image_and_self_normalizing π
      (H.property.1.trans H'.property.1.symm) hrest
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [Subgroup.map_equiv_normalizer_eq]
    exact full_subdirect_self_normalizing hZ _ H.property.2
  exact (Nat.card_le_card_of_injective f hi).trans (card_full_subdirect_le hZ)

end Erdos1162

/-- info: 'Erdos1162.card_full_subdirect_preimages_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_full_subdirect_preimages_le
