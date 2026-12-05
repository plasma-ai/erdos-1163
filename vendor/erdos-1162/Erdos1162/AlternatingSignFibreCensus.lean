module

public import Erdos1162.FullWreathSignKernel
public import Erdos1162.WreathSectionCensus

/-!
# Full simple wreath subgroups over a fixed compressed image

Suppose `Q` acts transitively on the block set `I`. A subgroup of `P ≀ Q` surjecting onto `Q` and
each block stabilizer component has transitive image on `T × I` after a surjective local quotient
`φ : P → T`. If `ker φ` is isomorphic to a centerless simple group `S`,
`card_full_simple_wreath_preimages_le` bounds the number of such subgroups above a fixed image `L`
transitive on `I` by `|P|^(|I| + ⌊log₂ |L|⌋) + (|I| · |Aut S|)^|I|`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open WreathProduct MulAction

/-- A full transitive wreath subgroup remains transitive on the product of
the local quotient with the block set after applying the local quotient. -/
theorem wreath_compressed_image_pretransitive {P T Q I : Type} [Group P] [Group T] [Group Q]
    [MulAction Q I] [IsPretransitive Q I] (φ : P →* T) (hφ : Function.Surjective φ)
    (H : Subgroup (WreathProduct P Q I))
    (ht : Function.Surjective (fun u : H => u.val.right))
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers H.subtype) :
    ∀ a b : T × I, ∃ u : H.map (WreathProduct.map φ), u.val • a = b := by
  intro ⟨a,i⟩ ⟨b,j⟩
  obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q i j
  obtain ⟨g,hg⟩ := ht q
  change g.val.right = q at hg
  let π := WreathProduct.map (Q := Q) (I := I) φ
  let c := b*(φ (g.val.left j)*a)⁻¹
  obtain ⟨d,hd⟩ := hφ c
  obtain ⟨⟨k,hk⟩,he⟩ := hfull j d
  change k.val.right • j = j at hk
  change k.val.left j = d at he
  refine ⟨⟨π (k*g).val,⟨(k*g).val,(k*g).property,rfl⟩⟩,?_⟩
  have h₁ : (k*g).val.right • i = j := by
    change (k.val.right*g.val.right) • i = j
    rw [mul_smul,hg,hq,hk]
  have h₂ : k.val.right⁻¹ • j = j := inv_smul_eq_iff.mpr hk.symm
  apply Prod.ext
  · change φ ((k*g).val.left ((k*g).val.right • i))*a = b
    rw [h₁]
    change φ (k.val.left j*g.val.left (k.val.right⁻¹ • j))*a = b
    rw [h₂,he,map_mul,hd]
    dsimp only [c]
    group
  · exact h₁

/-- The total number of full transitive wreath groups over a fixed compressed
image is bounded by the sum of the section count and the simple kernel count. -/
theorem card_full_simple_wreath_preimages_le
    {P T Q I S : Type} [Group P] [Group T] [Group Q] [MulAction Q I] [IsPretransitive Q I]
    [Finite P] [Finite T] [Finite Q] [Finite I] [Group S] [Finite S] [IsSimpleGroup S]
    (φ : P →* T) (eK : φ.ker ≃* S) (hZ : IsCenterless S)
    (L : Subgroup (WreathProduct T Q I)) (i₀ : I)
    (htrans : ∀ i : I, ∃ z : L, z.val.right • i₀ = i) :
    Nat.card {H : Subgroup (WreathProduct P Q I) //
      H.map (WreathProduct.map φ) = L ∧ WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧
        Function.Surjective (fun u : H => u.val.right)} ≤
      Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card L)) +
        (Nat.card I * Nat.card (MulAut S))^Nat.card I := by
  classical
  let W := WreathProduct P Q I
  let π : W →* WreathProduct T Q I := WreathProduct.map φ
  let X := {H : Subgroup W // H.map π = L ∧ WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧
    Function.Surjective (fun u : H => u.val.right)}
  let trivialKernel (H : X) := subgroupKernelRestriction π H.val = ⊥
  let e := (wreath_base_kernel_equiv (Q := Q) (I := I) φ).trans
    (MulEquiv.piCongrRight (fun _ : I => eK))
  let f (H : {H : X // trivialKernel H}) :
      {H : Subgroup W // H.map π = L ∧ subgroupKernelRestriction π H = ⊥} :=
    ⟨H.val.val,H.val.property.1,H.property⟩
  let g (H : {H : X // ¬ trivialKernel H}) :
      {H : Subgroup W // H.map π = L ∧
        IsFullSubdirect ((subgroupKernelRestriction π H).map e.toMonoidHom)} :=
    ⟨H.val.val,H.val.property.1,
      wreath_sign_kernel_full_subdirect φ eK H.val.val H.val.property.2.2 H.val.property.2.1 H.property⟩
  have hf : Function.Injective f := by
    intro H H' he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext he')
  have hg : Function.Injective g := by
    intro H H' he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext he')
  change Nat.card X ≤ _
  rw [← Nat.card_congr (Equiv.sumCompl trivialKernel),Nat.card_sum]
  exact Nat.add_le_add
    ((Nat.card_le_card_of_injective f hf).trans (card_trivial_wreath_preimages_le φ L i₀ htrans))
    ((Nat.card_le_card_of_injective g hg).trans (card_full_subdirect_preimages_le hZ π e L))

end Erdos1162

/-- info: 'Erdos1162.card_full_simple_wreath_preimages_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_full_simple_wreath_preimages_le
