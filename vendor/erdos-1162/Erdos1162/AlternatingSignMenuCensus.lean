module

public import Erdos1162.AlternatingSignFibreCensus
public import Erdos1162.TransitiveSubgroupCount
public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent

/-!
# Full simple wreath subgroups counted by transitive images

Suppose `Q` acts faithfully and transitively on a nonempty block set `I`, and `φ : P → T` is
surjective with centerless simple kernel `S`. `card_full_simple_wreath_le_transitive_menu` bounds
the number of subgroups of `P ≀ Q` surjecting onto `Q` and each block stabilizer component by the
number of transitive subgroups of degree `|T × I|` multiplied by
`|P|^(|I| + ⌊log₂ |T ≀ Q|⌋) + (|I| · |Aut S|)^|I|`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv MulAction WreathProduct
open scoped BigOperators

/-- At fixed local and top groups, full transitive wreath subgroups are
counted by their compressed transitive images and the uniform lift budget. -/
theorem card_full_simple_wreath_le_transitive_menu
    {P T Q I S : Type} [Group P] [Group T] [Group Q] [MulAction Q I] [IsPretransitive Q I]
    [FaithfulSMul Q I] [Finite P] [Finite T] [Finite Q] [Finite I] [Nonempty I]
    [Group S] [Finite S] [IsSimpleGroup S]
    (φ : P →* T) (hφ : Function.Surjective φ) (eK : φ.ker ≃* S) (hZ : IsCenterless S) :
    Nat.card {H : Subgroup (WreathProduct P Q I) //
      WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)} ≤
      (Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card (WreathProduct T Q I))) +
        (Nat.card I * Nat.card (MulAut S))^Nat.card I) *
          Nat.card (transitiveSubgroups (Nat.card (T × I))) := by
  classical
  let W := WreathProduct P Q I
  let V := WreathProduct T Q I
  let π : W →* V := WreathProduct.map φ
  let C := Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card V)) +
    (Nat.card I * Nat.card (MulAut S))^Nat.card I
  let X := {H : Subgroup W // WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧
    Function.Surjective (fun u : H => u.val.right)}
  let Menu := {L : Subgroup V // ∀ a b : T × I, ∃ u : L, u.val • a = b}
  let Rows (L : Menu) := {H : X // H.val.map π = L.val}
  let mark (H : X) : Σ L : Menu, Rows L :=
    ⟨⟨H.val.map π,wreath_compressed_image_pretransitive φ hφ H.val H.property.2 H.property.1⟩,
      H,rfl⟩
  have hmark : Function.Injective mark := fun _ _ h =>
    congrArg (fun a : Σ L : Menu, Rows L => a.2.val) h
  let e := Finite.equivFin (T × I)
  let ρ : V →* Perm (Fin (Nat.card (T × I))) :=
    e.permCongrHom.toMonoidHom.comp (WreathProduct.toPerm T Q I T)
  have hρ : Function.Injective ρ := e.permCongrHom.injective.comp
    WreathProduct.toPerm_injective
  let enc (L : Menu) : transitiveSubgroups (Nat.card (T × I)) :=
    ⟨L.val.map ρ,⟨fun a b => by
      obtain ⟨u,hu⟩ := L.property (e.symm a) (e.symm b)
      refine ⟨⟨ρ u.val,⟨u.val,u.property,rfl⟩⟩,?_⟩
      change e (u.val • e.symm a) = b
      rw [hu,Equiv.apply_symm_apply]⟩⟩
  have hmenu := Nat.card_le_card_of_injective enc
    (fun _ _ h => Subtype.ext (Subgroup.map_injective hρ (congrArg Subtype.val h)))
  have hrow (L : Menu) : Nat.card (Rows L) ≤ C := by
    let i₀ : I := Classical.choice inferInstance
    have htrans (i : I) : ∃ z : L.val, z.val.right • i₀ = i := by
      obtain ⟨z,hz⟩ := L.property (1,i₀) (1,i)
      exact ⟨z,congrArg Prod.snd hz⟩
    let f (H : Rows L) : {H : Subgroup W // H.map π = L.val ∧
        WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)} :=
      ⟨H.val.val,H.property,H.val.property⟩
    have hf : Function.Injective f := by
      intro H H' h
      have hval := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hval)
    apply (Nat.card_le_card_of_injective f hf).trans
    apply (card_full_simple_wreath_preimages_le φ eK hZ L.val i₀ htrans).trans
    exact Nat.add_le_add_right (Nat.pow_le_pow_right Nat.card_pos
      (Nat.add_le_add_left (Nat.log_mono_right L.val.card_le_card_group) _)) _
  change Nat.card X ≤ C * _
  apply (Nat.card_le_card_of_injective mark hmark).trans
  let : Fintype Menu := Fintype.ofFinite _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Menu, C := Finset.sum_le_sum fun L _ => hrow L
    _ = C * Nat.card Menu := by
      simp [← Nat.card_eq_fintype_card,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hmenu

end Erdos1162

/-- info: 'Erdos1162.card_full_simple_wreath_le_transitive_menu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_full_simple_wreath_le_transitive_menu
