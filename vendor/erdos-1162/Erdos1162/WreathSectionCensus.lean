module

public import Erdos1162.CompressedSubgroupCensus
public import Erdos1162.RelativeWreathCensus
public import Erdos1162.TransitiveGeneration

/-!
# Counting sections of a compressed wreath subgroup

For `φ : P → T` and a subgroup `L` of `T ≀_I Q` whose top is transitive on `I`, a section of `L`
into `P ≀_I Q` over `φ` is determined by one transporter value per block and the base stabilizer
map, so there are at most `|P|^(|I| + ⌊log₂ |L|⌋)` of them (`card_wreath_sections_le`). The same
bound holds for the subgroups of `P ≀_I Q` mapping onto `L` with trivial compression kernel
(`card_trivial_wreath_preimages_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv MulAction WreathProduct

local instance {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q] : Finite (G →* Q) :=
  Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem hom_census_le_rank_power {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] :
    Nat.card (G →* Q) ≤ Nat.card Q ^ Group.rank G := by
  classical
  obtain ⟨S,hcard,hgen⟩ := Group.rank_spec G
  let restrict (f : G →* Q) (x : S) := f x
  have hi : Function.Injective restrict := fun _ _ h =>
    MonoidHom.eq_of_eqOn_dense hgen (fun x hx => congrFun h ⟨x,hx⟩)
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe,hcard] using
    Nat.card_le_card_of_injective restrict hi

/-- Every section over a transitive compressed subgroup is determined by
one transporter value per block and the original base stabilizer map. -/
theorem card_wreath_sections_le {P T Q I : Type} [Group P] [Group T] [Group Q]
    [MulAction Q I] [Finite P] [Finite T] [Finite Q] [Finite I]
    (φ : P →* T) (L : Subgroup (WreathProduct T Q I)) (i₀ : I)
    (htrans : ∀ i : I, ∃ z : L, z.val.right • i₀ = i) :
    Nat.card {f : L →* WreathProduct P Q I //
        (WreathProduct.map φ).comp f = L.subtype} ≤
      Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card L)) := by
  classical
  let W := WreathProduct P Q I
  let B := {f : L →* W // (WreathProduct.map φ).comp f = L.subtype}
  let : MulAction L I := MulAction.compHom I (rightHom.comp L.subtype)
  let H := stabilizer L i₀
  let t (i : I) : L := (htrans i).choose
  have ht (i : I) : t i • i₀ = i := (htrans i).choose_spec
  have hright (f : B) (z : L) : (f.val z).right = z.val.right :=
    congrArg (fun a : WreathProduct T Q I => a.right)
      (DFunLike.congr_fun f.property z)
  have hsmul (f : B) (z : L) (i : I) : (f.val z).right • i = z • i := by
    rw [hright]
    rfl
  let α (f : B) : H →* P := {
    toFun := fun z => (f.val z.val).left i₀
    map_one' := by simp
    map_mul' := fun x y => by
      have hx : x.val • i₀ = i₀ := mem_stabilizer_iff.mp x.property
      have hi : (f.val x.val).right⁻¹ • i₀ = i₀ := by
        rw [← hsmul f x.val i₀] at hx
        exact inv_smul_eq_iff.mpr hx.symm
      change (f.val (x.val*y.val)).left i₀ = _
      rw [map_mul,mul_left_apply,hi] }
  let τ (f : B) (i : I) := (f.val (t i)).left i
  let d (z : L) (i : I) : H :=
    ⟨(t (z • i))⁻¹*z*t i,mem_stabilizer_iff.mpr (by
      simp only [mul_smul,ht]
      exact inv_smul_eq_iff.mpr (ht _).symm)⟩
  have hcoord (f : B) (z : L) (i : I) :
      (f.val z).left (z • i) = τ f (z • i)*α f (d z i)*(τ f i)⁻¹ := by
    have hd : (d z i).val • i₀ = i₀ := mem_stabilizer_iff.mp (d z i).property
    have hzd : t (z • i)*(d z i).val*(t i)⁻¹ = z := by dsimp [d]; group
    have h₁ : (f.val (t (z • i))).right⁻¹ • (z • i) = i₀ := by
      exact inv_smul_eq_iff.mpr (by rw [hsmul,ht])
    have h₂ : (f.val (d z i).val).right⁻¹ • i₀ = i₀ := by
      rw [← hsmul f (d z i).val i₀] at hd
      exact inv_smul_eq_iff.mpr hd.symm
    have h₃ : (f.val (t i)).right • i₀ = i := by rw [hsmul,ht]
    calc
      _ = (f.val (t (z • i)*(d z i).val*(t i)⁻¹)).left (z • i) := by rw [hzd]
      _ = _ := by
        rw [map_mul,map_mul,map_inv,mul_left_apply,mul_left_apply,inv_left_apply,SemidirectProduct.mul_right]
        change (f.val (t (z • i))).left (z • i) *
            (f.val (d z i).val).left ((f.val (t (z • i))).right⁻¹ • (z • i)) *
            ((f.val (t i)).left ((f.val (t i)).right •
              (((f.val (t (z • i))).right*(f.val (d z i).val).right)⁻¹ • (z • i))))⁻¹ =
          (f.val (t (z • i))).left (z • i)*(f.val (d z i).val).left i₀*((f.val (t i)).left i)⁻¹
        rw [mul_inv_rev,mul_smul,h₁,h₂,h₃]
  let enc (f : B) := (τ f,α f)
  have hi : Function.Injective enc := by
    intro f g he
    have hτ : τ f = τ g := congrArg Prod.fst he
    have hα : α f = α g := congrArg Prod.snd he
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    apply WreathProduct.ext
    · intro y
      let i := z⁻¹ • y
      have hy : z • i = y := smul_inv_smul z y
      rw [← hy]
      rw [hcoord f z i,hcoord g z i,hτ,hα]
    · rw [hright,hright]
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [Nat.card_prod,Nat.card_fun]
  have hH := H.card_le_card_group
  have hr := (rank_le_natLog_card H).trans (Nat.log_mono_right hH)
  rw [pow_add]
  apply Nat.mul_le_mul_left
  exact hom_census_le_rank_power.trans (Nat.pow_le_pow_right Nat.card_pos hr)

/-- The subgroups with trivial compression kernel are sections over their
prescribed compressed image. -/
theorem card_trivial_wreath_preimages_le {P T Q I : Type} [Group P] [Group T] [Group Q]
    [MulAction Q I] [Finite P] [Finite T] [Finite Q] [Finite I]
    (φ : P →* T) (L : Subgroup (WreathProduct T Q I)) (i₀ : I)
    (htrans : ∀ i : I, ∃ z : L, z.val.right • i₀ = i) :
    Nat.card {H : Subgroup (WreathProduct P Q I) //
        H.map (WreathProduct.map φ) = L ∧ subgroupKernelRestriction (WreathProduct.map φ) H = ⊥} ≤
      Nat.card P ^ (Nat.card I + Nat.log 2 (Nat.card L)) := by
  classical
  let W := WreathProduct P Q I
  let π : W →* WreathProduct T Q I := WreathProduct.map φ
  let X := {H : Subgroup W // H.map π = L ∧ subgroupKernelRestriction π H = ⊥}
  let q (H : X) : H.val →* L :=
    (π.comp H.val.subtype).codRestrict L (fun a => by
      change π a.val ∈ L
      have ha : π a.val ∈ H.val.map π := ⟨a.val,a.property,rfl⟩
      exact (Iff.of_eq (congrArg (fun B => π a.val ∈ B) H.property.1)).mp ha)
  have hq (H : X) : Function.Bijective (q H) := by
    constructor
    · apply (q H).ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro x hx
      apply Subgroup.mem_bot.mpr
      have hx' : π x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
      let z : π.ker := ⟨x.val,hx'⟩
      have hz : z ∈ subgroupKernelRestriction π H.val := x.property
      rw [H.property.2] at hz
      have he : z = 1 := Subgroup.mem_bot.mp hz
      exact Subtype.ext (congrArg (fun k : π.ker => k.val) he)
    · intro y
      have hy : y.val ∈ H.val.map π := H.property.1.symm ▸ y.property
      obtain ⟨x,hx,he⟩ := hy
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let e (H : X) := MulEquiv.ofBijective (q H) (hq H)
  let f (H : X) : L →* W := H.val.subtype.comp (e H).symm.toMonoidHom
  have hf (H : X) : π.comp (f H) = L.subtype := by
    apply MonoidHom.ext
    intro y
    exact congrArg Subtype.val ((e H).apply_symm_apply y)
  have hrange (H : X) : (f H).range = H.val := by
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr (e H).symm.surjective,Subgroup.map_top,
      Subgroup.range_subtype]
  let code (H : X) : {f : L →* W // π.comp f = L.subtype} := ⟨f H,hf H⟩
  have hi : Function.Injective code := fun H H' he => Subtype.ext
    ((hrange H).symm.trans ((congrArg (fun y : {f : L →* W // π.comp f = L.subtype} => y.val.range) he).trans
      (hrange H')))
  exact (Nat.card_le_card_of_injective code hi).trans (card_wreath_sections_le φ L i₀ htrans)

end Erdos1162

/-- info: 'Erdos1162.card_trivial_wreath_preimages_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_trivial_wreath_preimages_le
