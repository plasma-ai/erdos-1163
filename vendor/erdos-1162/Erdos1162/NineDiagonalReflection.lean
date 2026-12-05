module

public import Erdos1162.NineTripleTranslationKernel
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-!
# Reflecting ternary structure in diagonal nine-point actions

`reflecting_ternary_group_structure` shows that if a nontrivial abelian normal subgroup `W` of
exponent three and one coset `rW` cover `G`, with `r` inverting `W`, then `G` is centerless with
commutator subgroup `W`; `reflecting_ternary_image_structure` keeps this in images not killing `W`.
With the block projection `nineTripleBlockTop`, `nine_diagonal_reflection_retention` shows that in
the nontrivial diagonal signed case every quotient retaining part of the translation kernel has a
centerless top-kernel image whose commutator subgroup is the retained translations.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement Pointwise

namespace Erdos1162

private theorem eq_one_of_pow_three_eq_one_of_inv_eq {G : Type*} [Group G] {v : G}
    (hp : v^3 = 1) (he : v = v⁻¹) : v = 1 := by
  have h2 : v^2 = 1 := by
    rw [pow_two]
    exact (congrArg (·*v) he).trans (inv_mul_cancel v)
  rwa [pow_succ,h2,one_mul] at hp

private theorem conjugate_mul_right_of_commute {G : Type*} [Group G] (r v w : G)
    (h : v*w = w*v) : (r*v)*w*(r*v)⁻¹ = r*w*r⁻¹ := by
  calc
    _ = r*(v*w*v⁻¹)*r⁻¹ := by group
    _ = _ := by rw [h,mul_inv_cancel_right]

/-- A nontrivial abelian subgroup of exponent three, together with one
inverting coset, is the commutator subgroup of a centerless group. -/
theorem reflecting_ternary_group_structure {G : Type*} [Group G]
    (W : Subgroup G) [W.Normal] (hW : W ≠ ⊥) (hcomm : IsMulCommutative W)
    (hpow : ∀ v ∈ W, v^3 = 1) (r : G)
    (hcover : ∀ g : G, g ∈ W ∨ ∃ v ∈ W, g = r*v)
    (hinv : ∀ v ∈ W, r*v*r⁻¹ = v⁻¹) :
    Subgroup.center G = ⊥ ∧ commutator G = W := by
  have hmemcomm (v w : G) (hv : v ∈ W) (hw : w ∈ W) : v*w = w*v :=
    congrArg Subtype.val ((isMulCommutative_iff.mp hcomm) ⟨v,hv⟩ ⟨w,hw⟩)
  obtain ⟨w,hw⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hW
  constructor
  · apply le_bot_iff.mp
    intro g hg
    have hcenter := Subgroup.mem_center_iff.mp hg
    rcases hcover g with hgW | ⟨v,hv,rfl⟩
    · apply Subgroup.mem_bot.mpr
      have hgfix : r*g*r⁻¹ = g := (congrArg (·*r⁻¹) (hcenter r)).trans (mul_inv_cancel_right g r)
      exact eq_one_of_pow_three_eq_one_of_inv_eq (hpow g hgW) (hgfix.symm.trans (hinv g hgW))
    · exfalso
      apply hw
      apply Subtype.ext
      have hwfix : (r*v)*w.val*(r*v)⁻¹ = w.val :=
        (congrArg (·*(r*v)⁻¹) (hcenter w.val).symm).trans (mul_inv_cancel_right w.val (r*v))
      exact eq_one_of_pow_three_eq_one_of_inv_eq (hpow w.val w.property)
        (hwfix.symm.trans ((conjugate_mul_right_of_commute r v w.val (hmemcomm v w.val hv w.property)).trans
          (hinv w.val w.property)))
  · apply le_antisymm
    · let q := QuotientGroup.mk' W
      have hq (g : G) : q g = 1 ∨ q g = q r := by
        rcases hcover g with hg | ⟨v,hv,rfl⟩
        · exact Or.inl ((QuotientGroup.eq_one_iff g).mpr hg)
        · have hvq : q v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
          exact Or.inr (by rw [map_mul,hvq,mul_one])
      let : CommGroup (G ⧸ W) := { (inferInstance : Group (G ⧸ W)) with
        mul_comm := by
          intro x y
          obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective W x
          obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective W y
          change q a*q b = q b*q a
          rcases hq a with ha | ha <;> rcases hq b with hb | hb <;> simp only [ha,hb,one_mul,mul_one] }
      simpa only [q,QuotientGroup.ker_mk'] using Abelianization.commutator_subset_ker q
    · intro v hv
      have he : ⁅r,v⁆ = v := by
        change r*v*r⁻¹*v⁻¹ = v
        rw [hinv v hv]
        calc
          _ = v^3*(v⁻¹*v⁻¹) := by rw [hpow v hv,one_mul]
          _ = v := by group
      rw [← he,commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top r) (Subgroup.mem_top v)

/-- A surviving translation image retains the reflecting coset, its full
commutator subgroup, and trivial center in the image of the original top kernel. -/
theorem reflecting_ternary_image_structure {G H : Type*} [Group G] [Group H]
    (q : G →* H) (hq : Function.Surjective q) (K E : Subgroup G) [E.Normal] (hEK : E ≤ K)
    (hcomm : IsMulCommutative E) (hpow : ∀ v ∈ E, v^3 = 1) (r : G) (hr : r ∈ K)
    (hcover : ∀ g ∈ K, g ∈ E ∨ ∃ v ∈ E, g = r*v)
    (hinv : ∀ v ∈ E, r*v*r⁻¹ = v⁻¹) (hkeep : ¬ E ≤ q.ker) :
    let W := E.map q
    let Kₙ := K.map q
    W ≠ ⊥ ∧ IsMulCommutative W ∧ (∀ v ∈ W, v^3 = 1) ∧
      Subgroup.center Kₙ = ⊥ ∧ commutator Kₙ = W.subgroupOf Kₙ := by
  let W := E.map q
  let Kₙ := K.map q
  let V := W.subgroupOf Kₙ
  let s : Kₙ := ⟨q r,⟨r,hr,rfl⟩⟩
  let : W.Normal := Subgroup.Normal.map inferInstance q hq
  let : V.Normal := Subgroup.Normal.subgroupOf (inferInstance : W.Normal) Kₙ
  have hWK : W ≤ Kₙ := Subgroup.map_mono hEK
  have hW : W ≠ ⊥ := fun h => hkeep ((Subgroup.map_eq_bot_iff E).mp h)
  have hWcomm : IsMulCommutative W := isMulCommutative_iff.mpr fun x y => by
    obtain ⟨u,hu,huq⟩ := x.property
    obtain ⟨v,hv,hvq⟩ := y.property
    apply Subtype.ext
    change x.val*y.val = y.val*x.val
    rw [← huq,← hvq,← map_mul,← map_mul]
    exact congrArg q (congrArg Subtype.val ((isMulCommutative_iff.mp hcomm) ⟨u,hu⟩ ⟨v,hv⟩))
  have hWpow (v : H) (hv : v ∈ W) : v^3 = 1 := by
    obtain ⟨u,hu,rfl⟩ := hv
    rw [← map_pow,hpow u hu,map_one]
  have hV : V ≠ ⊥ := by
    intro hb
    apply hW
    apply le_bot_iff.mp
    intro x hx
    have hxm : (⟨x,hWK hx⟩ : Kₙ) ∈ V := hx
    rw [hb] at hxm
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hxm))
  have hVcomm : IsMulCommutative V := isMulCommutative_iff.mpr fun a b => by
    apply Subtype.ext
    apply Subtype.ext
    change a.val.val*b.val.val = b.val.val*a.val.val
    exact congrArg (fun x : W => x.val)
      ((isMulCommutative_iff.mp hWcomm) ⟨a.val.val,a.property⟩ ⟨b.val.val,b.property⟩)
  have hVpow (v : Kₙ) (hv : v ∈ V) : v^3 = 1 := Subtype.ext (hWpow v.val hv)
  have hVcover (x : Kₙ) : x ∈ V ∨ ∃ v ∈ V, x = s*v := by
    obtain ⟨a,ha,haq⟩ := x.property
    rcases hcover a ha with haE | ⟨v,hv,hav⟩
    · exact Or.inl ⟨a,haE,haq⟩
    · have hvm : q v ∈ W := ⟨v,hv,rfl⟩
      refine Or.inr ⟨⟨q v,hWK hvm⟩,hvm,Subtype.ext ?_⟩
      change x.val = q r*q v
      rw [← haq,hav,map_mul]
  have hVinv (v : Kₙ) (hv : v ∈ V) : s*v*s⁻¹ = v⁻¹ := by
    obtain ⟨u,hu,huq⟩ : ∃ u ∈ E, q u = v.val := hv
    apply Subtype.ext
    change q r*v.val*(q r)⁻¹ = v.val⁻¹
    rw [← huq,← map_inv,← map_mul,← map_mul,hinv u hu,map_inv]
  obtain ⟨hc,hd⟩ := reflecting_ternary_group_structure V hV hVcomm hVpow s hVcover hVinv
  exact ⟨hW,hWcomm,hWpow,hc,hd⟩

open WreathProduct

/-- An element fixing every block with local sign `-1` on every block inverts each element
of the ternary translation kernel. -/
private theorem ternary_kernel_conj_eq_inv_of_neg_signs {A D Q I : Type} [Group A] [Group D]
    [Group Q] [MulAction Q I] {ρ : A →* WreathProduct D Q I} (hρ : Function.Injective ρ)
    {σ : D →* ℤˣ} (e : σ.ker ≃* Multiplicative (ZMod 3))
    (he : ∀ d : D, ∀ k : σ.ker,
      (e (MulAut.conjNormal d k)).toAdd = quartetTernaryRepresentation (σ d) (e k).toAdd)
    {r : A} (htop : ((WreathProduct.map σ).comp ρ r).right = 1)
    (hneg : ∀ j, ((WreathProduct.map σ).comp ρ r).left j = -1)
    (v : A) (hv : v ∈ ((WreathProduct.map σ).comp ρ).ker) : r*v*r⁻¹ = v⁻¹ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ν := (WreathProduct.map σ).comp ρ
  let F := vectorKernelCoordinates ρ σ e
  let a : ν.ker := ⟨v,hv⟩
  have ha : MulAut.conjNormal r a = a⁻¹ := by
    apply vectorKernelCoordinates_injective ρ σ e hρ
    apply Multiplicative.toAdd.injective
    rw [map_inv]
    funext j
    have hj := congrFun (vectorKernelCoordinates_conj ρ σ e quartetTernaryRepresentation he r a) j
    rw [wreathCoordinateRepresentation_apply] at hj
    change (F (MulAut.conjNormal r a)).toAdd j =
      quartetTernaryRepresentation ((ν r).left j) ((F a).toAdd ((ν r).right⁻¹ • j)) at hj
    rw [hneg j,htop,inv_one,one_smul,quartetTernaryRepresentation_apply] at hj
    change (F (MulAut.conjNormal r a)).toAdd j = (-1 : ZMod 3)*(F a).toAdd j at hj
    change (F (MulAut.conjNormal r a)).toAdd j = -(F a).toAdd j
    simpa only [neg_one_mul] using hj
  exact congrArg Subtype.val ha

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

/-- The original three-block projection before removing translations. -/
noncomputable abbrev nineTripleBlockTop := wreathTopHom (tripleBlockWreath U hB hsize)

/-- Retaining any nontrivial part of the actual translations leaves a
centerless top-kernel image with exactly those translations as its commutator. -/
theorem nine_diagonal_reflection_retention
    (hdiag : ∀ g : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize g).right = 1 →
        ∀ i j : blockSystem U B, (tripleBlockSignWreath U hB hsize g).left i = (tripleBlockSignWreath U hB hsize g).left j)
    (hreflection : ∃ g : U ⧸ nineTripleTranslationKernel U hB hsize,
      (tripleBlockSignWreath U hB hsize g).right = 1 ∧
        ∃ i : blockSystem U B, (tripleBlockSignWreath U hB hsize g).left i ≠ 1)
    (N : Subgroup U) [N.Normal] (hkeep : ¬ nineTripleTranslationKernel U hB hsize ≤ N) :
    let q := QuotientGroup.mk' N
    let W := (nineTripleTranslationKernel U hB hsize).map q
    let Kₙ := (nineTripleBlockTop U hB hsize).ker.map q
    W ≠ ⊥ ∧ IsMulCommutative W ∧ (∀ v ∈ W, v^3 = 1) ∧
      Subgroup.center Kₙ = ⊥ ∧ commutator Kₙ = W.subgroupOf Kₙ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let E := nineTripleTranslationKernel U hB hsize
  let K := (nineTripleBlockTop U hB hsize).ker
  let ν := (WreathProduct.map σ).comp ρ
  let e := quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize)
  let F := vectorKernelCoordinates ρ σ e
  have hF := vectorKernelCoordinates_injective ρ σ e (tripleBlockWreath_injective U hB hsize)
  have hEK : E ≤ K := fun a ha => (mem_ker_map_comp.mp ha).1
  have htop (a : U) (ha : a ∈ K) : (ν a).right = 1 := ha
  have hdiag' (a : U) (ha : a ∈ K) : ∀ i j : blockSystem U B, (ν a).left i = (ν a).left j :=
    hdiag (QuotientGroup.mk' E a) (htop a ha)
  have hcomm : IsMulCommutative E := isMulCommutative_iff.mpr fun a b => hF (by rw [map_mul,map_mul,mul_comm])
  have hpow (v : U) (hv : v ∈ E) : v^3 = 1 := by
    let a : E := ⟨v,hv⟩
    have ha : a^3 = 1 := by
      apply hF
      apply Multiplicative.toAdd.injective
      rw [map_pow,map_one]
      change 3 • (F a).toAdd = 0
      exact ZModModule.char_nsmul_eq_zero 3 _
    exact congrArg Subtype.val ha
  obtain ⟨g,hg,i,hi⟩ := hreflection
  obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective E g
  have hr : r ∈ K := hg
  have hrneg (j : blockSystem U B) : (ν r).left j = -1 :=
    (hdiag' r hr j i).trans ((Int.units_eq_one_or _).resolve_left hi)
  have hcover (a : U) (ha : a ∈ K) : a ∈ E ∨ ∃ v ∈ E, a = r*v := by
    rcases Int.units_eq_one_or ((ν a).left i) with hp | hn
    · apply Or.inl
      show a ∈ ν.ker
      apply MonoidHom.mem_ker.mpr
      apply SemidirectProduct.ext
      · funext j
        exact (hdiag' a ha j i).trans hp
      · exact htop a ha
    · have he : ν a = ν r := by
        apply SemidirectProduct.ext
        · funext j
          exact (hdiag' a ha j i).trans (hn.trans (hrneg j).symm)
        · rw [htop a ha,htop r hr]
      refine Or.inr ⟨r⁻¹*a,?_,by group⟩
      show r⁻¹*a ∈ ν.ker
      apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,he,inv_mul_cancel]
  have hinv (v : U) (hv : v ∈ E) : r*v*r⁻¹ = v⁻¹ :=
    ternary_kernel_conj_eq_inv_of_neg_signs (tripleBlockWreath_injective U hB hsize) e
      (quartetTernaryKernelEquiv_conj L (tripleBlockComponent_three_dvd U hB hsize)) (htop r hr)
      hrneg v hv
  exact reflecting_ternary_image_structure (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    K E hEK hcomm hpow r hr hcover hinv (by simpa only [QuotientGroup.ker_mk'] using hkeep)

/-- info: 'Erdos1162.nine_diagonal_reflection_retention' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_diagonal_reflection_retention

end Erdos1162
