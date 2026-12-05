module

public import Erdos1162.LabelledBlockWreathChart
public import Erdos1162.SymmetricBlocks
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Wreath charts for six points in two triples

A transitive six-point action with a minimal triple block and two blocks admits a
`TwoTripleWreathChart`, a faithful wreath embedding realizing the block exchange
(`IsMinimalBlock.twoTripleWreathChart`). In any such chart the signed image has order at most eight
and acts faithfully on four labels, while the rotation kernel is abelian, has exponent dividing
three, contains every fourth power and admits a separating ternary character. For transitive `U` the
kernel has order three or nine (`rotations_card`), and in order nine it contains its centralizer.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

/-- The wreath group on two triples. The top still acts on the actual two blocks. -/
abbrev TwoTripleWreath := WreathProduct (Perm (Fin 3)) (Perm (Fin 2)) (Fin 2)

/-- The corresponding signed wreath group. -/
abbrev TwoTripleSignedWreath := WreathProduct ℤˣ (Perm (Fin 2)) (Fin 2)

/-- A chart records the original six-point action in the wreath coordinates. -/
structure TwoTripleWreathChart (U : Subgroup (Perm (Fin 6))) where
  ρ : U →* TwoTripleWreath
  injective : Function.Injective ρ
  swap_realized : ∃ g : U, (ρ g).right = Equiv.swap 0 1
  points : Fin 6 ≃ Fin 3 × Fin 2
  equivariant : ∀ g : U, ∀ x : Fin 6, points (g • x) = ρ g • points x

/-- Include the local and top subgroups into the full two-triple wreath. -/
def twoTripleSubgroupWreathInclusion (R : Subgroup (Perm (Fin 3)))
    (Q : Subgroup (Perm (Fin 2))) :
    WreathProduct R Q (Fin 2) →* TwoTripleWreath where
  toFun w := ⟨fun i => (w.left i).val,w.right.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem twoTripleSubgroupWreathInclusion_injective
    (R : Subgroup (Perm (Fin 3))) (Q : Subgroup (Perm (Fin 2))) :
    Function.Injective (twoTripleSubgroupWreathInclusion R Q) := by
  intro a b h
  apply SemidirectProduct.ext
  · funext i
    exact Subtype.ext (congrArg (fun w : TwoTripleWreath => w.left i) h)
  · exact Subtype.ext (congrArg (fun w : TwoTripleWreath => w.right) h)

theorem twoTripleTop_eq_one_or_swap :
    ∀ p : Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide

/-- A minimal block of size three with two block points supplies a faithful
wreath chart with the block swap realized by the original group. -/
noncomputable def IsMinimalBlock.twoTripleWreathChart
    {U : Subgroup (Perm (Fin 6))} [IsPretransitive U (Fin 6)]
    {x : Fin 6} {B : Set (Fin 6)} (hB : IsMinimalBlock U x B)
    (hf : Nat.card B = 3) (ht : Nat.card (blockSystem U B) = 2) :
    TwoTripleWreathChart U := by
  let S := hB.canonicalLabelling
  let t : Transversal U S.baseLabel := Classical.arbitrary _
  let eF := Finite.equivFinOfCardEq hf
  let eI := Finite.equivFinOfCardEq ht
  let eD := numberedGroupEquiv (inducedGroup (stabilizer U B) B) eF
  let eQ := numberedGroupEquiv (inducedGroup U (blockSystem U B)) eI
  have hF (d : inducedGroup (stabilizer U B) B) (y : B) : eF (d • y) = eD d • eF y :=
    (toNumberedGroup_smul d y).symm
  have hQ (q : inducedGroup U (blockSystem U B)) (i : blockSystem U B) :
      eI (q • i) = eQ q • eI i :=
    (toNumberedGroup_smul q i).symm
  let b := S.imprimitiveEmbedding t
  let r := WreathProduct.relabelEquiv eD eQ eI hQ
  let ι := twoTripleSubgroupWreathInclusion
    (numberedGroup (inducedGroup (stabilizer U B) B) eF)
    (numberedGroup (inducedGroup U (blockSystem U B)) eI)
  let ρ := ι.comp (r.toMonoidHom.comp b)
  let e := S.pointEquiv t
  refine ⟨ρ,(twoTripleSubgroupWreathInclusion_injective _ _).comp
      (r.injective.comp (S.imprimitiveEmbedding_injective t)),
    ?_,e.symm.trans (Equiv.prodCongr eF eI),?_⟩
  · obtain ⟨g,hg⟩ := exists_smul_eq U (eI.symm 0) (eI.symm 1)
    have hmove : (ρ g).right 0 = 1 := by
      have h := hQ (toInducedGroup U (blockSystem U B) g) (eI.symm 0)
      rw [eI.apply_symm_apply] at h
      change eI (g • eI.symm 0) = (ρ g).right 0 at h
      rw [hg,eI.apply_symm_apply] at h
      exact h.symm
    refine ⟨g,(twoTripleTop_eq_one_or_swap _).resolve_left ?_⟩
    intro he
    rw [he] at hmove
    exact (by decide : (0 : Fin 2) ≠ 1) hmove
  · intro g y
    have h : e.symm (g • y) = b g • e.symm y := by
      apply e.injective
      rw [e.apply_symm_apply, S.pointEquiv_imprimitiveEmbedding_smul,e.apply_symm_apply]
    change Equiv.prodCongr eF eI (e.symm (g • y)) =
      ι (r (b g)) • Equiv.prodCongr eF eI (e.symm y)
    rw [h]
    exact WreathProduct.prodCongr_smul_relabelEquiv eD eQ eI hQ eF hF _ _

namespace TwoTripleWreathChart

variable {U : Subgroup (Perm (Fin 6))} (B : TwoTripleWreathChart U)

/-- Discard the cubic rotation in each local symmetric action. -/
def signed : U →* TwoTripleSignedWreath :=
  (WreathProduct.map Equiv.Perm.sign).comp B.ρ

/-- The normal subgroup of independent or linked ternary rotations. -/
abbrev rotations : Subgroup U := B.signed.ker

instance : B.rotations.Normal := MonoidHom.normal_ker _

/-- Both ternary coordinates of an actual rotation. -/
def rotationCoordinates : B.rotations →* (Fin 2 → (Equiv.Perm.sign (α := Fin 3)).ker) :=
  MonoidHom.pi (WreathProduct.kernelCoordinate B.ρ Equiv.Perm.sign)

theorem rotationCoordinates_injective : Function.Injective B.rotationCoordinates :=
  WreathProduct.pi_kernelCoordinate_injective B.injective Equiv.Perm.sign

theorem rotations_top_eq_one (a : B.rotations) : (B.ρ a.val).right = 1 :=
  (WreathProduct.mem_ker_map_comp.mp a.property).1

private theorem card_ternary_sign_kernel :
    Nat.card (Equiv.Perm.sign (α := Fin 3)).ker = 3 := by
  have h := Subgroup.card_ker_mul_card_of_surjective
    (Equiv.Perm.sign_surjective (Fin 3))
  rw [Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,Nat.card_perm,Nat.card_fin] at h
  change Nat.card (Equiv.Perm.sign (α := Fin 3)).ker * 2 = 6 at h
  omega

theorem card_twoTripleSignedWreath : Nat.card TwoTripleSignedWreath = 8 := by
  let e : TwoTripleSignedWreath ≃ ((Fin 2 → ℤˣ) × Perm (Fin 2)) :=
    ⟨fun w => (w.left,w.right),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_perm,Nat.card_fin,
    Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int]
  decide

/-- The signed quotient acts faithfully on two binary pairs. -/
noncomputable def twoTripleSignedPermutation : TwoTripleSignedWreath →* Perm (Fin 4) :=
  let e : ℤˣ × Fin 2 ≃ Fin 4 := Finite.equivFinOfCardEq
    (by rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,Nat.card_fin])
  e.permCongrHom.toMonoidHom.comp
    (WreathProduct.toPerm ℤˣ (Perm (Fin 2)) (Fin 2) ℤˣ)

theorem twoTripleSignedPermutation_injective : Function.Injective twoTripleSignedPermutation :=
  (Finite.equivFinOfCardEq
    (by rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,Nat.card_fin] :
      Nat.card (ℤˣ × Fin 2) = 4)).permCongrHom.injective.comp
    WreathProduct.toPerm_injective

theorem signed_range_card_le_eight : Nat.card B.signed.range ≤ 8 := by
  rw [← card_twoTripleSignedWreath]
  exact B.signed.range.card_le_card_group

/-- The actual signed range retains the four-label faithful action. -/
noncomputable def signedRangePermutation : B.signed.range →* Perm (Fin 4) :=
  twoTripleSignedPermutation.comp B.signed.range.subtype

theorem signedRangePermutation_injective : Function.Injective B.signedRangePermutation :=
  twoTripleSignedPermutation_injective.comp Subtype.val_injective

theorem rotations_card [IsPretransitive U (Fin 6)] :
    Nat.card B.rotations = 3 ∨ Nat.card B.rotations = 9 := by
  let C := B.rotationCoordinates
  have hc := C.range.card_subgroup_dvd_card
  rw [← Nat.card_congr (MonoidHom.ofInjective B.rotationCoordinates_injective).toEquiv,
    Nat.card_fun,Nat.card_fin,card_ternary_sign_kernel] at hc
  have hR := B.signed.range.card_subgroup_dvd_card
  rw [card_twoTripleSignedWreath] at hR
  have hU := (MulAction.stabilizer U (0 : Fin 6)).index_dvd_card
  rw [MulAction.index_stabilizer_of_transitive,Nat.card_fin,← Subgroup.card_ker_mul_card_range B.signed] at hU
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hc
  interval_cases j
  · simp only [pow_zero] at he
    rw [he,one_mul] at hU
    exact ((by decide : ¬ 6 ∣ 8) (hU.trans hR)).elim
  · left
    exact he
  · right
    exact he

theorem rotations_exp_three (a : B.rotations) : a ^ 3 = 1 := by
  apply B.rotationCoordinates_injective
  rw [map_pow,map_one]
  funext i
  change B.rotationCoordinates a i ^ 3 = 1
  simpa only [card_ternary_sign_kernel] using (pow_card_eq_one' (x := B.rotationCoordinates a i))

theorem twoTripleSignedWreath_pow_four (q : TwoTripleSignedWreath) : q ^ 4 = 1 := by
  have hright : (q*q).right = 1 := by
    rw [SemidirectProduct.mul_right]
    have h := pow_card_eq_one' (x := q.right)
    rw [Nat.card_perm,Nat.card_fin,show (2 : ℕ).factorial = 2 by decide,pow_two] at h
    exact h
  have hsq : (q*q)*(q*q) = 1 := by
    apply SemidirectProduct.ext
    · funext i
      rw [WreathProduct.mul_left_apply,hright,inv_one,one_smul,WreathProduct.one_left_apply]
      have h := pow_card_eq_one' (x := (q*q).left i)
      rw [Nat.card_eq_fintype_card,Fintype.card_units_int,pow_two] at h
      exact h
    · rw [SemidirectProduct.mul_right,hright,mul_one,SemidirectProduct.one_right]
  simpa only [show (4:ℕ) = 2*2 by decide,pow_mul,pow_two] using hsq

theorem fourth_power_mem_rotations (g : U) : g ^ 4 ∈ B.rotations := by
  rw [MonoidHom.mem_ker,map_pow]
  exact twoTripleSignedWreath_pow_four _

theorem signed_range_pow_four (q : B.signed.range) : q ^ 4 = 1 :=
  Subtype.ext (twoTripleSignedWreath_pow_four q.val)

theorem rotations_mul_comm (a b : B.rotations) : a*b=b*a := by
  let : IsCyclic (Equiv.Perm.sign (α := Fin 3)).ker := isCyclic_of_prime_card card_ternary_sign_kernel
  apply B.rotationCoordinates_injective
  rw [map_mul,map_mul]
  funext i
  exact mul_comm' _ _

/-- In the order-nine case the two actual rotation coordinates are independent. -/
theorem rotationCoordinates_surjective (h9 : Nat.card B.rotations = 9) :
    Function.Surjective B.rotationCoordinates := by
  classical
  let : Fintype B.rotations := Fintype.ofFinite _
  let : Fintype (Equiv.Perm.sign (α := Fin 3)).ker := Fintype.ofFinite _
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨B.rotationCoordinates_injective,by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_fun,Nat.card_fin,card_ternary_sign_kernel,h9]; decide⟩).2

/-- Conjugation acts by the physical block permutation and the local
conjugation at the destination block. -/
theorem rotationCoordinates_conj_val (g : U) (a : B.rotations) (i : Fin 2) :
    (B.rotationCoordinates (MulAut.conjNormal g a) i).val =
      (B.ρ g).left i * (B.rotationCoordinates a ((B.ρ g).right⁻¹ • i)).val *
        ((B.ρ g).left i)⁻¹ := by
  change (B.ρ (g * a.val * g⁻¹)).left i = _
  simp only [map_mul,map_inv,WreathProduct.mul_left_apply,WreathProduct.inv_left_apply,
    SemidirectProduct.mul_right,rotations_top_eq_one,mul_one,smul_inv_smul]
  rfl

private theorem sign_of_commuting_rotation (p q : Perm (Fin 3))
    (h : q ≠ 1 ∧ Equiv.Perm.sign q = 1 ∧ p*q=q*p) : Equiv.Perm.sign p = 1 :=
  (show ∀ a : Perm (Fin 3) × Perm (Fin 3),
    a.2 ≠ 1 ∧ Equiv.Perm.sign a.2 = 1 ∧ a.1*a.2=a.2*a.1 → Equiv.Perm.sign a.1 = 1 from by decide)
    (p,q) h

theorem centralizer_rotations_le (h9 : Nat.card B.rotations = 9) :
    Subgroup.centralizer (B.rotations : Set U) ≤ B.rotations := by
  classical
  let : Nontrivial (Equiv.Perm.sign (α := Fin 3)).ker :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_ternary_sign_kernel]; decide)
  intro g hg
  have hconj (a : B.rotations) : MulAut.conjNormal g a = a := by
    apply Subtype.ext
    change g * a.val * g⁻¹ = a.val
    rw [← Subgroup.mem_centralizer_iff.mp hg a.val a.property, mul_assoc, mul_inv_cancel, mul_one]
  have hright : (B.ρ g).right = 1 := by
    rcases twoTripleTop_eq_one_or_swap (B.ρ g).right with h | hs
    · exact h
    · obtain ⟨z,hz⟩ := exists_ne (1 : (Equiv.Perm.sign (α := Fin 3)).ker)
      let v : Fin 2 → (Equiv.Perm.sign (α := Fin 3)).ker := fun i => if i = 0 then 1 else z
      obtain ⟨a,ha⟩ := B.rotationCoordinates_surjective h9 v
      have h := B.rotationCoordinates_conj_val g a 0
      rw [hconj a,ha,hs] at h
      have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ • (0 : Fin 2) = 1 := by decide
      rw [hswap] at h
      have hzero : v 0 = 1 := by simp [v]
      have hone : v 1 = z := by simp [v]
      rw [hzero,hone] at h
      have hz1 : z.val = 1 := by
        have he := congrArg (fun x => ((B.ρ g).left 0)⁻¹ * x * (B.ρ g).left 0) h.symm
        simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using he
      exact (hz (Subtype.ext hz1)).elim
  apply WreathProduct.mem_ker_map_comp.mpr
  refine ⟨hright,fun i => ?_⟩
  obtain ⟨z,hz⟩ := exists_ne (1 : (Equiv.Perm.sign (α := Fin 3)).ker)
  obtain ⟨a,ha⟩ := B.rotationCoordinates_surjective h9 (fun _ => z)
  have h := B.rotationCoordinates_conj_val g a i
  rw [hconj a,ha,hright] at h
  change z.val = (B.ρ g).left i * z.val * ((B.ρ g).left i)⁻¹ at h
  have hc : (B.ρ g).left i * z.val = z.val * (B.ρ g).left i := by
    have he := congrArg (fun x => x * (B.ρ g).left i) h.symm
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using he
  exact sign_of_commuting_rotation _ _ ⟨fun he => hz (Subtype.ext he),z.property,hc⟩

/-- The first coordinate gives one ternary character whose conjugates
separate every actual rotation. -/
theorem exists_separating_rotation_character :
    ∃ χ : B.rotations →* Multiplicative (ZMod 3),
      ∀ a : B.rotations, (∀ g : U, χ (MulAut.conjNormal g a) = 1) → a = 1 := by
  let K := (Equiv.Perm.sign (α := Fin 3)).ker
  have hC : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : K ≃* Multiplicative (ZMod 3) := mulEquivOfPrimeCardEq card_ternary_sign_kernel hC
  let χ := e.toMonoidHom.comp (WreathProduct.kernelCoordinate B.ρ Equiv.Perm.sign 0)
  refine ⟨χ,fun a ha => B.rotationCoordinates_injective ?_⟩
  rw [map_one]
  funext i
  fin_cases i
  · change B.rotationCoordinates a 0 = 1
    have hc := ha (1 : U)
    have hinv : MulAut.conjNormal (1 : U) a = a := by rw [map_one,MulAut.one_apply]
    rw [hinv] at hc
    exact e.injective (hc.trans e.map_one.symm)
  · change B.rotationCoordinates a 1 = 1
    obtain ⟨g,hg⟩ := B.swap_realized
    have h := B.rotationCoordinates_conj_val g a 0
    rw [hg] at h
    have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ • (0 : Fin 2) = 1 := by decide
    rw [hswap] at h
    have hk : B.rotationCoordinates (MulAut.conjNormal g a) 0 = 1 := by
      apply e.injective
      rw [map_one]
      exact ha g
    rw [hk,Subgroup.coe_one] at h
    have hp := congrArg (fun x => ((B.ρ g).left 0)⁻¹ * x * (B.ρ g).left 0) h.symm
    apply Subtype.ext
    simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using hp

end TwoTripleWreathChart
end Erdos1162

/-- info: 'Erdos1162.IsMinimalBlock.twoTripleWreathChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.IsMinimalBlock.twoTripleWreathChart

/-- info: 'Erdos1162.TwoTripleWreathChart.rotations_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TwoTripleWreathChart.rotations_card

/-- info: 'Erdos1162.TwoTripleWreathChart.centralizer_rotations_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TwoTripleWreathChart.centralizer_rotations_le

/-- info: 'Erdos1162.TwoTripleWreathChart.exists_separating_rotation_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TwoTripleWreathChart.exists_separating_rotation_character
