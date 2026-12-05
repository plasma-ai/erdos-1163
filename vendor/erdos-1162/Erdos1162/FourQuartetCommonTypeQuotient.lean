module

public import Erdos1162.QuartetTranslationDual
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Six-letter quotient action in the common cubic case

For a transitive group `U` with four minimal blocks of four points whose cubic core has order three,
the top action on the four blocks and conjugation on the cubic core together give an injective
homomorphism into `S_6` from the quotient of `U ⧸ K` by the cubic core, where `K` is the quartet
translation kernel (`four_quartet_common_type_quotient_embedding`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem fin_three_sign_of_commuting_even
    (p q : Perm (Fin 3)) (h : q ≠ 1 ∧ Perm.sign q = 1 ∧ p*q=q*p) :
    Perm.sign p = 1 :=
  (show ∀ a : Perm (Fin 3) × Perm (Fin 3),
    a.2 ≠ 1 ∧ Perm.sign a.2 = 1 ∧ a.1*a.2=a.2*a.1 → Perm.sign a.1 = 1 from by decide)
    (p,q) h

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

set_option maxHeartbeats 500000 in
/-- In the common cubic case, the top action on four blocks and conjugation
on the cubic core together give a faithful quotient action on six letters. -/
theorem four_quartet_common_type_quotient_embedding
    (hs : Nat.card (blockSystem U B) = 4)
    (hN : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3) :
    ∃ F : ((U ⧸ quartetTranslationKernel U hB hsize) ⧸
      quartetCubicCore (quartetPairingWreath U hB hsize)
        (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) →* Perm (Fin 6),
      Function.Injective F := by
  classical
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let Q := inducedGroup U (blockSystem U B)
  let f := L.subtype
  let N := quartetCubicCore ρ f
  let top : R →* Q := wreathTopHom ρ
  let act : R →* MulAut N := MulAut.conjNormal
  let F := top.prod act
  change ∃ H : (R ⧸ N) →* Perm (Fin 6), Function.Injective H
  let : IsCyclic N := isCyclic_of_prime_card hN
  let : IsMulCommutative N := (inferInstance : IsCyclic N).isMulCommutative
  have hNne : N ≠ ⊥ := by
    intro h
    change Nat.card N = 3 at hN
    rw [h, Subgroup.card_bot] at hN
    omega
  have hker : N = F.ker := by
    apply le_antisymm
    · intro r hr
      apply MonoidHom.mem_ker.mpr
      apply Prod.ext
      · exact quartet_cubic_core_top ρ f ⟨r,hr⟩
      · apply MulEquiv.ext
        intro n
        change MulAut.conjNormal r n = n
        apply Subtype.ext
        have hrn : r * n.val = n.val * r := congrArg Subtype.val (mul_comm' (⟨r,hr⟩ : N) n)
        rw [MulAut.conjNormal_apply, hrn, mul_inv_cancel_right]
    · intro r hr
      have h := MonoidHom.mem_ker.mp hr
      have ht : (ρ r).right = 1 := congrArg Prod.fst h
      have ha : act r = 1 := congrArg Prod.snd h
      change ρ r ∈ (WreathProduct.map (Perm.sign.comp f)).ker
      apply mem_ker_map.mpr
      refine ⟨ht,fun i => ?_⟩
      let c := quartetCubicCoordinate ρ f i
      have hc := quartet_cubic_coordinate_card ρ f
        (quartetPairingWreath_injective U hB hsize) Subtype.val_injective
        (quartetPairingWreath_top_transitive U hB hsize) hNne i
      change Nat.card c.range = 3 at hc
      obtain ⟨n,hn⟩ : ∃ n : N, c n ≠ 1 := by
        by_contra! hh
        have hbot : c.range = ⊥ := by
          apply bot_unique
          rintro _ ⟨n,rfl⟩
          exact Subgroup.mem_bot.mpr (hh n)
        rw [hbot, Subgroup.card_bot] at hc
        omega
      have hq : f (c n) ≠ 1 := by
        intro hh
        apply hn
        exact Subtype.val_injective (hh.trans (map_one f).symm)
      have hsign : Perm.sign (f (c n)) = 1 :=
        MonoidHom.mem_ker.mp ((mem_ker_map_comp.mp n.property).2 i)
      have hcentral := quartetCubicCoordinate_conj ρ f r n i
      change quartetCubicCoordinate ρ f ((ρ r).right • i) (act r n) =
        (ρ r).left ((ρ r).right • i) * c n * ((ρ r).left ((ρ r).right • i))⁻¹ at hcentral
      simp only [ht, one_smul, ha, MulAut.one_apply] at hcentral
      change c n = (ρ r).left i * c n * ((ρ r).left i)⁻¹ at hcentral
      have hcomm : (ρ r).left i * c n = c n * (ρ r).left i := by
        have hm := congrArg (fun a : L => a * (ρ r).left i) hcentral
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using hm.symm
      apply MonoidHom.mem_ker.mpr
      change Perm.sign (f ((ρ r).left i)) = 1
      apply fin_three_sign_of_commuting_even _ (f (c n))
      exact ⟨hq,hsign,by simpa only [map_mul] using congrArg f hcomm⟩
  let H := QuotientGroup.lift N F hker.le
  have hH : Function.Injective H := (QuotientGroup.injective_lift_iff N F hker.le).mpr hker
  let actPerm := MulAction.toPermHom (MulAut N) (MulAut N)
  have hact : Function.Injective actPerm := by
    intro a b h
    have h' := Equiv.congr_fun h (1 : MulAut N)
    change a*1=b*1 at h'
    simpa only [mul_one] using h'
  let P := MonoidHom.prodMap Q.subtype actPerm
  have hP : Function.Injective P := by
    intro a b h
    exact Prod.ext (Subtype.val_injective (congrArg Prod.fst h)) (hact (congrArg Prod.snd h))
  have hc : Nat.card (MulAut N) = 2 := by
    rw [IsCyclic.card_mulAut, show Nat.card N = 3 from hN]
    decide
  let e : blockSystem U B ⊕ MulAut N ≃ Fin 6 := Finite.equivFinOfCardEq (by
    rw [Nat.card_sum, hs, hc])
  let J := e.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom (blockSystem U B) (MulAut N)).comp (P.comp H))
  exact ⟨J,e.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp (hP.comp hH))⟩

/-- info: 'Erdos1162.four_quartet_common_type_quotient_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_quartet_common_type_quotient_embedding

end Erdos1162
