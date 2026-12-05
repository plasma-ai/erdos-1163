module

public import Erdos1162.NaturalFourDerivedKernel
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# No nonabelian simple group of order dividing 8 · 3^b

For every natural `b`, the order of a finite nonabelian simple group cannot divide `8 · 3^b`
(`nonabelianSimple_not_card_dvd_eight_mul_three_pow`). Under the divisibility assumption, the number
of Sylow `3`-subgroups is one or four. In the four-subgroup case, simplicity makes the conjugation
action faithful, embedding the group in the solvable group `S_4`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem simple_p_group_commutative {p : ℕ} [Fact p.Prime]
    {S : Type*} [Group S] [Finite S] [IsSimpleGroup S] (hS : IsPGroup p S) :
    IsMulCommutative S := by
  have hc := hS.isSimpleGroup_iff_card_eq.mp (inferInstance : IsSimpleGroup S)
  exact (isCyclic_of_prime_card hc).isMulCommutative

private theorem symmetric_four_solvable_for_sylow : Group.IsSolvable (Perm (Fin 4)) := by
  have e := (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv
  have hc : IsMulCommutative quartetPairingOnFour.ker := IsMulCommutative.of_comm (fun x y =>
    e.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨⟨3,?_⟩⟩
  rw [derivedSeries_succ,symmetric_four_secondDerived_eq_pairing_ker]
  exact Subgroup.commutator_self_eq_bot_iff.mpr hc

/-- A finite nonabelian simple group whose odd part is a power of three
has order indivisible into eight times that power. -/
theorem nonabelianSimple_not_card_dvd_eight_mul_three_pow {S : Type*}
    [Group S] [Finite S] [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) (b : ℕ) :
    ¬ Nat.card S ∣ 8 * 3^b := by
  intro hd
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 S) := inferInstance
  have hcard : Nat.card (Sylow 3 S) ∣ 8 := by
    have h := (P.card_dvd_index.trans ((P : Subgroup S).index_dvd_card)).trans hd
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr
      (not_dvd_card_sylow 3 S)).symm.pow_right b).dvd_of_dvd_mul_right h
  have hcases : Nat.card (Sylow 3 S) = 1 ∨ Nat.card (Sylow 3 S) = 4 := by
    let i : Fin 9 := ⟨Nat.card (Sylow 3 S),Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hcard)⟩
    have ht : ∀ i : Fin 9, i.val ∣ 8 → i.val % 3 = 1 → i.val = 1 ∨ i.val = 4 := by decide
    exact ht i hcard (card_sylow_modEq_one 3 S)
  rcases hcases with h₁ | h₄
  · let : Subsingleton (Sylow 3 S) := (Nat.card_eq_one_iff_unique.mp h₁).1
    let : (P : Subgroup S).Normal := P.normal_of_subsingleton
    rcases Subgroup.Normal.eq_bot_or_eq_top (P : Subgroup S) with hP | hP
    · have hnot : ¬ 3 ∣ Nat.card S := by
        have h := P.not_dvd_index
        change ¬ 3 ∣ (P : Subgroup S).index at h
        rwa [hP,Subgroup.index_bot] at h
      have h₈ : Nat.card S ∣ 8 :=
        ((Nat.prime_three.coprime_iff_not_dvd.mpr hnot).symm.pow_right b).dvd_of_dvd_mul_right hd
      exact hnc (simple_p_group_commutative (IsPGroup.of_card_dvd_pow (p := 2) (n := 3) h₈))
    · have htop : IsPGroup 3 (⊤ : Subgroup S) := hP ▸ P.isPGroup'
      exact hnc (simple_p_group_commutative (htop.of_equiv Subgroup.topEquiv))
  · let e : Sylow 3 S ≃ Fin 4 := Finite.equivFinOfCardEq h₄
    let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom S (Sylow 3 S))
    have hker : f.ker ≠ ⊤ := by
      intro htop
      obtain ⟨g,hg⟩ := exists_smul_eq S (e.symm 0) (e.symm 1)
      have h : f g = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top g)
      have h' := Equiv.congr_fun h (0 : Fin 4)
      change e (g • e.symm 0) = 0 at h'
      rw [hg,e.apply_symm_apply] at h'
      exact (by decide : (1 : Fin 4) ≠ 0) h'
    have hb : f.ker = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top f.ker).resolve_right hker
    let : Group.IsSolvable (Perm (Fin 4)) := symmetric_four_solvable_for_sylow
    have hsolv : Group.IsSolvable S :=
      Group.isSolvable_of_isSolvable_injective ((MonoidHom.ker_eq_bot_iff f).mp hb)
    exact hnc (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv))

/-- info: 'Erdos1162.nonabelianSimple_not_card_dvd_eight_mul_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonabelianSimple_not_card_dvd_eight_mul_three_pow

end Erdos1162
