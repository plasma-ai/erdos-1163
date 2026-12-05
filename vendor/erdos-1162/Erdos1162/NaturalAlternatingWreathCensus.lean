module

public import Erdos1162.AlternatingSignMenuCensus
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Census of full wreath subgroups with natural alternating components

For a component `P ≤ S_r` containing `A_r` with `r ≥ 5` and a transitive top `Q ≤ S_s` with `s > 0`,
`card_natural_alternating_wreath_le_compressed_menu` bounds the subgroups of `P ≀ Q` that are
surjective on block stabilizers and onto `Q` by `2^(6rs(⌊log₂(rs)⌋+1)²)` times the number of
transitive subgroups of degree `t`, for some `s ≤ t ≤ 2s`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv Filter MulAction WreathProduct

/-- At fixed labelled component and top, the number of actual full wreath
subgroups is a transitive menu on at most two labels per block, with
subquadratic logarithmic overhead in the original degree. -/
theorem card_natural_alternating_wreath_le_compressed_menu {r s : ℕ} (hr : 5 ≤ r) (hs : 0 < s)
    (P : Subgroup (Perm (Fin r))) (Q : Subgroup (Perm (Fin s))) [IsPretransitive Q (Fin s)]
    (hP : alternatingGroup (Fin r) ≤ P) :
    ∃ t ∈ Finset.Icc s (2*s),
      Nat.card {H : Subgroup (WreathProduct P Q (Fin s)) //
        WreathProduct.SurjectiveOnBlockStabilizers H.subtype ∧ Function.Surjective (fun u : H => u.val.right)} ≤
        2^(6*(r*s)*(Nat.log 2 (r*s)+1)^2)*Nat.card (transitiveSubgroups t) := by
  classical
  let : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  let φ := naturalAlternatingSign P.subtype
  let M := (Perm.sign.comp P.subtype).range
  let S := alternatingGroup (Fin r)
  let V := WreathProduct M Q (Fin s)
  let t := Nat.card (M × Fin s)
  let : IsSimpleGroup S := alternatingGroup.isSimpleGroup (by simpa only [Nat.card_fin] using hr)
  have hZ : IsCenterless S := ⟨alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega)⟩
  have hM : Nat.card M ≤ 2 := naturalAlternatingSign_card_le_two P.subtype
  have hφ : Function.Surjective φ := MonoidHom.rangeRestrict_surjective _
  have hp : alternatingGroup (Fin r) ≤ P.subtype.range := by simpa only [Subgroup.range_subtype] using hP
  let k := naturalAlternatingSignKerEquiv P.subtype P.subtype_injective hp
  have ht : t = Nat.card M*s := by dsimp only [t]; rw [Nat.card_prod,Nat.card_fin]
  have htlo : s ≤ t := by
    rw [ht]
    exact Nat.le_mul_of_pos_left _ Nat.card_pos
  have hthi : t ≤ 2*s := by rw [ht]; exact Nat.mul_le_mul_right _ hM
  refine ⟨t,Finset.mem_Icc.mpr ⟨htlo,hthi⟩,?_⟩
  apply (card_full_simple_wreath_le_transitive_menu φ hφ k hZ).trans
  apply Nat.mul_le_mul_right
  let w := r*s
  let l := Nat.log 2 w+1
  have hw : 0 < w := Nat.mul_pos (by omega) hs
  have hl : 1 ≤ l := Nat.succ_pos _
  have hwl : w ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide) w).le
  have hrw : r ≤ w := Nat.le_mul_of_pos_right _ hs
  have hsw : s ≤ w := Nat.le_mul_of_pos_left _ (by omega)
  have hfac (m : ℕ) (hm : m ≤ w) : m.factorial ≤ 2^(l*m) := by
    rw [pow_mul]
    exact m.factorial_le_pow.trans (Nat.pow_le_pow_left (hm.trans hwl) _)
  have hP' : Nat.card P ≤ 2^(l*r) :=
    (show Nat.card P ≤ r.factorial by simpa only [Nat.card_perm,Nat.card_fin] using P.card_le_card_group).trans (hfac r hrw)
  have hQ' : Nat.card Q ≤ 2^(l*s) :=
    (show Nat.card Q ≤ s.factorial by simpa only [Nat.card_perm,Nat.card_fin] using Q.card_le_card_group).trans (hfac s hsw)
  have hV : Nat.card V ≤ 2^((l+1)*s) := by
    rw [WreathProduct.card,Nat.card_fin]
    calc
      _ ≤ 2^s*2^(l*s) := Nat.mul_le_mul (Nat.pow_le_pow_left hM _) hQ'
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hlog : Nat.log 2 (Nat.card V) ≤ (l+1)*s := by
    exact (Nat.log_mono_right hV).trans_eq (Nat.log_pow (by decide) _)
  have he₁ : l*r*(s+(l+1)*s) ≤ 5*w*l^2 := calc
    _ = (r*s)*(l*(l+2)) := by ring
    _ ≤ (r*s)*(5*l^2) := Nat.mul_le_mul_left _ (by
      nlinarith only [Nat.mul_le_mul_left l hl,Nat.zero_le (l*l)])
    _ = _ := by dsimp [w]; ring
  have h₁ : Nat.card P^(s+Nat.log 2 (Nat.card V)) ≤ 2^(5*w*l^2) := calc
    _ ≤ (2^(l*r))^(s+(l+1)*s) := (Nat.pow_le_pow_left hP' _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_left hlog _))
    _ = 2^(l*r*(s+(l+1)*s)) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he₁
  have hAut : Nat.card (MulAut S) ≤ 2^(4*l*r) := by
    apply (natural_alternating_automorphism_card_le hr).trans
    apply (Nat.pow_le_pow_left (hfac r hrw) _).trans_eq
    rw [← pow_mul]
    congr 1
    ring
  have h₂ : (s*Nat.card (MulAut S))^s ≤ 2^(5*w*l^2) := calc
    _ ≤ (2^l*2^(4*l*r))^s := Nat.pow_le_pow_left (Nat.mul_le_mul (hsw.trans hwl) hAut) _
    _ = 2^((l+4*l*r)*s) := by rw [← pow_add,← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have hmul := Nat.mul_le_mul_left l hl
      have hlr : l ≤ l*r := Nat.le_mul_of_pos_right _ (by omega)
      change (l+4*l*r)*s ≤ 5*(r*s)*l^2
      nlinarith only [Nat.mul_le_mul_right s hlr,Nat.mul_le_mul_right (r*s) hmul]
  have hthird : 1+5*w*l^2 ≤ 6*w*l^2 := by
    have hpos : 1 ≤ w*l^2 := Nat.succ_le_of_lt (Nat.mul_pos hw (by positivity))
    nlinarith only [hpos]
  change Nat.card P^(Nat.card (Fin s)+Nat.log 2 (Nat.card V)) +
    (Nat.card (Fin s)*Nat.card (MulAut S))^Nat.card (Fin s) ≤ 2^(6*w*l^2)
  rw [Nat.card_fin]
  calc
    _ ≤ 2^(5*w*l^2)+2^(5*w*l^2) := Nat.add_le_add h₁ h₂
    _ = 2^(1+5*w*l^2) := by rw [pow_add,pow_one,two_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hthird

end Erdos1162

/-- info: 'Erdos1162.card_natural_alternating_wreath_le_compressed_menu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_natural_alternating_wreath_le_compressed_menu
