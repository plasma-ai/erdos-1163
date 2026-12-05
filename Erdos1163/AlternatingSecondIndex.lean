module

public import Erdos1163.AlternatingIndex
public import Mathlib.Order.Filter.AtTopBot.Defs
import Erdos1162.MinimalBlock
import Erdos1162.NumberedGroup
import Erdos1162.PrimitiveOrderDichotomy
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Tactic.Ring

/-!
# Small-index subgroups of large alternating groups

For all sufficiently large `m`, every proper subgroup `H` of `A_m` with `8 * [A_m : H] < m^2` is a
point stabilizer (`eventually_alternating_small_index_stabilizer`). The proof uses indices of set
stabilizers in the intransitive case, the symmetric block stabilizer order `r! * (b!)^r` for `r`
blocks of size `b` in the imprimitive case, and the eventual bound `|H| ≤ 2^m` in the primitive
case.
-/

@[expose] public section

namespace Erdos1163

open Equiv Filter MulAction Erdos1162
open scoped Pointwise

private theorem choose_two_le_choose_middle {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m / 2) :
    m.choose 2 ≤ m.choose k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ n => simpa only [Nat.choose_one_right, Nat.add_sub_cancel, mul_comm] using
      (Nat.add_one_mul_choose_eq n 1).symm

private theorem alternating_set_stabilizer_index {m : ℕ} (S : Finset (Fin m))
    (hS : S.card ≤ m - 2) :
    (stabilizer (alternatingGroup (Fin m)) (S : Set (Fin m))).index = m.choose S.card := by
  let A := alternatingGroup (Fin m)
  let _ : IsMultiplyPretransitive A (Fin m) (m - 2) := by
    simpa only [A, Nat.card_fin] using alternatingGroup.isMultiplyPretransitive (Fin m)
  have hmulti : IsMultiplyPretransitive A (Fin m) S.card := by
    exact isMultiplyPretransitive_of_le hS (by simp only [Nat.card_fin, Nat.sub_le])
  let _ := Set.powersetCard.isPretransitive_of_isMultiplyPretransitive A hmulti
  let s : Set.powersetCard (Fin m) S.card := ⟨S, rfl⟩
  change (stabilizer A (s : Set (Fin m))).index = _
  rw [← Set.powersetCard.stabilizer_coe (G := A) s, index_stabilizer_of_transitive,
    Set.powersetCard.card, Nat.card_fin]

private noncomputable def alternating_point_stabilizer_equiv {m : ℕ} (a : Fin m) :
    stabilizer (alternatingGroup (Fin m)) a ≃* alternatingGroup (Fin (m - 1)) := by
  let S : Finset (Fin m) := {a}ᶜ
  have hS : Nat.card S = m - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
  have hrange : (alternatingGroup.ofSubtype S).range = stabilizer (alternatingGroup (Fin m)) a := by
    ext g
    rw [alternatingGroup.mem_range_ofSubtype_iff, mem_stabilizer_iff]
    change (g : Perm (Fin m)).support ⊆ S ↔ (g : Perm (Fin m)) a = a
    constructor
    · intro hg
      apply Equiv.Perm.notMem_support.mp
      intro ha
      exact (Finset.mem_compl.mp (hg ha)) (Finset.mem_singleton_self a)
    · intro hga x hx
      exact Finset.mem_compl.mpr (fun hxa => Equiv.Perm.mem_support.mp hx
        (by rwa [Finset.mem_singleton.mp hxa]))
  let e := (MonoidHom.ofInjective (alternatingGroup.ofSubtype_injective (s := S))).trans
    (MulEquiv.subgroupCongr hrange)
  exact e.symm.trans ((Finite.equivFin S).trans (finCongr hS)).altCongrHom

private theorem alternating_index_of_fixed_point {m : ℕ} (hm : 8 ≤ m)
    (H : Subgroup (alternatingGroup (Fin m))) {a : Fin m}
    (ha : H ≤ stabilizer (alternatingGroup (Fin m)) a) (hsmall : 8 * H.index < m ^ 2) :
    H = stabilizer (alternatingGroup (Fin m)) a := by
  let A := alternatingGroup (Fin m)
  let K := stabilizer A a
  have htrans : IsPretransitive A (Fin m) :=
    alternatingGroup.isPretransitive_of_three_le_card _ (by simpa using (show 3 ≤ m by omega))
  have hK : K.index = m := (index_stabilizer_of_transitive A a).trans (Nat.card_fin m)
  by_contra hne
  let e := alternating_point_stabilizer_equiv a
  let J := (H.subgroupOf K).map e.toMonoidHom
  have hJ : J ≠ ⊤ := by
    intro he
    have hindex : (H.subgroupOf K).index = 1 := by
      rw [← Subgroup.index_map_equiv (H := H.subgroupOf K) e]
      change J.index = 1
      rw [he, Subgroup.index_top]
    exact hne (le_antisymm ha (Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp hindex)))
  have hrel : m - 1 ≤ H.relIndex K := by
    change m - 1 ≤ (H.subgroupOf K).index
    rw [← Subgroup.index_map_equiv (H := H.subgroupOf K) e]
    exact alternating_index_ge_degree (by omega) J hJ
  have hi : (m - 1) * m ≤ H.index := by
    calc
      _ ≤ H.relIndex K * m := Nat.mul_le_mul_right _ hrel
      _ = H.relIndex K * K.index := congrArg (H.relIndex K * ·) hK.symm
      _ = H.index := Subgroup.relIndex_mul_index ha
  have he : m ^ 2 ≤ 8 * ((m - 1) * m) := by
    zify [show 1 ≤ m by omega] at hm ⊢
    nlinarith
  exact (not_lt_of_ge (he.trans (Nat.mul_le_mul_left 8 hi))) hsmall

private theorem alternating_intransitive_small_index {m : ℕ} (hm : 8 ≤ m)
    (H : Subgroup (alternatingGroup (Fin m))) (hn : ¬IsPretransitive H (Fin m))
    (hsmall : 8 * H.index < m ^ 2) : ∃ a : Fin m, H = stabilizer (alternatingGroup (Fin m)) a := by
  classical
  by_cases hf : ∃ a : Fin m, H ≤ stabilizer (alternatingGroup (Fin m)) a
  · obtain ⟨a, ha⟩ := hf
    exact ⟨a, alternating_index_of_fixed_point hm H ha hsmall⟩
  have hproper : ∃ a : Fin m, orbit H a ≠ Set.univ := by
    by_contra! h
    refine hn ⟨fun x y => mem_orbit_iff.mp ?_⟩
    rw [h x]
    exact Set.mem_univ y
  obtain ⟨a, ha⟩ := hproper
  let S := (orbit H a).toFinset
  have hSmem (x : Fin m) : x ∈ S ↔ x ∈ orbit H a := Set.mem_toFinset
  have hcard (T : Finset (Fin m)) (hT : 2 ≤ T.card) (hTm : T.card ≤ m / 2)
      (hne : H ≤ stabilizer (alternatingGroup (Fin m)) (T : Set (Fin m))) : False := by
    have hind := Nat.le_of_dvd H.index_ne_zero_of_finite.pos (Subgroup.index_dvd_of_le hne)
    rw [alternating_set_stabilizer_index T (by omega)] at hind
    have h := Nat.mul_le_mul_left 8 ((choose_two_le_choose_middle hT hTm).trans hind)
    rw [show 8 * m.choose 2 = 4 * (2 * m.choose 2) by ring, two_mul_choose_two] at h
    zify [show 1 ≤ m by omega] at hm h hsmall
    nlinarith
  have hSle : H ≤ stabilizer (alternatingGroup (Fin m)) (S : Set (Fin m)) := by
    intro g hg
    apply (mem_stabilizer_set_iff_smul_set_subset (S : Set (Fin m)).toFinite).mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := mem_orbit_iff.mp ((hSmem x).mp hx)
    exact (hSmem _).mpr (mem_orbit_iff.mpr ⟨(⟨g, hg⟩ : H) * u, by rw [mul_smul, hu]; rfl⟩)
  have hcardS : 2 ≤ S.card := by
    by_contra! h
    apply hf
    refine ⟨a, fun g hg => mem_stabilizer_iff.mpr ?_⟩
    exact (Finset.card_le_one.mp (Nat.le_of_lt_succ h)) (g • a)
      ((hSmem _).mpr ⟨⟨g, hg⟩, rfl⟩) a ((hSmem _).mpr (mem_orbit_self a))
  have hcardSc : 2 ≤ Sᶜ.card := by
    by_contra! h
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr ha
    apply hf
    refine ⟨x, fun g hg => mem_stabilizer_iff.mpr ?_⟩
    have hgle : g ∈ stabilizer (alternatingGroup (Fin m)) (↑(Sᶜ) : Set (Fin m)) := by
      rw [Finset.coe_compl, stabilizer_compl]
      exact hSle hg
    have hxS : x ∈ Sᶜ := Finset.mem_compl.mpr (fun h => hx ((hSmem x).mp h))
    have hgx : g • x ∈ Sᶜ :=
      (mem_stabilizer_set' (↑(Sᶜ) : Set (Fin m)).toFinite).mp hgle hxS
    exact (Finset.card_le_one.mp (Nat.le_of_lt_succ h)) _ hgx _ hxS
  by_cases hs : S.card ≤ m / 2
  · exact (hcard S hcardS hs hSle).elim
  · have hc : Sᶜ.card ≤ m / 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hl : H ≤ stabilizer (alternatingGroup (Fin m)) (↑(Sᶜ) : Set (Fin m)) := by
      rw [Finset.coe_compl, stabilizer_compl]
      exact hSle
    exact (hcard Sᶜ hcardSc hc hl).elim

private theorem block_factorial_step (b r : ℕ) (hb : 0 < b) :
    (b * (r + 1)).factorial =
      (b * (r + 1) - 1).choose (b - 1) * ((r + 1) * b.factorial * (b * r).factorial) := by
  have hn : b * (r + 1) ≠ 0 := (Nat.mul_pos hb (Nat.succ_pos _)).ne'
  have hnb : b - 1 ≤ b * (r + 1) - 1 := by rw [Nat.mul_succ]; omega
  have hs : b * (r + 1) - 1 - (b - 1) = b * r := by rw [Nat.mul_succ]; omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hnb
  rw [hs] at hchoose
  calc
    _ = b * (r + 1) * (b * (r + 1) - 1).factorial := (Nat.mul_factorial_pred hn).symm
    _ = b * (r + 1) * ((b * (r + 1) - 1).choose (b - 1) * (b - 1).factorial *
        (b * r).factorial) := by rw [hchoose]
    _ = (b * (r + 1) - 1).choose (b - 1) * ((r + 1) * (b * (b - 1).factorial) *
        (b * r).factorial) := by ring
    _ = _ := by rw [Nat.mul_factorial_pred hb.ne']

private theorem block_wreath_order_le_factorial (b r : ℕ) (hb : 0 < b) :
    r.factorial * b.factorial ^ r ≤ (b * r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hchoose : 0 < (b * (r + 1) - 1).choose (b - 1) := by
      apply Nat.choose_pos
      rw [Nat.mul_succ]
      omega
    calc
      _ = (r + 1) * b.factorial * (r.factorial * b.factorial ^ r) := by
        rw [Nat.factorial_succ, pow_succ]
        ring
      _ ≤ (r + 1) * b.factorial * (b * r).factorial := Nat.mul_le_mul_left _ ih
      _ ≤ (b * (r + 1) - 1).choose (b - 1) * ((r + 1) * b.factorial * (b * r).factorial) :=
        Nat.le_mul_of_pos_left _ hchoose
      _ = _ := (block_factorial_step b r hb).symm

private theorem block_wreath_order_gap {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hm : 8 ≤ b * r) :
    (b * r) ^ 2 * (r.factorial * b.factorial ^ r) ≤ 4 * (b * r).factorial := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  change (b * (r + 1 + 1)) ^ 2 * ((r + 1 + 1).factorial * b.factorial ^ (r + 1 + 1)) ≤ _
  let m := b * (r + 1 + 1)
  have hrec : (r + 1 + 1).factorial * b.factorial ^ (r + 1 + 1) =
      (r + 1 + 1) * b.factorial * ((r + 1).factorial * b.factorial ^ (r + 1)) := by
    rw [Nat.factorial_succ, pow_succ]
    ring
  have hq : (m - 1).choose (b - 1) * ((r + 1 + 1).factorial * b.factorial ^ (r + 1 + 1)) ≤
      m.factorial := by
    rw [hrec, show m.factorial = _ from block_factorial_step b (r + 1) (by omega)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (block_wreath_order_le_factorial b (r + 1) (by omega)))
  by_cases hb₂ : b = 2
  · subst b
    have hprev : (2 * (r + 1) - 1) * ((r + 1).factorial * (2 : ℕ).factorial ^ (r + 1)) ≤
        (2 * (r + 1)).factorial := by
      rw [show (r + 1).factorial * (2 : ℕ).factorial ^ (r + 1) =
        (r + 1) * (2 : ℕ).factorial * (r.factorial * (2 : ℕ).factorial ^ r) by
          rw [Nat.factorial_succ, pow_succ]; ring,
        block_factorial_step 2 r (by decide)]
      simp only [show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (block_wreath_order_le_factorial 2 r (by decide)))
    have hq' : (m - 1) * (m - 3) *
        ((r + 1 + 1).factorial * (2 : ℕ).factorial ^ (r + 1 + 1)) ≤
        m.factorial := by
      rw [hrec, show m.factorial = _ from block_factorial_step 2 (r + 1) (by decide)]
      simp only [show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right]
      have hs : m - 3 = 2 * (r + 1) - 1 := by dsimp only [m]; omega
      rw [hs, show m = 2 * (r + 1 + 1) from rfl]
      convert Nat.mul_le_mul_left _ (Nat.mul_le_mul_left ((r + 1 + 1) * (2 : ℕ).factorial) hprev)
        using 1
      ring
    have hquad : m ^ 2 ≤ 4 * ((m - 1) * (m - 3)) := by
      change 8 ≤ m at hm
      zify [show 1 ≤ m by omega, show 3 ≤ m by omega] at hm ⊢
      nlinarith
    exact (Nat.mul_le_mul_right _ hquad).trans
      (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hq')
  · have hm' : 8 ≤ m := hm
    have hb' : 2 ≤ b - 1 := by omega
    have hhalf : b - 1 ≤ (m - 1) / 2 := by
      dsimp only [m]
      rw [Nat.mul_succ, Nat.mul_succ]
      omega
    have hquad : m ^ 2 ≤ 4 * ((m - 1).choose (b - 1)) := by
      apply le_trans _ (Nat.mul_le_mul_left 4 (choose_two_le_choose_middle hb' hhalf))
      rw [show 4 * (m - 1).choose 2 = 2 * (2 * (m - 1).choose 2) by ring,
        two_mul_choose_two]
      rw [show m - 1 - 1 = m - 2 by omega]
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega] at hm' ⊢
      nlinarith
    exact (Nat.mul_le_mul_right _ hquad).trans
      (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hq)

private theorem alternating_imprimitive_index_gap {m : ℕ} (hm : 8 ≤ m)
    (H : Subgroup (alternatingGroup (Fin m))) (htrans : IsPretransitive H (Fin m))
    (hprim : ¬IsPreprimitive H (Fin m)) : m ^ 2 ≤ 8 * H.index := by
  classical
  let _ := htrans
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let x : Fin m := ⟨0, by omega⟩
  obtain ⟨B, hB⟩ := exists_isMinimalBlock hprim x
  let S := hB.canonicalLabelling
  let g : Transversal H S.baseLabel := Classical.choice inferInstance
  let b := Nat.card B
  let r := Nat.card (blockSystem H B)
  have hbr : b * r = m := hB.card_mul_card_blockSystem.trans (Nat.card_fin m)
  let f := S.imprimitiveEmbedding g
  let L := inducedGroup (stabilizer H B) B
  let T := inducedGroup H (blockSystem H B)
  have hcard := Nat.card_le_card_of_injective f (S.imprimitiveEmbedding_injective g)
  change Nat.card H ≤ Nat.card (WreathProduct L T (blockSystem H B)) at hcard
  rw [WreathProduct.card] at hcard
  have hcomp : Nat.card L ≤ b.factorial :=
    (Subgroup.card_le_card_group L).trans_eq Nat.card_perm
  have htop : Nat.card T ≤ r.factorial :=
    (Subgroup.card_le_card_group T).trans_eq Nat.card_perm
  have horder : Nat.card H ≤ r.factorial * b.factorial ^ r :=
    hcard.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hcomp _) htop).trans_eq (mul_comm _ _))
  have hnum := block_wreath_order_gap hB.two_le_card hB.two_le_card_blockSystem (hbr.symm ▸ hm)
  rw [hbr] at hnum
  have hA : m.factorial = 2 * (H.index * Nat.card H) := by
    rw [H.index_mul_card, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have h := (Nat.mul_le_mul_left (m ^ 2) horder).trans hnum
  rw [hA, show 4 * (2 * (H.index * Nat.card H)) = (8 * H.index) * Nat.card H by ring] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos

private theorem factorial_ge_sq_mul_two_pow {m : ℕ} (hm : 8 ≤ m) :
    m ^ 2 * 2 ^ m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hquad : (m + 1) * (m ^ 2) ≥ 2 * ((m + 1) ^ 2) := by
      rw [show 2 * ((m + 1) ^ 2) = (m + 1) * (2 * (m + 1)) by ring]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    calc
      _ = (2 * ((m + 1) ^ 2)) * 2 ^ m := by rw [pow_succ]; ring
      _ ≤ ((m + 1) * m ^ 2) * 2 ^ m := Nat.mul_le_mul_right _ hquad
      _ ≤ (m + 1) * m.factorial := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ih
      _ = _ := (Nat.factorial_succ _).symm

/-- In all sufficiently large degrees, a proper subgroup of the alternating
group with index smaller than one eighth of the degree squared is a natural
point stabilizer. -/
theorem eventually_alternating_small_index_stabilizer :
    ∀ᶠ m : ℕ in atTop, ∀ (H : Subgroup (alternatingGroup (Fin m))), H ≠ ⊤ →
      8 * H.index < m ^ 2 → ∃ a : Fin m, H = stabilizer (alternatingGroup (Fin m)) a := by
  obtain ⟨B, hB, horder⟩ := uniform_primitive_order_budget
  filter_upwards [hB 1 (by norm_num), eventually_ge_atTop 8] with m hBm hm
  intro H hHt hi
  by_cases hprim : IsPreprimitive H (Fin m)
  · let _ := hprim
    let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hBs : B m ≤ m := by
      have hB' : (B m : ℝ) ≤ (m : ℝ) := by
        apply le_trans _ (by simpa only [one_mul] using hBm)
        exact le_mul_of_one_le_right (by positivity) (by
          linarith [show 0 ≤ (Nat.log 2 m : ℝ) by positivity])
      exact_mod_cast hB'
    let e := Finite.equivFin (Fin m)
    have hCardA : Nat.card (alternatingGroup (Fin (Nat.card (Fin m)))) =
        Nat.card (alternatingGroup (Fin m)) := Nat.card_congr e.altCongrHom.symm.toEquiv
    have hCardH : Nat.card (numberedGroup H e) = Nat.card H :=
      card_numberedGroup
    have hnAlt : ¬ alternatingGroup (Fin (Nat.card (Fin m))) ≤ numberedGroup H e := by
      intro h
      have hc := Subgroup.card_le_of_le h
      rw [hCardA, hCardH] at hc
      have he := (Subgroup.card_le_card_group H).antisymm hc
      exact hHt (Subgroup.eq_top_of_card_eq H he)
    have hH : Nat.card H ≤ 2 ^ m := by
      obtain h | ⟨_, h⟩ := horder H (Fin m) (by simpa using (show 2 ≤ m by omega))
      · rw [Nat.card_fin] at h
        exact h.trans (Nat.pow_le_pow_right (by decide) hBs)
      · exact (hnAlt h).elim
    have h := (factorial_ge_sq_mul_two_pow hm).trans
      (show m.factorial ≤ (2 * H.index) * 2 ^ m by
        have hA : m.factorial = 2 * (H.index * Nat.card H) := by
          rw [H.index_mul_card, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
        rw [hA, ← mul_assoc]
        exact Nat.mul_le_mul_left _ hH)
    have hf := Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos _)
    exact (not_lt_of_ge (hf.trans (by omega))) hi |>.elim
  · by_cases ht : IsPretransitive H (Fin m)
    · exact (not_lt_of_ge (alternating_imprimitive_index_gap hm H ht hprim) hi).elim
    · exact alternating_intransitive_small_index hm H ht hi

end Erdos1163

/-- info: 'Erdos1163.eventually_alternating_small_index_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.eventually_alternating_small_index_stabilizer
