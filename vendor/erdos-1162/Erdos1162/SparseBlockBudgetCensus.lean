module

public import Erdos1162.LabelledBlockWreathChart
public import Erdos1162.MixedPrimitiveBlockTower
public import Erdos1162.PrimitiveBudgetCensus
public import Erdos1162.SparseBlockOrderRank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Census step for transitive groups with a sparse block budget

`SparseBlockBudgetTop q F` describes transitive groups with a minimal block `B` whose local
component has order at most `2^(q |B|)` and whose numbered top on the blocks lies in `F`. When `q`
is log-sublinear and both families have sublinear rank, `sparse_block_budget_top_count_step` shows
that, for every `ε > 0` and all large `w`, there are at most `T 2^(ε w² / 2)` such groups of degree
`w` whenever every degree `s ≤ w/2` has at most `T` transitive groups in `F`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- One minimal-block layer whose actual component fits an order budget
and whose top on numbered stabilizer cosets belongs to the supplied family. -/
@[expose] def SparseBlockBudgetTop (q : ℕ → ℕ) (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U x B),
      Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B)) ∧
        F (Nat.card (blockSystem U B)) (numberedGroup hB.Top hB.topNumbering)

private abbrev SparseBlockSources (q : ℕ → ℕ) (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) :=
  {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ SparseBlockBudgetTop q F w U}

private abbrev SparseBlockComponents (q : ℕ → ℕ) (r : ℕ) :=
  {R : Subgroup (Perm (Fin r)) // Nat.card R ≤ 2^(q r)}

private abbrev LabelledBlockTops (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) (s : ℕ) :=
  {Q : Subgroup (Perm (Fin s)) // IsPretransitive Q (Fin s) ∧ F s Q}

private abbrev SparseBlockChart (q : ℕ → ℕ) (F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop)
    (w : ℕ) :=
  Σ r : Fin (w+1), Σ s : Fin (w/2+1),
    SparseBlockComponents q r × LabelledBlockTops F s × (Fin w ≃ Fin r.val × Fin s.val)

private abbrev SparseBlockChart.wreath {q : ℕ → ℕ} {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    {w : ℕ} (c : SparseBlockChart q F w) :=
  WreathProduct c.2.2.1.val c.2.2.2.1.val (Fin c.2.1.val)

private def SparseBlockChart.decode {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} {w : ℕ} (c : SparseBlockChart q F w)
    (L : Subgroup c.wreath) : Subgroup (Perm (Fin w)) :=
  L.map (numberedWreathPermHom c.2.2.1.val c.2.2.2.1.val c.2.2.2.2)

private theorem sparseBlockChart_exists {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} {w : ℕ} (U : SparseBlockSources q F w) :
    ∃ (c : SparseBlockChart q F w) (L : Subgroup c.wreath),
      L.map WreathProduct.rightHom = ⊤ ∧ c.decode L = U.val ∧
        Group.rank L = Group.rank U.val := by
  obtain ⟨ht,x,B,hB,horder,hTop⟩ := U.property.2
  let := ht
  let r := Nat.card B
  let s := Nat.card (blockSystem U.val B)
  have hprod : r*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hr : r < w+1 := by simpa only [Nat.card_fin] using Nat.lt_succ_of_lt hB.card_lt_card
  have hs : s < w/2+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_comm, ← hprod]
    exact Nat.mul_le_mul_right _ hB.two_le_card
  obtain ⟨L,hTopL,e,hdecode,hRank⟩ := hB.exists_fin_wreath_chart
  let P : SparseBlockComponents q r :=
    ⟨hB.finBaseGroup, hB.card_finBaseGroup.trans_le horder⟩
  let Q : LabelledBlockTops F s :=
    ⟨numberedGroup hB.Top hB.topNumbering,inferInstance,hTop⟩
  -- Transport the top action and the point chart by the same change of numbering.
  let e₀ := Finite.equivFin (blockSystem U.val B)
  let τ := e₀.symm.trans hB.topNumbering
  let e₀Q := numberedGroupEquiv hB.Top e₀
  let eQ := numberedGroupEquiv hB.Top hB.topNumbering
  let t : hB.finTopGroup ≃* Q.val := e₀Q.symm.trans eQ
  have ht' (q : hB.finTopGroup) (j : Fin s) : τ (q • j) = t q • τ j := by
    obtain ⟨q,rfl⟩ := e₀Q.surjective q
    obtain ⟨j,rfl⟩ := e₀.surjective j
    change τ (toNumberedGroup hB.Top e₀ q • e₀ j) = eQ (e₀Q.symm (e₀Q q)) • τ (e₀ j)
    rw [toNumberedGroup_smul,MulEquiv.symm_apply_apply]
    simpa only [τ,eQ,Equiv.trans_apply,Equiv.symm_apply_apply,numberedGroupEquiv_apply] using
      (toNumberedGroup_smul (e := hB.topNumbering) q j).symm
  let R := WreathProduct.relabelEquiv (MulEquiv.refl hB.finBaseGroup) t τ ht'
  let σ := (Equiv.refl (Fin r)).prodCongr τ
  let e' := e.trans σ
  have hprojection : WreathProduct.rightHom.comp R.toMonoidHom =
      t.toMonoidHom.comp WreathProduct.rightHom := rfl
  have hdecode' : (numberedWreathPermHom P.val Q.val e').comp R.toMonoidHom =
      numberedWreathPermHom hB.finBaseGroup hB.finTopGroup e := by
    refine MonoidHom.ext fun a => Equiv.ext fun j => ?_
    change e'.symm (R a • e' j) = e.symm (a • e j)
    have hsmul : σ (a • e j) = R a • σ (e j) :=
      WreathProduct.prodCongr_smul_relabelEquiv (MulEquiv.refl _) t τ ht'
        (Equiv.refl (Fin r)) (fun _ _ => rfl) a (e j)
    rw [show e' j = σ (e j) by rfl,← hsmul]
    exact congrArg e.symm (σ.symm_apply_apply _)
  refine ⟨⟨⟨r,hr⟩,⟨s,hs⟩,P,Q,e'⟩,L.map R.toMonoidHom,?_,?_,?_⟩
  · rw [Subgroup.map_map,hprojection,← Subgroup.map_map,hTopL]
    exact Subgroup.map_top_of_surjective _ t.surjective
  · change (L.map R.toMonoidHom).map (numberedWreathPermHom P.val Q.val e') = U.val
    rwa [Subgroup.map_map,hdecode']
  · exact (Group.rank_congr (L.equivMapOfInjective R.toMonoidHom R.injective)).symm.trans hRank

private theorem card_sparseBlockSources_le {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} {w l C : ℕ} (hw : 0 < w)
    (hC : ∀ r > 0, q r ≤ C*r)
    (hSource : ∀ U : SparseBlockSources q F w, Group.rank U.val ≤ l)
    (hTop : ∀ s ≤ w/2, ∀ Q : LabelledBlockTops F s, Group.rank Q.val ≤ l) :
    Nat.card (SparseBlockSources q F w) ≤
      Nat.card (SparseBlockChart q F w)*2^(C*w*(l+l)) := by
  classical
  let Code := Σ c : SparseBlockChart q F w,
    {L : Subgroup c.wreath // L.map WreathProduct.rightHom = ⊤ ∧ Group.rank L ≤ l}
  choose chart subgroup htop hdecode hrank using fun U => sparseBlockChart_exists (q := q) (F := F) (w := w) U
  let encode (U : SparseBlockSources q F w) : Code :=
    ⟨chart U,subgroup U,htop U,(hrank U).trans_le (hSource U)⟩
  let decode (code : Code) := code.1.decode code.2.val
  have hi : Function.Injective encode := fun U V he =>
    Subtype.ext ((hdecode U).symm.trans ((congrArg decode he).trans (hdecode V)))
  have hc (c : SparseBlockChart q F w) :
      Nat.card {L : Subgroup c.wreath // L.map WreathProduct.rightHom = ⊤ ∧
          Group.rank L ≤ l} ≤ 2^(C*w*(l+l)) := by
    obtain ⟨r,s,R,Q,e⟩ := c
    have hprod : r.val*s.val = w := by
      simpa only [Nat.card_prod,Nat.card_fin] using (Nat.card_congr e).symm
    have hr : 0 < r.val := by
      by_contra! h
      have hzero : r.val = 0 := by omega
      rw [hzero,zero_mul] at hprod
      omega
    have ht := WreathProduct.card_subgroups_surjecting_right_le_base_power
      (D := R.val) (I := Fin s.val) (d := l) (hTop s.val (by omega) Q)
    rw [Nat.card_fin] at ht
    refine ht.trans ((Nat.pow_le_pow_left R.property _).trans ?_)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    calc
      q r.val * (s.val*(l+l)) ≤ (C*r.val) * (s.val*(l+l)) :=
        Nat.mul_le_mul_right _ (hC r.val hr)
      _ = C*(r.val*s.val)*(l+l) := by ring
      _ = C*w*(l+l) := by rw [hprod]
  refine (Nat.card_le_card_of_injective encode hi).trans ?_
  dsimp only [Code]
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum fun c _ => hc c).trans_eq (by simp [← Nat.card_eq_fintype_card])

private theorem card_point_chart_le_factorial (w r s : ℕ) :
    Nat.card (Fin w ≃ Fin r × Fin s) ≤ w.factorial := by
  classical
  rcases isEmpty_or_nonempty (Fin w ≃ Fin r × Fin s) with h | h
  · let := h
    simp
  · let e := Classical.choice h
    let p : (Fin w ≃ Fin r × Fin s) ≃ Perm (Fin w) := Equiv.equivCongr (Equiv.refl _) e.symm
    rw [Nat.card_congr p,Nat.card_perm,Nat.card_fin]

private theorem card_sparseBlockChart_le {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} (w : ℕ)
    (M T : ℝ) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hLocal : ∀ r ≤ w, (Nat.card (SparseBlockComponents q r):ℝ) ≤ M)
    (hTop : ∀ s ≤ w/2, (Nat.card (LabelledBlockTops F s):ℝ) ≤ T) :
    (Nat.card (SparseBlockChart q F w):ℝ) ≤ ((w:ℝ)+1)^2*w.factorial*M*T := by
  classical
  have hc (r : Fin (w+1)) (s : Fin (w/2+1)) :
      (Nat.card (SparseBlockComponents q r × LabelledBlockTops F s ×
        (Fin w ≃ Fin r.val × Fin s.val)):ℝ) ≤ w.factorial*M*T := by
    simp only [Nat.card_prod,Nat.cast_mul]
    have he : (Nat.card (Fin w ≃ Fin r.val × Fin s.val):ℝ) ≤ w.factorial :=
      by exact_mod_cast card_point_chart_le_factorial w r s
    calc
      _ ≤ M*(T*w.factorial) :=
        mul_le_mul (hLocal r (by omega)) (mul_le_mul (hTop s (by omega)) he (by positivity) hT)
          (by positivity) hM
      _ = _ := by ring
  dsimp only [SparseBlockChart]
  rw [Nat.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin (w+1), ∑ _ : Fin (w/2+1), w.factorial*M*T := by
      apply Finset.sum_le_sum
      intro r _
      rw [Nat.card_sigma,Nat.cast_sum]
      exact Finset.sum_le_sum fun s _ => hc r s
    _ = ((w:ℝ)+1)*((↑(w/2 : ℕ):ℝ)+1)*(w.factorial*M*T) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ ((w:ℝ)+1)*((w:ℝ)+1)*(w.factorial*M*T) := by
      have hs : (↑(w/2 : ℕ):ℝ) ≤ w := by exact_mod_cast Nat.div_le_self w 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hs])
        (by positivity)) (by positivity)
    _ = _ := by ring

private theorem smallBlockComponent_card_le_eventually {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ w : ℕ in atTop, ∀ r ≤ w,
      (Nat.card (SparseBlockComponents q r):ℝ) ≤ (2:ℝ)^(ε*(w:ℝ)^2) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hq ε hε)
  let B := ∑ r ∈ Finset.range R, ((Nat.log 2 r+1)*r)*(q r)
  filter_upwards [eventually_ge_atTop (max 1 ⌈(B:ℝ)/ε⌉₊)] with w hw
  intro r hr
  let A := {K : Subgroup (Perm (Fin r)) // Group.rank K ≤ q r}
  let f (K : SparseBlockComponents q r) : A :=
    ⟨K.val,(rank_le_natLog_card K.val).trans
      ((Nat.log_mono_right K.property).trans_eq (Nat.log_pow (by decide) _))⟩
  have hf : Function.Injective f := fun K L h =>
    Subtype.ext (congrArg (fun k : A => k.val) h)
  have hcard := (Nat.card_le_card_of_injective f hf).trans
    (card_subgroup_rank_le_le_pow (Perm (Fin r)) (q r))
  rw [Nat.card_perm,Nat.card_fin] at hcard
  have hfac : r.factorial ≤ 2^((Nat.log 2 r+1)*r) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow r).trans
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) r).le _)
  have hNat := hcard.trans (Nat.pow_le_pow_left hfac (q r))
  rw [← pow_mul] at hNat
  apply (by exact_mod_cast hNat : (Nat.card (SparseBlockComponents q r):ℝ) ≤
    (2:ℝ)^(((Nat.log 2 r+1)*r)*(q r))).trans
  rw [← Real.rpow_natCast (2:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  by_cases h : R ≤ r
  · push_cast
    calc
      _ = ((q r:ℝ)*(Nat.log 2 r+1))*r := by ring
      _ ≤ ε*(r:ℝ)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right (hR r h) (Nat.cast_nonneg (α := ℝ) r)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) 2) hε.le
  · have hB : ((Nat.log 2 r+1)*r)*(q r) ≤ B :=
      Finset.single_le_sum (f := fun j => ((Nat.log 2 j+1)*j)*(q j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (lt_of_not_ge h))
    have hw' : (B:ℝ)/ε ≤ w := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hw)
    have hεw := (div_le_iff₀ hε).mp hw'
    have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (le_max_left _ _).trans hw
    have hws : (w:ℝ) ≤ (w:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hw₁ (Nat.cast_nonneg (α := ℝ) w)]
    exact (by exact_mod_cast hB : _ ≤ (B:ℝ)).trans
      ((hεw.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hws hε.le))

private theorem exists_block_order_linear_bound {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q) :
    ∃ C : ℕ, 0 < C ∧ ∀ r > 0, q r ≤ C*r := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hq 1 zero_lt_one)
  let C := 1+∑ j ∈ Finset.range R, q j
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨C,hC,fun r hr => ?_⟩
  by_cases h : R ≤ r
  · have hlog : (1:ℝ) ≤ Nat.log 2 r+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have he := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (q r)) hlog).trans (hR r h)
    simp only [one_mul] at he
    have hn : q r ≤ r := by exact_mod_cast he
    exact hn.trans (Nat.le_mul_of_pos_left _ hC)
  · exact (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (lt_of_not_ge h))).trans
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hr))

private theorem top_rank_le_at_smaller_degree
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} (hF : TransitiveFamilySublinearRank F)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ w : ℕ in atTop, ∀ s ≤ w, ∀ Q : LabelledBlockTops F s,
      (Group.rank Q.val:ℝ) ≤ ε*w := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hF ε hε)
  filter_upwards [eventually_ge_atTop ⌈(S.factorial:ℝ)/ε⌉₊] with w hw
  intro s hsw Q
  by_cases hs : S ≤ s
  · exact (hS s hs Q.val Q.property.1 Q.property.2).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsw) hε.le)
  · have hcard : Nat.card Q.val ≤ S.factorial := Q.val.card_le_card_group.trans (by
      rw [Nat.card_perm,Nat.card_fin]
      exact Nat.factorial_le (by omega))
    have hl : Group.rank Q.val ≤ S.factorial := (rank_le_natLog_card Q.val).trans
      ((Nat.log_mono_right (hcard.trans S.factorial.lt_two_pow_self.le)).trans_eq
        (Nat.log_pow (by decide : 1 < 2) _))
    have hw' : (S.factorial:ℝ)/ε ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
    exact (by exact_mod_cast hl : (Group.rank Q.val:ℝ) ≤ S.factorial).trans
      (by simpa only [mul_comm] using (div_le_iff₀ hε).mp hw')

private theorem labelled_chart_overhead_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ((w:ℝ)+1)^2*w.factorial ≤ (2:ℝ)^(ε*(w:ℝ)^2) := by
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono (fun n hn => by linarith)
  have hlog := hshift.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def
    (show (0:ℝ) < ε/6 by positivity))
  filter_upwards [hlog,eventually_ge_atTop 1] with w hlog hw
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hl : Real.logb 2 ((w:ℝ)+1) ≤ (ε/6)*((w:ℝ)+1) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,
      abs_of_pos (show 0 < (w:ℝ)+1 by positivity)] using (le_abs_self _).trans hlog
  have hfact : (w.factorial:ℝ) ≤ ((w:ℝ)+1)^w := by
    exact_mod_cast (Nat.factorial_le_pow w).trans (Nat.pow_le_pow_left (Nat.le_succ w) _)
  calc
    _ ≤ ((w:ℝ)+1)^2*((w:ℝ)+1)^w := mul_le_mul_of_nonneg_left hfact (by positivity)
    _ = ((w:ℝ)+1)^(2+w) := (pow_add ..).symm
    _ = (2:ℝ)^(Real.logb 2 ((w:ℝ)+1)*(2+(w:ℝ))) := by
      rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      have hc : 2+(w:ℝ) = ((2+w:ℕ):ℝ) := by norm_cast
      rw [hc,Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply (mul_le_mul_of_nonneg_right hl (by positivity)).trans
      have h₁ : (ε/6)*((w:ℝ)+1) ≤ ε/3*(w:ℝ) := by nlinarith only [hw',hε]
      have h₂ : (2:ℝ)+w ≤ 3*w := by linarith
      calc
        _ ≤ (ε/3*(w:ℝ))*(3*w) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = _ := by ring

/-- One small-order component layer multiplies the maximal labelled top count
by at most a subquadratic exponential. -/
theorem sparse_block_budget_top_count_step {q : ℕ → ℕ}
    {F : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hq : BlockOrderLogSublinear q)
    (hSource : TransitiveFamilySublinearRank (SparseBlockBudgetTop q F))
    (hTop : TransitiveFamilySublinearRank F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      (∀ s ≤ w/2, (Nat.card {Q : Subgroup (Perm (Fin s)) //
        IsPretransitive Q (Fin s) ∧ F s Q}:ℝ) ≤ T) →
      (Nat.card {U : Subgroup (Perm (Fin w)) //
        IsPretransitive U (Fin w) ∧ SparseBlockBudgetTop q F w U}:ℝ)
        ≤ T*(2:ℝ)^(ε*(w:ℝ)^2/2) := by
  obtain ⟨C,hC,hqC⟩ := exists_block_order_linear_bound hq
  let δ := ε/(16*(C:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let l (w : ℕ) := ⌈δ*w⌉₊
  filter_upwards [hSource δ hδ,top_rank_le_at_smaller_degree hTop δ hδ,
    labelled_chart_overhead_eventually (ε/8) (by positivity),
    smallBlockComponent_card_le_eventually hq (ε/8) (by positivity),
    eventually_ge_atTop (max 1 ⌈1/δ⌉₊)] with w hgen htopgen hfac hLocal hw
  intro T hT htCount
  have hpos : 0 < w := (le_max_left _ _).trans hw
  have hwδ : (1:ℝ)/δ ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hw)
  have hδw : 1 ≤ δ*w := by nlinarith only [(div_le_iff₀ hδ).mp hwδ]
  have hl : (l w:ℝ) ≤ δ*w+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hSource' (U : SparseBlockSources q F w) : Group.rank U.val ≤ l w :=
    Nat.cast_le.mp ((hgen U.val U.property.1 U.property.2).trans (Nat.le_ceil _))
  have hTop' (s : ℕ) (hs : s ≤ w/2) (Q : LabelledBlockTops F s) : Group.rank Q.val ≤ l w :=
    Nat.cast_le.mp ((htopgen s (hs.trans (Nat.div_le_self _ _)) Q).trans (Nat.le_ceil _))
  have hδ' : 4*(C:ℝ)*δ = ε/4 := by dsimp [δ]; field_simp; ring
  have hpow : (2:ℝ)^(C*w*(l w+l w)) ≤ (2:ℝ)^(ε/4*(w:ℝ)^2) := by
    rw [← Real.rpow_natCast (2:ℝ) (C*w*(l w+l w))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have hmul := mul_le_mul_of_nonneg_left (show (l w:ℝ)+l w ≤ 4*(δ*w) by linarith only [hl,hδw])
      (show 0 ≤ (C:ℝ)*w by positivity)
    calc
      _ ≤ (C:ℝ)*w*(4*(δ*w)) := hmul
      _ = ε/4*(w:ℝ)^2 := by rw [← hδ']; ring
  let M := (2:ℝ)^(ε/8*(w:ℝ)^2)
  let E := (2:ℝ)^(ε/4*(w:ℝ)^2)
  have hmodel : (Nat.card (SparseBlockSources q F w):ℝ) ≤
      (Nat.card (SparseBlockChart q F w):ℝ)*(2:ℝ)^(C*w*(l w+l w)) := by
    exact_mod_cast card_sparseBlockSources_le (l := l w) hpos hqC hSource' hTop'
  calc
    _ ≤ _ := hmodel
    _ ≤ (((w:ℝ)+1)^2*w.factorial*M*T)*(2:ℝ)^(C*w*(l w+l w)) :=
      mul_le_mul_of_nonneg_right
        (card_sparseBlockChart_le w M T (by positivity) hT hLocal htCount) (by positivity)
    _ ≤ (E*T)*E := by
      have hM : M*M = E := by
        dsimp only [M,E]
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      apply mul_le_mul _ hpow (by positivity) (by positivity)
      rw [← hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hT
    _ = T*(2:ℝ)^(ε*(w:ℝ)^2/2) := by
      rw [show E*T*E=T*(E*E) by ring]
      dsimp only [E]
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      ring

/-- info: 'Erdos1162.sparse_block_budget_top_count_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparse_block_budget_top_count_step

end Erdos1162
