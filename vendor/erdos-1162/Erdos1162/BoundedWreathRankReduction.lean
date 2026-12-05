module

public import Erdos1162.OriginalBlockQuotientCover
public import Erdos1162.PerfectProductRank
public import Erdos1162.LabelledBlockWreathChart
public import Erdos1162.SparseBlockOrderRank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank increments in bounded wreath layers

For embeddings of `A` into `D ≀ Q` surjecting onto the transitive degree-`s` top and on block
stabilizers, nonabelian minimal layers have kernel rank `O(log s)` for bounded `|D|`. Assuming
`BoundedCommutativeWreathRankIncrement`, which bounds the rank increase at a commutative minimal
layer, `bounded_wreath_rank_increment_of_commutative_layers` gives `rank A ≤ rank Q + εs` for every
`ε > 0` and all large `s`. For transitive `U` of degree `w` with a minimal block of bounded size,
`bounded_original_block_rank_increment_of_commutative_layers` gives
`rank U ≤ rank(block action) + εw` for all large `w`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

/-- In a bounded local wreath action it remains to control the rank
increment at a commutative minimal normal subgroup of the local group. -/
@[expose] def BoundedCommutativeWreathRankIncrement : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
    ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
        (∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → IsMulCommutative N →
        (Group.rank A:ℝ) ≤ Group.rank ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range + ε*s

private theorem exists_local_minimal_normal (D : Type) [Group D] [Finite D] [Nontrivial D] :
    ∃ N : Subgroup D, N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
  classical
  let V : Set (Subgroup D) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,hN,hmin⟩ := V.toFinite.exists_minimal
    (show V.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  refine ⟨N,hN.1,hN.2,fun M hM hMN => ?_⟩
  by_cases h : M = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hMN (hmin ⟨hM,h⟩ hMN))

/-- Nonabelian minimal local factors have logarithmic cost in the number
of blocks. The actual compression kernel is a product of centerless
simple groups drawn from the component coordinates. -/
theorem bounded_wreath_nonabelian_layer_rank_le {A D : Type} [Group A] [Finite A]
    [Group D] [Finite D] {s B : ℕ} {Q : Subgroup (Perm (Fin s))}
    (ρ : A →* WreathProduct D Q (Fin s)) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (hB : Nat.card D ≤ B)
    (N : Subgroup D) [N.Normal]
    (hmin : ∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hna : ¬ IsMulCommutative N) :
    Group.rank ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker ≤
      2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (s+2)+1) := by
  let φ := QuotientGroup.mk' N
  let E := ((WreathProduct.map φ).comp ρ).ker
  have hker : φ.ker = N := QuotientGroup.ker_mk' N
  obtain ⟨C₀⟩ := nonempty_directPowerDecomposition_of_minimal N hna hmin
  let C : DirectPowerDecomposition φ.ker :=
    { n := C₀.n
      n_pos := C₀.n_pos
      T := C₀.T
      equiv := (MulEquiv.subgroupCongr hker).trans C₀.equiv }
  obtain ⟨m,⟨e⟩⟩ := compression_kernel_simple_power ρ hρ hfull φ C
  have ecount : Nat.card E = Nat.card C.T^m := by
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_congr e.toEquiv
  have ncount : Nat.card φ.ker = Nat.card C.T^C.n := by
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_congr C.equiv.toEquiv
  have ebound : Nat.card E ≤ (Nat.card φ.ker)^s := by
    simpa only [Nat.card_fun,Nat.card_fin] using
      Nat.card_le_card_of_injective (fun a : E => fun i => WreathProduct.kernelCoordinate ρ φ i a)
        (WreathProduct.pi_kernelCoordinate_injective hρ φ)
  have hSpos : 1 < Nat.card C.T := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hm : m ≤ C.n*s := by
    rw [ecount,ncount,← pow_mul] at ebound
    exact (Nat.pow_le_pow_iff_right hSpos).mp ebound
  have hN : Nat.card φ.ker ≤ B := φ.ker.card_le_card_group.trans hB
  have hf : C.n ≤ B := by
    rw [ncount] at hN
    exact ((Nat.lt_two_pow_self (n := C.n)).le.trans
      (Nat.pow_le_pow_left (by omega) _)).trans hN
  have hS : Nat.card C.T ≤ B := by
    rw [ncount] at hN
    exact ((Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) C.n_pos)).trans hN
  let : Group.IsPerfect C.T := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := commutator C.T) with h | h
    · exfalso
      obtain ⟨a,ha⟩ := exists_ne (1 : C.T)
      exact ha (isCenterless_iff.mp C.isCenterless a
        fun b => ((commutator_eq_bot_iff _).mp h).is_comm.comm a b)
    · exact ⟨h⟩
  exact bounded_perfect_layer_rank_le (fun _ : Fin m => C.T) e B s
    (by rw [Nat.card_fin]; exact hm.trans (Nat.mul_le_mul_right _ hf)) (fun _ => hS)

private theorem bounded_log_kernel_cost_eventually (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      ((2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (s+2)+1):ℕ):ℝ) ≤ ε*s := by
  let C : ℝ := ((2*B*(Nat.log 2 (B+1)+2):ℕ):ℝ)
  let δ := ε/(6*(C+1))
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (tendsto_atTop.1 tendsto_natCast_atTop_atTop z).mono (fun n hn => by linarith)
  have hlog := ht.eventually ((Real.isLittleO_logb_id_atTop (b := 2)).def hδ)
  obtain ⟨S,hS⟩ := exists_nat_ge (1/δ)
  filter_upwards [hlog,eventually_ge_atTop (max S 1)] with s hs h
  have hlog' : Real.logb 2 ((s:ℝ)+2) ≤ δ*((s:ℝ)+2) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,
      abs_of_pos (show 0 < (s:ℝ)+2 by positivity)] using (le_abs_self _).trans hs
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (le_max_right S 1).trans h
  have hsδ : 1 ≤ δ*s := by
    have hr : (1:ℝ)/δ ≤ s := hS.trans (by exact_mod_cast (le_max_left S 1).trans h)
    have hm := (div_le_iff₀ hδ).mp hr
    linarith only [hm]
  have hnat := Real.natLog_le_logb (s+2) 2
  push_cast at hnat
  rw [Nat.cast_mul]
  change C*(Nat.log 2 (s+2)+1:ℕ) ≤ ε*s
  push_cast
  have hh : C*(6*δ) ≤ ε := by
    have he : 6*(C+1)*δ = ε := by dsimp [δ]; field_simp
    calc
      _ ≤ (6*(C+1))*δ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := he
  have hsδshift := mul_le_mul_of_nonneg_left (show (s:ℝ)+2 ≤ 3*s by linarith) hδ.le
  calc
    _ ≤ C*(6*δ*s) := mul_le_mul_of_nonneg_left (by nlinarith only [hnat,hlog',hsδ,hsδshift]) hC
    _ = (C*(6*δ))*s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

/-- The bounded local rank increment follows by descending through the local
normal quotients. Only the commutative minimal-normal layer estimate is used
as an input. -/
theorem bounded_wreath_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      (Group.rank A:ℝ) ≤ Group.rank Q + ε*s := by
  let δ := ε/(B+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hComm B δ hδ,bounded_log_kernel_cost_eventually B δ hδ] with s hc hn
  have main (n : ℕ) : ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D = n → n ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      (Group.rank A:ℝ) ≤ Group.rank Q + δ*s*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A D _ _ _ _ Q htrans hD hB ρ hρ hTop hfull
      rcases subsingleton_or_nontrivial D with hsub | hnon
      · let := hsub
        let f := rightHom.comp ρ
        have hf : Function.Injective f := by
          intro a b h
          apply hρ
          exact SemidirectProduct.ext (Subsingleton.elim _ _) h
        have he := Group.rank_congr (MulEquiv.ofBijective f ⟨hf,hTop⟩)
        rw [he]
        exact le_add_of_nonneg_right (by positivity)
      · let := hnon
        obtain ⟨N,hN,hNb,hmin⟩ := exists_local_minimal_normal D
        let := hN
        let φ := QuotientGroup.mk' N
        let f := (WreathProduct.map φ).comp ρ
        have hsm : Nat.card (D ⧸ N) < n := by
          rw [← hD,← N.index_eq_card,← N.index_mul_card]
          exact lt_mul_of_one_lt_right (by rw [N.index_eq_card]; exact Nat.card_pos)
            (N.one_lt_card_iff_ne_bot.mpr hNb)
        have hNextTop : Function.Surjective (rightHom.comp f.range.subtype) := by
          intro q
          obtain ⟨a,ha⟩ := hTop q
          exact ⟨f.rangeRestrict a,ha⟩
        have hNextFull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype := by
          intro i d
          obtain ⟨d₀,rfl⟩ := QuotientGroup.mk'_surjective N d
          obtain ⟨⟨a,ha⟩,hd⟩ := hfull i d₀
          exact ⟨⟨f.rangeRestrict a,ha⟩,congrArg φ hd⟩
        have hNext := ih (Nat.card (D ⧸ N)) hsm f.range (D ⧸ N) Q htrans rfl
          (hsm.le.trans hB) f.range.subtype Subtype.val_injective hNextTop hNextFull
        have hStep : (Group.rank A:ℝ) ≤ Group.rank f.range + δ*s := by
          by_cases hab : IsMulCommutative N
          · exact hc A D Q htrans (hD.le.trans hB) ρ hρ hTop hfull N hNb hmin hab
          · have hk := bounded_wreath_nonabelian_layer_rank_le ρ hρ hfull (hD.le.trans hB) N hmin hab
            have hk' : (Group.rank f.ker:ℝ) ≤ δ*s :=
              (by exact_mod_cast hk : _ ≤ _).trans hn
            have hf : (Group.rank A:ℝ) ≤ Group.rank f.range + Group.rank f.ker := by
              exact_mod_cast (rank_le_rank_ker_add_rank_range f).trans_eq (Nat.add_comm _ _)
            exact hf.trans (add_le_add le_rfl hk')
        have hsm' : (Nat.card (D ⧸ N):ℝ)+1 ≤ n := by exact_mod_cast hsm
        nlinarith only [hStep,hNext,mul_le_mul_of_nonneg_left hsm' (show 0 ≤ δ*s by positivity)]
  intro A D _ _ _ _ Q htrans hB ρ hρ hTop hfull
  refine (main (Nat.card D) A D Q htrans rfl hB ρ hρ hTop hfull).trans ?_
  have hd : (Nat.card D:ℝ) ≤ B := by exact_mod_cast hB
  have hδ' : δ*((B:ℝ)+1) = ε := by dsimp [δ]; field_simp
  have hm := mul_le_mul_of_nonneg_left (show (Nat.card D:ℝ) ≤ (B:ℝ)+1 by linarith)
    (show 0 ≤ δ*s by positivity)
  refine add_le_add le_rfl (hm.trans_eq ?_)
  calc
    _ = (δ*((B:ℝ)+1))*s := by ring
    _ = _ := by rw [hδ']

/-- info: 'Erdos1162.bounded_wreath_rank_increment_of_commutative_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_wreath_rank_increment_of_commutative_layers

/-- A bounded block size gives the bounded-degree input to the sparse block
rank increment once the commutative minimal-normal layers are controlled. -/
theorem bounded_original_block_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop,
      ∀ (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w)) (x : Fin w),
        letI := ht
        ∀ B : Set (Fin w), IsMinimalBlock U x B → Nat.card B ≤ R →
          (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (bounded_wreath_rank_increment_of_commutative_layers hComm R.factorial ε hε)
  filter_upwards [eventually_ge_atTop ((R+1)*S)] with w hw
  intro U ht x
  let := ht
  intro B hB hD
  let s := Nat.card (blockSystem U B)
  have hprod : Nat.card B*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
  have hwidth : w ≤ (R+1)*s := hprod ▸ Nat.mul_le_mul_right s (hD.trans (Nat.le_succ _))
  have hs : S ≤ s := Nat.le_of_mul_le_mul_left (hw.trans hwidth) (by omega)
  have hOrder : Nat.card hB.finBaseGroup ≤ R.factorial := by
    rw [hB.card_finBaseGroup]
    exact (inducedGroup (stabilizer U B) B).card_le_card_group.trans
      (by rw [Nat.card_perm]; exact Nat.factorial_le hD)
  obtain ⟨L,hTop,hFull,_,_,hRank⟩ := hB.exists_locallyFull_fin_wreath_chart
  have hSurj : Function.Surjective (rightHom.comp L.subtype) := by
    intro q
    have hq : q ∈ L.map rightHom := by rw [hTop]; exact Subgroup.mem_top _
    obtain ⟨g,hg,he⟩ := hq
    exact ⟨⟨g,hg⟩,he⟩
  have hRankL := hS s hs L hB.finBaseGroup hB.finTopGroup hB.finTopGroup_pretransitive
    hOrder L.subtype L.subtype_injective hSurj hFull
  have hRankTop : Group.rank hB.finTopGroup =
      Group.rank (MulAction.toPermHom U (blockSystem U B)).range :=
    (Group.rank_congr (numberedGroupEquiv (inducedGroup U (blockSystem U B))
      (Finite.equivFin (blockSystem U B)))).symm
  rw [hRank,hRankTop] at hRankL
  have hw' : s ≤ w := by simpa only [Nat.card_fin] using hB.card_blockSystem_lt_card.le
  exact hRankL.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hw') hε.le))

/-- info: 'Erdos1162.bounded_original_block_rank_increment_of_commutative_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_original_block_rank_increment_of_commutative_layers

end Erdos1162
