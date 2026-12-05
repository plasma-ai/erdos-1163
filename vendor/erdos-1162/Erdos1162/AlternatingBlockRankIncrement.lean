module

public import Erdos1162.NaturalAlternatingBlockComparison
public import Erdos1162.BoundedWreathRankReduction
public import Erdos1162.UniformPerfectPowerRank
public import Erdos1162.PrimitiveOrderBudget
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Rank increment of a natural alternating block layer

For a faithful wreath embedding over blocks `I` surjective on block stabilizer components, a local
quotient with kernel isomorphic to `A_r`, `r ≥ 5`, induces a kernel of rank at most
`8(⌊log₂(|I|+1)⌋+1)`. Assuming `BoundedCommutativeWreathRankIncrement`,
`natural_alternating_block_rank_increment_of_commutative_layers` shows that for every `ε > 0` and
all large `w`, a transitive group of degree `w` with a minimal block of size at least five whose
local action contains the alternating group has rank at most its block action rank plus `ε w`.
-/

public section

set_option autoImplicit false

namespace Erdos1162

open Equiv Filter MulAction WreathProduct
open scoped Pointwise

private theorem natural_alternating_rank_le_four {r : ℕ} (hr : 5 ≤ r) :
    Group.rank (alternatingGroup (Fin r)) ≤ 4 := by
  classical
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let x : Fin r := ⟨0,by omega⟩
  let g := finRotate r
  let t := Equiv.swap x (g x)
  have hgen : Subgroup.closure ({g,t} : Set (Perm (Fin r))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
      (support_finRotate_of_le (by omega)) x
  have hs : Group.rank (Perm (Fin r)) ≤ 2 := by
    have h := Group.rank_le (S := {g,t}) (by simpa using hgen)
    exact h.trans ((Finset.card_insert_le ..).trans (by simp))
  have h := (alternatingGroup (Fin r)).rank_le_index_mul_rank
  rw [alternatingGroup.index_eq_two] at h
  omega

/-- Alternating factors of every local degree give a logarithmic cost in
the number of blocks for the actual sign kernel. -/
theorem alternating_wreath_sign_kernel_rank_le {A P M Q I : Type}
    [Group A] [Finite A] [Group P] [Group M] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct P Q I) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (φ : P →* M) {r : ℕ} (hr : 5 ≤ r)
    (eK : φ.ker ≃* alternatingGroup (Fin r)) :
    Group.rank ((WreathProduct.map φ).comp ρ).ker ≤ 8*(Nat.log 2 (Nat.card I+1)+1) := by
  classical
  let S := alternatingGroup (Fin r)
  let : IsSimpleGroup S := alternatingGroup.isSimpleGroup (by simpa only [Nat.card_fin] using hr)
  let : IsCenterless S := ⟨alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega)⟩
  let : Group.IsPerfect S := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := commutator S) with h | h
    · exfalso
      obtain ⟨a,ha⟩ := exists_ne (1 : S)
      exact ha (IsCenterless.eq_one_of_forall_commute fun b =>
        ((commutator_eq_bot_iff _).mp h).is_comm.comm a b)
    · exact ⟨h⟩
  let K : DirectPowerDecomposition φ.ker := {
    n := 1, n_pos := by decide, T := S
    equiv := eK.trans (MulEquiv.piUnique (fun _ : Fin 1 => ↥S)).symm }
  obtain ⟨t,⟨e⟩⟩ := compression_kernel_simple_power ρ hρ hfull φ K
  let f (g : ((WreathProduct.map φ).comp ρ).ker) (i : I) := eK (WreathProduct.kernelCoordinate ρ φ i g)
  have hf : Function.Injective f := by
    intro g h he
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    exact eK.injective (congrFun he i)
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_fun] at hc
  have ht : t ≤ Nat.card I :=
    (Nat.pow_le_pow_iff_right (show 1 < Nat.card S from Finite.one_lt_card)).mp hc
  rw [Group.rank_congr e]
  apply (rank_perfect_power_le (ι := Fin t) (S := S)).trans
  rw [Nat.card_fin]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (natural_alternating_rank_le_four hr))
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right ht 1)) 1)

private theorem sign_wreath_rank_le_top_add_degree {B Q I M : Type}
    [Group B] [Group Q] [Group M] [MulAction Q I] [Finite I] [Finite B] [Finite Q] [Finite M]
    (ρ : B →* WreathProduct M Q I) (hρ : Function.Injective ρ)
    (ht : Function.Surjective (rightHom.comp ρ)) (hM : Nat.card M ≤ 2) :
    Group.rank B ≤ Group.rank Q + Nat.card I := by
  let f := rightHom.comp ρ
  let g (x : f.ker) := (ρ x.val).left
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply hρ
    have hx : (ρ x.val).right = 1 := x.property
    have hy : (ρ y.val).right = 1 := y.property
    exact SemidirectProduct.ext he (hx.trans hy.symm)
  have hc := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fun] at hc
  have hK := hc.trans (Nat.pow_le_pow_left hM (Nat.card I))
  have hK' : Group.rank f.ker ≤ Nat.card I :=
    (rank_le_natLog_card f.ker).trans ((Nat.log_mono_right hK).trans_eq (Nat.log_pow (by decide) _))
  have he : Group.rank f.range = Group.rank Q := by
    rw [Group.rank_congr (MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr ht)),
      Group.rank_congr (Subgroup.topEquiv (G := Q))]
  have hr := rank_le_rank_ker_add_rank_range f
  rw [he] at hr
  exact hr.trans (by omega)

private theorem alternating_log_rank_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ((8*(Nat.log 2 (w+1)+1):ℕ):ℝ) ≤ ε*w := by
  have hs : Tendsto (fun w : ℕ => w+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact (eventually_ge_atTop N).mono fun _ h => by omega
  filter_upwards [hs.eventually (primitive_order_block_budget (ε/16) (by positivity)),
    eventually_ge_atTop (1 : ℕ)] with w hq hw
  let l := Nat.log 2 (w+1)+1
  rw [Nat.cast_mul]
  change (8:ℝ)*(l:ℝ) ≤ ε*w
  have hl : l ≤ primitiveOrderBudget (w+1) := by
    unfold primitiveOrderBudget
    change l ≤ 4*l^2*2^(Nat.log 2 (w+1)/2)
    have h₁ : l ≤ l^2 := by nlinarith only [Nat.mul_le_mul_left l (show 1 ≤ l from Nat.succ_pos (Nat.log 2 (w+1)))]
    exact h₁.trans ((le_mul_of_one_le_left (by positivity) (by decide)).trans
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_pow _ _ (by decide))))
  have hcost : (l:ℝ) ≤ (primitiveOrderBudget (w+1):ℝ)*(l:ℝ) :=
    (by exact_mod_cast hl : (l:ℝ) ≤ primitiveOrderBudget (w+1)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (Nat.succ_pos _)))
  have hh : (l:ℝ) ≤ ε/16*((w:ℝ)+1) := hcost.trans (by simpa only [l,Nat.cast_add,Nat.cast_one] using hq)
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  nlinarith only [hh,mul_le_mul_of_nonneg_left hw' hε.le]

/-- The natural alternating layer has an eventual sublinear rank increment
above its actual block top. Its only shared input is the bounded commutative
rank estimate for the sign layer on at most two local values. -/
theorem natural_alternating_block_rank_increment_of_commutative_layers
    (hComm : BoundedCommutativeWreathRankIncrement) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
      {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B),
      5 ≤ Nat.card B → alternatingGroup (Fin (Nat.card B)) ≤ hB.finBaseGroup →
        (Group.rank U:ℝ) ≤ Group.rank (MulAction.toPermHom U (blockSystem U B)).range + ε*w := by
  classical
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (bounded_wreath_rank_increment_of_commutative_layers hComm 2 (ε/2) (by positivity))
  filter_upwards [alternating_log_rank_eventually (show 0 < ε/2 by positivity),
    eventually_ge_atTop ⌈(S:ℝ)/(ε/2)⌉₊] with w hlog hw
  intro U _ x B hB hr hAlt
  let r := Nat.card B
  let s := Nat.card (blockSystem U B)
  let P := hB.finBaseGroup
  let Q := hB.finTopGroup
  let φ := naturalAlternatingSign P.subtype
  let M := (Perm.sign.comp P.subtype).range
  have hM : Nat.card M ≤ 2 := naturalAlternatingSign_card_le_two P.subtype
  have hφ : Function.Surjective φ := MonoidHom.rangeRestrict_surjective _
  have hp : alternatingGroup (Fin r) ≤ P.subtype.range := by simpa only [Subgroup.range_subtype] using hAlt
  let k := naturalAlternatingSignKerEquiv P.subtype P.subtype_injective hp
  obtain ⟨L,hTop,hFull,_,_,hRank⟩ := hB.exists_locallyFull_fin_wreath_chart
  let ρ := L.subtype
  let f := (WreathProduct.map φ).comp ρ
  have htop : Function.Surjective (rightHom.comp ρ) := by
    intro q
    have hq : q ∈ L.map rightHom := hTop ▸ Subgroup.mem_top q
    obtain ⟨z,hz,he⟩ := hq
    exact ⟨⟨z,hz⟩,he⟩
  have ht : Function.Surjective (rightHom.comp f.range.subtype) := by
    intro q
    obtain ⟨z,hz⟩ := htop q
    exact ⟨f.rangeRestrict z,hz⟩
  have hfull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype :=
    (hFull.map_comp hφ).range_subtype
  have hK := alternating_wreath_sign_kernel_rank_le ρ Subtype.val_injective hFull φ hr k
  have hsw : s ≤ w := by simpa only [Nat.card_fin] using hB.card_blockSystem_lt_card.le
  have hle : (Group.rank f.ker:ℝ) ≤ ε/2*w := by
    apply le_trans _ hlog
    have h' : Group.rank f.ker ≤ 8*(Nat.log 2 (w+1)+1) := by
      have hc : Group.rank f.ker ≤ 8*(Nat.log 2 (s+1)+1) := by
        simpa only [f,Nat.card_fin,s] using hK
      exact hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.log_mono_right (Nat.add_le_add_right hsw 1)) 1))
    exact_mod_cast h'
  have hsign : (Group.rank f.range:ℝ) ≤ Group.rank Q+ε/2*w := by
    by_cases hs : S ≤ s
    · exact (hS s hs f.range M Q hB.finTopGroup_pretransitive hM f.range.subtype
        Subtype.val_injective ht hfull).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hsw) (by positivity)))
    · have hb := sign_wreath_rank_le_top_add_degree f.range.subtype Subtype.val_injective ht hM
      have hs' : (s:ℝ) ≤ S := by exact_mod_cast (show s≤S by omega)
      have he : (S:ℝ)/(ε/2) ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
      have hs'' := hs'.trans ((div_le_iff₀ (show 0 < ε/2 by positivity)).mp he)
      have hc : Group.rank f.range ≤ Group.rank Q+s := by simpa only [Nat.card_fin] using hb
      have hcr : (Group.rank f.range:ℝ) ≤ Group.rank Q+(s:ℝ) := by exact_mod_cast hc
      exact hcr.trans (add_le_add le_rfl (by linarith only [hs'']))
  have hRankTop : Group.rank Q = Group.rank (MulAction.toPermHom U (blockSystem U B)).range :=
    (Group.rank_congr (numberedGroupEquiv (inducedGroup U (blockSystem U B))
      (Finite.equivFin (blockSystem U B)))).symm
  have hrL : (Group.rank L:ℝ) ≤ (Group.rank f.ker:ℝ)+Group.rank f.range := by
    exact_mod_cast rank_le_rank_ker_add_rank_range f
  rw [hRank] at hrL
  rw [← hRankTop]
  linarith only [hrL,hle,hsign]

end Erdos1162

/-- info: 'Erdos1162.natural_alternating_block_rank_increment_of_commutative_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.natural_alternating_block_rank_increment_of_commutative_layers
