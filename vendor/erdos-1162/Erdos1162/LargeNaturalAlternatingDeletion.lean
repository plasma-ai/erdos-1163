module

public import Erdos1162.LargeOrbitRecurrence
public import Erdos1162.CenterlessKernelLifting
import Erdos1162.AbelianOrbitBudget
import Erdos1162.TransitiveGeneration
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Deletion of large natural alternating orbits

For `w ≥ 5` and `A_w ≤ U ≤ S_w`, the sign quotient on two labels compares orbit quotient maps up to
the factor `2(1 + b(b+1)(w!)^4)·w!` (`large_natural_alternating_quotient_comparison`). Defines
`HasNaturalAlternatingAction`, and shows that for large `w` its family ratio at degree `b + w` is at
most `2^{-w(b+w)/256}` times the total ratio at `b + 2`
(`large_natural_alternating_orbit_deletion`), and that summing over large supports bounds the family
ratio, for all large `n`, by `2^{-n/256}/n` times the sum of earlier total ratios
(`large_natural_alternating_orbit_recurrence`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem alternating_automorphism_card_le {w : ℕ} (hw : 5 ≤ w) :
    Nat.card (MulAut (alternatingGroup (Fin w))) ≤ w.factorial^4 := by
  classical
  let A := alternatingGroup (Fin w)
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let x : Fin w := ⟨0,by omega⟩
  let r := finRotate w
  let s := Equiv.swap x (r x)
  have hgen : Subgroup.closure ({r,s} : Set (Perm (Fin w))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
      (support_finRotate_of_le (by omega)) x
  have hrank : Group.rank (Perm (Fin w)) ≤ 2 := by
    have h := Group.rank_le (S := {r,s}) (by simpa using hgen)
    exact h.trans ((Finset.card_insert_le ..).trans (by simp))
  have hrankA : Group.rank A ≤ 4 := by
    have h := A.rank_le_index_mul_rank
    rw [show A.index = 2 from alternatingGroup.index_eq_two] at h
    omega
  obtain ⟨T,hT,hgenT⟩ := Group.rank_spec A
  let f (g : MulAut A) (x : T) : A := g x
  have hi : Function.Injective f := by
    intro g h he
    have hgh : g.toMonoidHom = h.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense hgenT (fun a ha => congrFun he ⟨a,ha⟩)
    exact MulEquiv.ext fun a => DFunLike.congr_fun hgh a
  calc
    _ ≤ Nat.card A ^ Group.rank A := by
      simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α := ↥T),Fintype.card_coe,hT] using
        Nat.card_le_card_of_injective f hi
    _ ≤ w.factorial^4 := by
      have hA : Nat.card A ≤ w.factorial := by
        simpa only [Nat.card_perm,Nat.card_fin] using A.card_le_card_group
      exact (Nat.pow_le_pow_left hA _).trans (Nat.pow_le_pow_right (Nat.factorial_pos _) hrankA)

private theorem simple_normal_card_le_two (G : Type) [Group G] [Finite G] [IsSimpleGroup G] :
    Nat.card {N : Subgroup G // N.Normal} ≤ 2 := by
  classical
  let A := {N : Subgroup G // N.Normal}
  let f (x : A) := x.val = ⊥
  let encode (x : A) : Bool := decide (f x)
  have hi : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    let : x.val.Normal := x.property
    let : y.val.Normal := y.property
    have he : f x ↔ f y := by simpa only [encode,decide_eq_decide] using h
    rcases Subgroup.Normal.eq_bot_or_eq_top x.val with hx | hx
    · exact hx.trans (he.mp hx).symm
    · rcases Subgroup.Normal.eq_bot_or_eq_top y.val with hy | hy
      · exact (he.mpr hy).trans hy.symm
      · exact hx.trans hy.symm
  simpa [Nat.card_eq_fintype_card (α := Bool)] using Nat.card_le_card_of_injective encode hi

/-- The sign quotient on two labels preserves all the exterior comparison
fibres up to a uniform polynomial in the exterior degree and the local order. -/
theorem large_natural_alternating_quotient_comparison {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    ∃ L : Subgroup (Perm (Fin 2)), ∀ b (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        (2*(1+b*(b+1)*w.factorial^4)*w.factorial)*Nat.card (OrbitQuotientMap J L) := by
  classical
  let A := alternatingGroup (Fin w)
  let E := A.subgroupOf U
  let Q := U ⧸ E
  let π := QuotientGroup.mk' E
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa using hw)
  have hker : π.ker = E := QuotientGroup.ker_mk' E
  let e : π.ker ≃* A :=
    (MulEquiv.subgroupCongr hker).trans (Subgroup.subgroupOfEquivOfLe hU)
  let : IsSimpleGroup π.ker := e.isSimpleGroup
  have hQ : Nat.card Q ≤ 2 := by
    change Nat.card (U ⧸ E) ≤ 2
    rw [← Subgroup.index_eq_card]
    exact Nat.le_of_dvd (by decide) (alternatingGroup.index_eq_two (α := Fin w) ▸ Subgroup.relIndex_dvd_index_of_le hU)
  let i : Q ↪ Fin 2 := (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hQ)).some
  let f := (Perm.viaEmbeddingHom i).comp (MulAction.toPermHom Q Q)
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp MulAction.toPerm_injective
  refine ⟨f.range,fun b J => ?_⟩
  let : IsCenterless A :=
    ⟨alternatingGroup.center_eq_bot (by simpa using (show 4 ≤ w by omega))⟩
  let F (_ : Unit) : Type := A
  let s : π.ker ≃* ∀ i, F i := e.trans (MulEquiv.piUnique F).symm
  have h := card_orbitQuotientMap_le_of_ker_mulEquiv_pi J (QuotientGroup.mk'_surjective E) s
    (fun _ => alternating_automorphism_card_le hw)
  have hK : Nat.card π.ker ≤ w.factorial := by
    rw [Nat.card_congr e.toEquiv]
    simpa only [Nat.card_perm,Nat.card_fin] using A.card_le_card_group
  have hrank : Group.rank Q ≤ 1 :=
    (rank_le_natLog_card Q).trans ((Nat.log_mono_right hQ).trans (by decide))
  have hp : Nat.card π.ker ^ Group.rank Q ≤ w.factorial := by
    have h₁ := Nat.pow_le_pow_right (Nat.card_pos (α := π.ker)) hrank
    exact h₁.trans (by simpa only [pow_one] using hK)
  rw [Nat.card_unique (α := Unit),pow_one,
    orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (simple_normal_card_le_two π.ker)) hp))

/-- A natural alternating or symmetric group appears on the indicated support. -/
def HasNaturalAlternatingAction {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin w)), alternatingGroup (Fin w) ≤ U ∧ ∃ u, InducesLocalAction H u U

/-- Natural alternating and symmetric local actions of sufficiently large
degree all delete to the sign quotient on two labels. -/
theorem large_natural_alternating_orbit_deletion :
    ∀ᶠ w : ℕ in atTop, ∀ b : ℕ, subgroupFamilyRatio (b+w) (HasNaturalAlternatingAction w) ≤
      (2:ℝ)^(-(w:ℝ)*(b+w)/256)*subgroupFamilyRatio (b+2) (fun _ => True) := by
  classical
  filter_upwards [large_width_marked_count_ratio,eventually_ge_atTop (2^20 : ℕ)] with w hrow hw
  intro b
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let A := Finset.univ.filter (fun U : Subgroup (Perm (Fin w)) => alternatingGroup (Fin w) ≤ U)
  let D := 2*(1+b*(b+1)*w.factorial^4)*w.factorial
  have hA : A.card ≤ 2 := by
    have hs : A ⊆ {alternatingGroup (Fin w),⊤} := by
      intro U hU
      have hd : U.index ∣ 2 := alternatingGroup.index_eq_two (α := Fin w) ▸
        Subgroup.index_dvd_of_le (Finset.mem_filter.mp hU).2
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h₁ | h₂
      · simp [Subgroup.index_eq_one.mp h₁]
      · simp [Perm.eq_alternatingGroup_of_index_eq_two h₂]
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans (by simp))
  let n := b+w
  let l := Nat.log 2 n+1
  have hl : n ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have hf : w.factorial ≤ 2^(l*w) := by
    rw [pow_mul]
    exact w.factorial_le_pow.trans (Nat.pow_le_pow_left ((show w ≤ n by dsimp [n]; omega).trans hl) _)
  have hb : b*(b+1) ≤ 2^(2*l) := by
    rw [mul_comm 2,pow_mul,pow_two]
    exact Nat.mul_le_mul ((show b ≤ n by dsimp [n]; omega).trans hl)
      ((show b+1 ≤ n by dsimp [n]; omega).trans hl)
  have hbody : 1+b*(b+1)*w.factorial^4 ≤ 2^(1+(4*w+2)*l) := by
    have h : b*(b+1)*w.factorial^4 ≤ 2^((4*w+2)*l) := by
      apply (Nat.mul_le_mul hb (Nat.pow_le_pow_left hf 4)).trans_eq
      rw [← pow_mul,← pow_add]
      congr 1
      ring
    rw [pow_add,pow_one,two_mul]
    exact Nat.add_le_add (Nat.succ_le_of_lt (Nat.two_pow_pos _)) h
  have hcost : A.card*D ≤ 2^(3+(5*w+2)*l) := by
    calc
      _ ≤ 2*(2*2^(1+(4*w+2)*l)*2^(l*w)) := Nat.mul_le_mul hA
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbody) hf)
      _ = 2^1*2^1*2^(1+(4*w+2)*l)*2^(l*w) := by norm_num; ring
      _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; ring
  have hlog : 2000*l^2 ≤ n := log_square_le_of_large (by dsimp [n]; omega)
  have hl₂ : 2 ≤ l := by
    have h : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide)
      (show n ≠ 0 by dsimp [n]; omega)).mpr (by dsimp [n]; omega)
    dsimp [l]
    omega
  have hlinear : 3072*l ≤ n := by
    nlinarith only [hlog,Nat.mul_le_mul_right l hl₂,Nat.zero_le l]
  have hbits : 3+(5*w+2)*l ≤ 6*w*l := by
    have hl₃ : 3 ≤ (w-2)*l := by
      exact (show 3 ≤ (3:ℕ)*2 by decide).trans (Nat.mul_le_mul (by omega) hl₂)
    have he : w-2+2 = w := by omega
    nlinarith only [hl₃,Nat.mul_le_mul_left l he.le,Nat.mul_le_mul_left l he.ge]
  have hbits' : 512*(3+(5*w+2)*l) ≤ w*n := by
    exact (Nat.mul_le_mul_left 512 hbits).trans (by
      convert Nat.mul_le_mul_right w hlinear using 1 <;> ring)
  have hbudget : ((A.card*D : ℕ):ℝ) ≤ (2:ℝ)^((w:ℝ)*(b+w)/512) := by
    calc
      _ ≤ (2:ℝ)^(3+(5*w+2)*l : ℕ) := by exact_mod_cast hcost
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<512)).mpr
        have h : (512:ℝ)*((3+(5*w+2)*l : ℕ):ℝ) ≤ (w:ℝ)*(n:ℝ) := by exact_mod_cast hbits'
        simpa only [mul_comm _ (512:ℝ),n,Nat.cast_add] using h
  have hcompare : ∀ U ∈ A, ∃ L : Subgroup (Perm (Fin 2)), ∀ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J U) ≤ D*Nat.card (OrbitQuotientMap J L) := by
    intro U hU
    obtain ⟨L,hL⟩ := large_natural_alternating_quotient_comparison (by omega) U (Finset.mem_filter.mp hU).2
    exact ⟨L,hL b⟩
  simpa only [subgroupFamilyRatio,HasNaturalAlternatingAction,HasLocalActionIn,
    A,Finset.mem_filter,Finset.mem_univ,true_and] using
      hrow b 2 (A.card*D) _ (by omega) hbudget (card_compared_local_actions_le A hcompare)

/-- Sum the natural alternating and symmetric row over large supports. -/
theorem large_natural_alternating_orbit_recurrence :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasNaturalAlternatingAction w H) ≤
        (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  simpa only [one_mul] using large_width_recurrence (C := 1)
    (fun _ w => HasNaturalAlternatingAction w) (fun _ => 2) (by norm_num) (by
      filter_upwards [large_natural_alternating_orbit_deletion,eventually_ge_atTop 3] with w hrow hw
      exact ⟨by omega,fun b => by simpa only [one_mul] using hrow b⟩)

end Erdos1162

/-- info: 'Erdos1162.large_natural_alternating_orbit_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_natural_alternating_orbit_recurrence
