module

public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.CoreGeneratedSubgroups
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse count of orbit-bounded subgroups

`HasOrbitCutoff.mono` passes the orbit cutoff to subgroups. `SolubleGeneration C D` and
`NilpotentGeneration C K` bound the extra generators over a soluble subgroup and, in a soluble
group, over a nilpotent subgroup by `D (Nat.log 2 (b + 2) + 1)` and `K · Nat.sqrt (2b)`,
respectively. Assuming both, `finite_count` compares the orbit-bounded count with its nilpotent
part, and `coarse_of_nilpotent` turns the nilpotent count bound `2^(b²/16 + A b log₂(b + 2))` into
the full bound `2^((1/16 + δ)b²)` for every `δ > 0` and all large `b`.
-/

@[expose] public section

set_option autoImplicit false
open Equiv Filter MulAction
namespace Erdos1162

/-- The orbit cutoff passes from a subgroup to its subgroups: each orbit of `G ≤ H` lies in the
orbit of `H` through the same point. -/
theorem HasOrbitCutoff.mono {n T : ℕ} {G H : Subgroup (Perm (Fin n))} (hH : HasOrbitCutoff T H)
    (hGH : G ≤ H) : HasOrbitCutoff T G := by
  intro x
  have hsub : orbit G x ⊆ orbit H x := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨g.val, hGH g.property⟩, rfl⟩
  exact (Nat.card_mono (Set.toFinite _) hsub).trans_lt (hH x)

namespace BoundedOrbitCount

abbrev Family (C b : ℕ) := {G : Subgroup (Perm (Fin b)) // HasOrbitCutoff C G}

/-- The orbit-bounded soluble subgroups `𝒮_T(b)` of `S_b`. -/
abbrev SolubleOrbitFamily (C b : ℕ) :=
  {G : Subgroup (Perm (Fin b)) // Group.IsSolvable G ∧ HasOrbitCutoff C G}

/-- The orbit-bounded nilpotent subgroups `𝒩_T(b)` of `S_b`. -/
abbrev NilpotentOrbitFamily (C b : ℕ) :=
  {G : Subgroup (Perm (Fin b)) // Group.IsNilpotent G ∧ HasOrbitCutoff C G}

/-- A soluble source has a nilpotent subgroup over which the displayed
number of elements generates the original source. -/
def NilpotentGeneration (C K : ℕ) : Prop :=
  ∀ (b : ℕ) (G : Subgroup (Perm (Fin b))), Group.IsSolvable G → HasOrbitCutoff C G →
    ∃ (N : Subgroup G) (S : Finset G), Group.IsNilpotent N ∧ S.card ≤ K*Nat.sqrt (2*b) ∧
      Subgroup.closure ((S : Set G) ∪ N) = ⊤

/-- Generating an orbit-bounded subgroup over one soluble subgroup requires
at most a cutoff-dependent multiple of the logarithm of the degree. -/
def SolubleGeneration (C D : ℕ) : Prop :=
  ∀ (b : ℕ) (G : Subgroup (Perm (Fin b))), HasOrbitCutoff C G →
    ∃ (K : Subgroup G) (S : Finset G), Group.IsSolvable K ∧ S.card ≤ D*(Nat.log 2 (b+2)+1) ∧
      Subgroup.closure ((S : Set G) ∪ K) = ⊤

/-- Generation of `H` over a core `K ≤ H` and a finite set `S ⊆ H`, read in the ambient group. -/
private theorem exists_eq_closure_of_closure_eq_top {G : Type*} [Group G] {H : Subgroup G}
    {K : Subgroup H} {S : Finset H} {l : ℕ} (hS : S.card ≤ l)
    (hgen : Subgroup.closure ((S : Set H) ∪ K) = ⊤) :
    ∃ T : Set G, T.ncard ≤ l ∧ H = Subgroup.closure ((K.map H.subtype : Set G) ∪ T) := by
  have h := congrArg (Subgroup.map H.subtype) hgen
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
    Set.image_union] at h
  refine ⟨H.subtype '' S, (Set.ncard_image_le S.finite_toSet).trans
    ((Set.ncard_coe_finset S).trans_le hS), ?_⟩
  rw [Subgroup.coe_map, Set.union_comm, h]

theorem finite_count (C D K b : ℕ) (hg : SolubleGeneration C D) (hn : NilpotentGeneration C K) :
    Nat.card (Family C b) ≤ Nat.card (NilpotentOrbitFamily C b) *
      b.factorial^(D*(Nat.log 2 (b+2)+1) + K*Nat.sqrt (2*b)) := by
  have ha : Nat.card (Family C b) ≤ Nat.card (SolubleOrbitFamily C b) *
      b.factorial^(D*(Nat.log 2 (b+2)+1)) := by
    have h := card_le_card_mul_card_pow_of_eq_closure (⊤ : Subgroup (Perm (Fin b)))
      {J | Group.IsSolvable J ∧ HasOrbitCutoff C J} (D*(Nat.log 2 (b+2)+1))
      (H := fun x : Family C b => x.val) Subtype.val_injective (fun _ => le_top)
    rw [Subgroup.card_top,Nat.card_perm,Nat.card_fin] at h
    apply h
    intro x
    obtain ⟨K,S,hK,hS,hgen⟩ := hg b x.val x.property
    let : Group.IsSolvable K := hK
    refine ⟨K.map x.val.subtype,⟨?_,x.property.mono (Subgroup.map_subtype_le _)⟩,
      exists_eq_closure_of_closure_eq_top hS hgen⟩
    exact Group.isSolvable_of_isSolvable_injective
      (f := (K.equivMapOfInjective x.val.subtype Subtype.val_injective).symm.toMonoidHom)
      (K.equivMapOfInjective x.val.subtype Subtype.val_injective).symm.injective
  have hb : Nat.card (SolubleOrbitFamily C b) ≤ Nat.card (NilpotentOrbitFamily C b) *
      b.factorial^(K*Nat.sqrt (2*b)) := by
    have h := card_le_card_mul_card_pow_of_eq_closure (⊤ : Subgroup (Perm (Fin b)))
      {J | Group.IsNilpotent J ∧ HasOrbitCutoff C J} (K*Nat.sqrt (2*b))
      (H := fun x : SolubleOrbitFamily C b => x.val) Subtype.val_injective (fun _ => le_top)
    rw [Subgroup.card_top,Nat.card_perm,Nat.card_fin] at h
    apply h
    intro x
    obtain ⟨K,S,hK,hS,hgen⟩ := hn b x.val x.property.1 x.property.2
    let : Group.IsNilpotent K := hK
    refine ⟨K.map x.val.subtype,⟨?_,x.property.2.mono (Subgroup.map_subtype_le _)⟩,
      exists_eq_closure_of_closure_eq_top hS hgen⟩
    exact Group.nilpotent_of_mulEquiv (K.equivMapOfInjective x.val.subtype Subtype.val_injective)
  apply ha.trans ((Nat.mul_le_mul_right _ hb).trans_eq ?_)
  rw [pow_add]
  ring

/-- Any fixed multiple of the squared binary log is eventually below the degree. -/
private theorem eventually_log_square (D : ℕ) :
    ∀ᶠ w : ℕ in atTop, D * (Nat.log 2 w + 1)^2 ≤ w := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).eventually_lt_const (show (0:ℝ) < 1/(4*(D+1)) by positivity))
  filter_upwards [eventually_ge_atTop (2^(j+1) : ℕ)] with w hw
  have hwpos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw
  let l := Nat.log 2 w
  have hl : j+1 ≤ l := (Nat.le_log_iff_pow_le (by decide) hwpos.ne').mpr hw
  have h := hj l (by omega)
  change (l:ℝ)^2 / 2^l < 1 / (4*((D:ℝ)+1)) at h
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^l) (by positivity)).mp h
  have hnat : 4*(D+1)*l^2 ≤ 2^l := by exact_mod_cast (by linarith : (4*((D:ℝ)+1))*(l:ℝ)^2 ≤ 2^l)
  apply le_trans _ (Nat.pow_log_le_self 2 hwpos.ne')
  change D * (l+1)^2 ≤ 2^l
  apply le_trans _ hnat
  have hsq : (l+1)^2 ≤ 4*l^2 := by nlinarith only [hl, Nat.mul_le_mul hl hl, Nat.zero_le j, Nat.zero_le (j*j)]
  nlinarith only [Nat.mul_le_mul_left D hsq, Nat.zero_le (l*l)]

private theorem log_le_scaled_sqrt (u : ℝ) (hu : 0 < u) :
    ∀ᶠ b : ℕ in atTop, ((Nat.log 2 (b+2)+1:ℕ):ℝ) ≤ u*Real.sqrt b := by
  let T := ⌈2/u^2⌉₊
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_log_square T)
  filter_upwards [eventually_ge_atTop (max N 2)] with b hb
  let L := Nat.log 2 (b+2)+1
  have hn : T*L^2 ≤ b+2 := hN _ (by omega)
  have hcast : (T:ℝ)*(L:ℝ)^2 ≤ (b:ℝ)+2 := by exact_mod_cast hn
  have ht := (div_le_iff₀ (sq_pos_of_pos hu)).mp (Nat.le_ceil (2/u^2))
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hs := Real.sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  change (L:ℝ) ≤ u*Real.sqrt b
  have hmul := mul_le_mul_of_nonneg_right hcast (sq_nonneg u)
  have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg (L:ℝ))
  have hh := mul_le_mul_of_nonneg_right hb₂ (sq_nonneg u)
  have hsq : (L:ℝ)^2 ≤ (u*Real.sqrt b)^2 := by
    rw [mul_pow,hs]
    dsimp only [T] at hmul
    nlinarith only [hmul,ht',hh]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

theorem coarse_of_nilpotent (C D K : ℕ) (hg : SolubleGeneration C D) (hn : NilpotentGeneration C K) (A : ℝ) (hA : 0 ≤ A)
    (hnil : ∀ b : ℕ, (Nat.card (NilpotentOrbitFamily C b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 (b+2))) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, (Nat.card (Family C b):ℝ) ≤ (2:ℝ)^((1/16+δ)*(b:ℝ)^2) := by
  let V : ℝ := A + D + 2*K + 1
  have hv : 0 < V := by dsimp [V]; positivity
  let u := min 1 (δ/V)
  have hu : 0 < u := lt_min zero_lt_one (div_pos hδ hv)
  have hu₁ : u ≤ 1 := min_le_left ..
  have huδ : u*V ≤ δ := (le_div_iff₀ hv).mp (min_le_right ..)
  filter_upwards [log_le_scaled_sqrt u hu,eventually_ge_atTop 2] with b hL hb
  let L := Nat.log 2 (b+2)+1
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hnat : b+2 ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hlb : Real.logb 2 ((b:ℝ)+2) ≤ L := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hfact : b.factorial ≤ 2^(b*L) := by
    apply b.factorial_le_pow.trans
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by omega : b ≤ 2^L) b
  let t := D*L+K*Nat.sqrt (2*b)
  have h := (finite_count C D K b hg hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfact t))
  have h' : (Nat.card (Family C b):ℝ) ≤ (Nat.card (NilpotentOrbitFamily C b):ℝ)*
      (2:ℝ)^((b*L)*t : ℕ) := by
    rw [pow_mul]
    exact_mod_cast h
  apply h'.trans ((mul_le_mul_of_nonneg_right (hnil b) (by positivity)).trans ?_)
  rw [← Real.rpow_natCast (2:ℝ) (b*L*t),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hs := Real.sq_sqrt (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  have hs₂ : ((Nat.sqrt (2*b):ℕ):ℝ) ≤ 2*Real.sqrt b := by
    have hq : ((Nat.sqrt (2*b):ℕ):ℝ)^2 ≤ 2*(b:ℝ) := by
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le (2*b)
    nlinarith [Real.sqrt_nonneg (b:ℝ)]
  have hsb : Real.sqrt (b:ℝ) ≤ b := by nlinarith [sq_nonneg ((b:ℝ)-1),Real.sqrt_nonneg (b:ℝ)]
  change (L:ℝ) ≤ u*Real.sqrt b at hL
  have hLs : (L:ℝ) ≤ Real.sqrt b := hL.trans (by simpa using mul_le_mul_of_nonneg_right hu₁ (Real.sqrt_nonneg _))
  have ht : (t:ℝ) ≤ ((D:ℝ)+2*K)*Real.sqrt b := by
    dsimp only [t]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hLs (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_left hs₂ (Nat.cast_nonneg K)]
  have htL := mul_le_mul hL ht (Nat.cast_nonneg t) (by positivity)
  have hlog := hlb.trans (hL.trans (mul_le_mul_of_nonneg_left hsb hu.le))
  have hh : A*Real.logb 2 ((b:ℝ)+2) + (L:ℝ)*t ≤ δ*b := by
    dsimp only [V] at huδ
    nlinarith only [mul_le_mul_of_nonneg_left hlog hA,htL,
      congrArg (fun z : ℝ => u*((D:ℝ)+2*K)*z) hs,
      mul_le_mul_of_nonneg_right huδ (Nat.cast_nonneg b),mul_nonneg hu.le (Nat.cast_nonneg b)]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg b)]

end BoundedOrbitCount
end Erdos1162

/-- info: 'Erdos1162.BoundedOrbitCount.coarse_of_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BoundedOrbitCount.coarse_of_nilpotent
