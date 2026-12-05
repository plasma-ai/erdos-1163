module

public import Erdos1162.ConjugationRepresentation
public import Erdos1162.MinimalNormalSubgroup
public import Erdos1162.EvenPrimitivePredecessor
public import Erdos1162.EvenRemainderAssembly
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Primitive actions on six points in even degree

`HasPrimitiveSixAction H` says that `H` induces a primitive action on six marked labels. Such an
action has a nonabelian minimal normal subgroup, and `fixed_primitive_six_even_row` shows that, for
each fixed primitive action, the family ratio of subgroups inducing it is eventually at most
`C·2^(-n/16)/n` times the earlier total ratios in even degree. Summing over the finitely many
actions gives `primitive_six_even_forward` and the even polynomial forward bound
`primitive_six_even_polynomial`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

/-- A subgroup induces a primitive action on six marked labels. -/
def HasPrimitiveSixAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 6)), IsPreprimitive U (Fin 6) ∧ ∃ u, InducesLocalAction H u U

private theorem primitive_six_minimal_normal_not_commutative
    (U : Subgroup (Perm (Fin 6))) (hU : IsPreprimitive U (Fin 6))
    (M : Subgroup U) [M.Normal] (hM : M ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) :
    ¬ IsMulCommutative M := by
  intro hcomm
  let : IsMulCommutative M := hcomm
  let : IsPreprimitive U (Fin 6) := hU
  have hfixed : fixedPoints M (Fin 6) ≠ Set.univ := by
    intro hf
    apply hM
    refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_
    apply eq_of_smul_eq_smul (α := Fin 6)
    intro x
    have hx : x ∈ fixedPoints M (Fin 6) := by rw [hf]; exact Set.mem_univ x
    simpa only [subgroup_smul_def,one_smul] using (mem_fixedPoints.mp hx) (⟨g,hg⟩ : M)
  let : IsPretransitive M (Fin 6) := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let f (g : M) := g • (0 : Fin 6)
  have hf : Function.Injective f := by
    intro a b h
    apply eq_of_smul_eq_smul (α := Fin 6)
    intro x
    obtain ⟨g,rfl⟩ := exists_smul_eq M (0 : Fin 6) x
    calc
      a • g • (0 : Fin 6) = g • f a := by
        rw [← mul_smul, mul_comm' a g, mul_smul]
      _ = g • f b := congrArg (g • ·) h
      _ = b • g • (0 : Fin 6) := by
        symm
        rw [← mul_smul, mul_comm' b g, mul_smul]
  have hcard : Nat.card M = 6 :=
    (Nat.card_eq_of_bijective f ⟨hf,exists_smul_eq M (0 : Fin 6)⟩).trans (Nat.card_fin 6)
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal M hM hmin
  replace hpow : ∀ a : M, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [hcard]; decide)
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := M) 3 (by rw [hcard]; decide)
  have ha' : 2 ∣ p := ha ▸ orderOf_dvd_iff_pow_eq_one.mpr (hpow a)
  have hb' : 3 ∣ p := hb ▸ orderOf_dvd_iff_pow_eq_one.mpr (hpow b)
  rcases (Nat.dvd_prime hp).mp ha' with h | h <;>
    rcases (Nat.dvd_prime hp).mp hb' with h' | h' <;> omega

/-- A fixed primitive action on six labels satisfies an exponentially
decaying forward row in even ambient degree. -/
theorem fixed_primitive_six_even_row (U : Subgroup (Perm (Fin 6)))
    (hU : IsPreprimitive U (Fin 6)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        C*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  let : IsPreprimitive U (Fin 6) := hU
  let : Nontrivial U := by
    obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 6) 1
    exact ⟨⟨g,1,fun h => (by decide : (0 : Fin 6) ≠ 1) (by simpa only [h,one_smul] using hg)⟩⟩
  let S : Set (Subgroup U) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨M,hM,hminimal⟩ := S.toFinite.exists_minimal
    (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  let : M.Normal := hM.1
  have hmin (K : Subgroup U) (hK : K.Normal) (hKM : K ≤ M) : K = ⊥ ∨ K = M := by
    by_cases h : K = ⊥
    · exact Or.inl h
    · exact Or.inr (le_antisymm hKM (hminimal ⟨hK,h⟩ hKM))
  exact primitive_nonabelian_minimal_normal_even_ambient_row U hU 0 M hmin
    (primitive_six_minimal_normal_not_commutative U hU M hM.2 hmin)

/-- Summing the fixed rows over the finite menu retains exponential decay. -/
theorem primitive_six_even_forward :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n HasPrimitiveSixAction ≤
        C*(2:ℝ)^(-(1/16:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  let T := {U : Subgroup (Perm (Fin 6)) // IsPreprimitive U (Fin 6)}
  let : Fintype T := Fintype.ofFinite _
  let Marked (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose C hC hrow using fun t : T => fixed_primitive_six_even_row t.val t.property
  refine ⟨∑ t, C t,Finset.sum_nonneg (fun t _ => hC t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn he
  let Src := {H : Subgroup (Perm (Fin n)) // HasPrimitiveSixAction H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Marked t H}
  have hmark (H : Src) : ∃ t : T, Marked t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hinj : Function.Injective mark := fun H J h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hinj
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t he)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

theorem primitive_six_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasPrimitiveSixAction H) := by
  obtain ⟨C,hC,hrow⟩ := primitive_six_even_forward
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hC
    (by norm_num : (0:ℝ) < 1/16) hrow

/-- info: 'Erdos1162.fixed_primitive_six_even_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_primitive_six_even_row

/-- info: 'Erdos1162.primitive_six_even_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_six_even_forward

/-- info: 'Erdos1162.primitive_six_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_six_even_polynomial

end Erdos1162
