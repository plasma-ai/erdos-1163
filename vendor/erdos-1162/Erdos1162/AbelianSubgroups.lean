module

public import Erdos1162.AbelianOrbitParameters
public import Erdos1162.AbelianSubgroupCount
public import Erdos1162.MixedAbelianOrbitBudget
public import Erdos1162.OctetFactorialReserve
public import Erdos1162.OrbitImageCount
public import Erdos1162.RemainderCount
import Mathlib.Data.SetLike.Fintype

/-!
# Abelian subgroups of the symmetric group are negligible

Defines `abelianSubgroupCount n`, the number of commutative subgroups of `S_n`, and bounds it
through orbit labels, bad points and the binary and odd parameters of the orbit product
(`abelianSubgroupCount_le_orbit_budget`). The count is `o` of `subgroupCountBenchmark n`
(`abelianSubgroupCount_div_benchmark_tendsto`), so a uniformly chosen subgroup is abelian with
probability tending to zero (`abelian_subgroup_fraction_tendsto_zero`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- Number of abelian subgroups of the symmetric group on the numbered points. -/
noncomputable def abelianSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsMulCommutative H}

private theorem scaled_sum_le {I : Type*} [Fintype I] (cost : I → ℕ) (s k U : ℕ)
    (hcard : Nat.card I ≤ k) (h : ∀ i, s * k * cost i ≤ U) : s * ∑ i, cost i ≤ U := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr hne =>
    obtain ⟨j, hj⟩ := Finite.exists_max cost
    have hsum : ∑ i, cost i ≤ Nat.card I * cost j := calc
      _ ≤ ∑ _i : I, cost j := Finset.sum_le_sum (fun i _ => hj i)
      _ = _ := by simp [Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_right _ hcard))).trans (by
      simpa only [Nat.mul_assoc] using h j)

open AbelianOrbit in
theorem abelianSubgroupCount_le_orbit_budget {n U : ℕ} (hn : 0 < n)
    (budget : ∀ b ≤ n, ∀ a : ℕ, 16*a+b ≤ 8*n →
      (n+1) * (2^n * n^(n-(n-b)/4)) *
      (2^(24*n) * n^(b * Nat.log 2 n)) *
      (((a+1) * 2^((a+1)^2/4)) *
       (((n-2*a)/3+2)*3^(((n-2*a)/3+2)^2/4))) ≤ U) :
    abelianSubgroupCount n ≤ U := by
  classical
  let Label (b : Fin (n+1)) := {f : Fin n → Fin n // IsOrbitLabel f ∧ badPointCount f = b.val}
  let Valid (f : Fin n → Fin n) := {c : ComponentChoices f //
    IsMulCommutative (ImageProduct c) ∧ ∀ i, Nat.card (c i).val ≤ max 1 (Nat.card (Fiber f i))}
  let T (b : Fin (n+1)) (f : Label b) (c : Valid f.val) := Subgroup (ImageProduct c.val)
  let C := (b : Fin (n+1)) × (f : Label b) × (c : Valid f.val) × T b f c
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // IsMulCommutative H}
  have hcov (x : A) : ∃ (b : Fin (n+1)) (f : Label b) (c : Valid f.val), x.val ≤ (imageRealize c.val).range := by
    let := x.property
    obtain ⟨f, c, hf, hc, hi, hh⟩ := exists_abelian_images hn x.val
    exact ⟨⟨badPointCount f, Nat.lt_succ_of_le (badPointCount_le f)⟩, ⟨f,hf,rfl⟩, ⟨c,hc,hi⟩, hh⟩
  choose b f c hc using hcov
  let e (x : A) : C := ⟨b x, f x, c x, x.val.comap (imageRealize (c x).val)⟩
  let d (y : C) := y.2.2.2.map (imageRealize y.2.2.1.val)
  have hd (x : A) : d (e x) = x.val := Subgroup.map_comap_eq_self (hc x)
  have hinj : Function.Injective e := fun x y h =>
    Subtype.ext ((hd x).symm.trans ((congrArg d h).trans (hd y)))
  apply (Nat.card_le_card_of_injective e hinj).trans
  change Nat.card ((b : Fin (n+1)) × (f : Label b) × (c : Valid f.val) × T b f c) ≤ U
  simp only [Nat.card_sigma]
  have hh (i : Fin (n+1)) : (n+1) * (∑ f : Label i, ∑ c : Valid f.val, Nat.card (T i f c)) ≤ U := by
    apply scaled_sum_le _ _ (2^n * n^(n-(n-i.val)/4)) _ (card_idempotent_labels_with_bad_count hn i.val)
    intro f
    have hf : Nat.card (Valid f.val) ≤ 2^(24*n) * n^(i.val * Nat.log 2 n) := by
      apply (Finite.card_subtype_le _).trans
      simpa only [f.property.2] using componentChoices_card_bound f.val
    apply scaled_sum_le _ _ _ _ hf
    intro c
    let _ := c.property.1
    obtain ⟨a,u,he,ho,hA,hU⟩ := exists_mixed_orbit_parameters f.val (fun j => (c.val j).val) c.property.2
    have hK := card_subgroups_abelian_le a ((n-2*a)/3+1) u he ho hU
    have ha : 16*a+i.val ≤ 8*n := by simpa only [f.property.2] using hA
    exact (Nat.mul_le_mul_left _ hK).trans (budget i.val (Nat.le_of_lt_succ i.isLt) a ha)
  simpa only [Nat.one_mul] using (scaled_sum_le
    (fun i : Fin (n+1) => ∑ f : Label i, ∑ c : Valid f.val, Nat.card (T i f c))
    1 (n+1) U (by simp) (fun i => by simpa only [Nat.one_mul] using hh i))


/-- All abelian permutation subgroups, counting every conjugate in the original
symmetric group, have negligible mass relative to the configuration benchmark. -/
theorem abelianSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (abelianSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply subgroupCount_tendsto_of_octet_profile 40
  filter_upwards [eventually_ge_atTop 1, eventually_mixedAbelian_orbit_budget] with n hn hb
  apply abelianSubgroupCount_le_orbit_budget hn
  intro B hB a ha
  simpa only [Nat.mul_assoc] using hb a B hB ha

/-- A subgroup chosen uniformly among the actual subgroups is abelian with probability
tending to zero. -/
theorem abelian_subgroup_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => IsMulCommutative H)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _ abelianSubgroupCount_div_benchmark_tendsto

end Erdos1162
