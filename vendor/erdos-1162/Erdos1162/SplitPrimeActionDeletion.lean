module

public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.FiveCycleQuotient
public import Erdos1162.NormalPrimeCycleCharacters
public import Erdos1162.NaturalFourQuotientCount
public import Erdos1162.PrimeDegreeNonabelianCover
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forward rows for prime degrees from split unit actions

For prime `p`, a coprime factorization `p - 1 = a * b` gives the units of `ℤ/p` a faithful action on
`a + b` labels (`prime_unit_action_of_coprime_factors`). Assume that for every `δ > 0` the subgroup
count of `S_n` is eventually at most `2^((1/16 + δ) n²)`. For `p ≥ 7` with `p ≤ 2^⌊p/2⌋`, a faithful
unit action on at most `p - 2` labels gives the forward row for transitive `p`-point orbits for all
large `n`, including `p = 11` via the factorization `10 = 2 * 5`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The two coprime unit coordinates have a faithful permutation action
on the disjoint union of their regular actions. -/
theorem prime_unit_action_of_coprime_factors {p a b : ℕ} (hp : p.Prime)
    (hab : a.Coprime b) (hprod : a*b = p-1) :
    ∃ f : (ZMod p)ˣ →* Perm (Fin (a+b)), Function.Injective f := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have habpos : 0 < a*b := hprod.symm ▸ Nat.sub_pos_of_lt hp.one_lt
  let : NeZero a := ⟨Nat.ne_zero_of_mul_ne_zero_left habpos.ne'⟩
  let : NeZero b := ⟨Nat.ne_zero_of_mul_ne_zero_right habpos.ne'⟩
  let : NeZero (a*b) := ⟨habpos.ne'⟩
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let A := Multiplicative (ZMod a)
  let B := Multiplicative (ZMod b)
  let e : (ZMod p)ˣ ≃* Multiplicative (ZMod (a*b)) := mulEquivOfCyclicCardEq (by
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units_eq_totient,Nat.totient_prime hp,
      Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,hprod])
  let prod : Multiplicative (ZMod a × ZMod b) ≃* A × B := {
    toFun := fun x => (Multiplicative.ofAdd x.toAdd.1,Multiplicative.ofAdd x.toAdd.2)
    invFun := fun x => Multiplicative.ofAdd (x.1.toAdd,x.2.toAdd)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  let e' := e.trans ((ZMod.chineseRemainder hab).toAddEquiv.toMultiplicative.trans prod)
  have hsum : Nat.card (A ⊕ B) = a+b := by
    rw [Nat.card_sum,Nat.card_congr (α := A) Multiplicative.toAdd,
      Nat.card_congr (α := B) Multiplicative.toAdd,Nat.card_zmod,Nat.card_zmod]
  let labels := Finite.equivFinOfCardEq hsum
  let ra := toPermHom A A
  let rb := toPermHom B B
  let action := (Perm.sumCongrHom A B).comp (ra.prodMap rb)
  refine ⟨labels.permCongrHom.toMonoidHom.comp (action.comp e'.toMonoidHom),?_⟩
  exact labels.permCongrHom.injective.comp
    ((Perm.sumCongrHom_injective.comp (toPerm_injective.prodMap toPerm_injective)).comp e'.injective)

private theorem prime_power_floor_le_half {p b : ℕ} (hp : p ≤ 2^(p/2)) :
    (p^(b/p):ℝ) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
  have hN : p^(b/p) ≤ 2^((p/2)*(b/p)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp _
  have hR : (p^(b/p):ℝ) ≤ (2:ℝ)^((p/2)*(b/p)) := by
    exact_mod_cast hN
  have hmul : 2*((p/2)*(b/p)) ≤ b := by
    calc
      _ = (2*(p/2))*(b/p) := by rw [Nat.mul_assoc]
      _ ≤ p*(b/p) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ b := Nat.mul_div_le b p
  have hm : (2:ℝ)*((p/2)*(b/p):ℕ) ≤ (b:ℝ) := by exact_mod_cast hmul
  have hex : (((p/2)*(b/p):ℕ):ℝ) ≤ (1/2:ℝ)*b := by linarith
  exact hR.trans ((Real.rpow_natCast _ _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex))

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem normal_prime_cycle_split_forward_row {p v : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpow : p ≤ 2^(p/2)) (hv : v+2 ≤ p)
    (f : (ZMod p)ˣ →* Perm (Fin v)) (hf : Function.Injective f)
    (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = p)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding hp U P hP
  let g := f.comp j
  let V := g.range
  have hg : Function.Injective g := hf.comp hj
  let D := Nat.card (U ≃* U)+1
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J V) + (D:ℝ)*(2:ℝ)^((1/2:ℝ)*b) := by
    let π := QuotientGroup.mk' P
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
    have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
      rw [QuotientGroup.ker_mk' P]
      exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
    have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hg)] at hsplit
    have hcount := hsplit.trans
      (Nat.add_le_add_left (normal_prime_cycle_epimorphisms_le hp U P hP J)
        (Nat.card (OrbitQuotientMap J V)))
    refine (show _ ≤ (Nat.card (OrbitQuotientMap J V):ℝ)+(D:ℝ)*(p^(b/p):ℝ) by
      exact_mod_cast hcount).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_power_floor_le_half hpow) (Nat.cast_nonneg D))
  have hv' : (v:ℝ)+1 ≤ 2*((p/2:ℕ):ℝ) := by
    exact_mod_cast (show v+1 ≤ 2*(p/2) by omega)
  have hp' : (3:ℝ) ≤ ((p/2:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ p/2 by omega)
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence_additive p v 0 U V
    1 0 D (1/2) (by norm_num) (by positivity) (by linarith) (by linarith)
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one] using hweight b J) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence hp.pos U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hrate : (1/64:ℝ) ≤
      min ((((p/2:ℕ):ℝ)/4-0-(v:ℝ)/8)/6) ((((p/2:ℕ):ℝ)/4-1/2)/2) :=
    le_min (by linarith) (by linarith)
  linarith

/-- All transitive actions of a prime degree with a sufficiently smaller
faithful unit comparator have a forward row in both parities. -/
theorem transitive_prime_forward_row_of_unit_comparator
    {p v : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hpow : p ≤ 2^(p/2)) (hv : v+2 ≤ p)
    (f : (ZMod p)ˣ →* Perm (Fin v)) (hf : Function.Injective f) (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasTransitiveOrbit p) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin p)) // IsPretransitive U (Fin p)}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
    let := t.property
    rcases prime_degree_normal_cycle_or_strict_cover hp (by omega) t.val with h | h
    · obtain ⟨N,hN,hcard⟩ := h
      let := hN
      exact normal_prime_cycle_split_forward_row hp hp7 hpow hv f hf t.val N hcard hcoarse
    · exact strict_semisimple_cover_forward_row t.val h hcoarse
  choose K hK hrow using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasTransitiveOrbit p H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hm (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hm H).choose,H.val,(hm H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  simp only [mul_div_assoc,← Finset.sum_mul]
  rfl

/-- The order-ten unit action on two and five labels gives the full
width-eleven forward row. -/
theorem transitive_eleven_forward_row (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasTransitiveOrbit 11) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  have hp : Nat.Prime 11 := by decide
  obtain ⟨f,hf⟩ := prime_unit_action_of_coprime_factors (a := 2) (b := 5) hp (by decide) (by decide)
  exact transitive_prime_forward_row_of_unit_comparator hp (by decide) (by decide) (by decide)
    f hf hcoarse

/-- info: 'Erdos1162.transitive_eleven_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transitive_eleven_forward_row

end Erdos1162
