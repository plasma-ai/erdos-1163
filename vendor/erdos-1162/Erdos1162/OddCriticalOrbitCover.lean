module

public import Erdos1162.OddCriticalOrbitTail
public import Erdos1162.EvenNativeFrontierPredicates

/-!
# Odd critical orbit covers

`hasOddCriticalOrbitCharts_of_cover` shows that a subgroup whose points are all covered by critical
block charts, with exactly one orbit of size one or three, satisfies `HasOddCriticalOrbitCharts`.
`odd_noncanonical_orbit_cover_polynomial` deduces that in odd degree such covered subgroups outside
the configuration embedding have family ratio eventually at most `K/(n+1)^k`, for every `k`.
-/

@[expose] public section

open Equiv MulAction
namespace Erdos1162

theorem hasOddCriticalOrbitCharts_of_cover {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : ∀ x : Fin n, ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
      x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group)
    (hone : actualOrbitCount H 1 + actualOrbitCount H 3 = 1) : HasOddCriticalOrbitCharts H := by
  let π := MulAction.orbitRel H (Fin n)
  have hex : ∀ o : Quotient π, ∃ (i : Fin 6)
      (e : Fin (profileOrbitDegree i) ≃ OrbitBlock π o), IsOrbitChart H (profileBlock i).group
        (fun x => (e x).val) := by
    intro o
    refine Quotient.inductionOn o ?_
    intro x
    obtain ⟨i, u, ⟨a, rfl⟩, hu⟩ := h x
    let j (b : Fin (profileOrbitDegree i)) : OrbitBlock π (Quotient.mk π (u a)) := ⟨u b, by
      obtain ⟨p, hp⟩ := (profileBlock i).transitive a b
      obtain ⟨g, hg, hgu⟩ := hu.2 p
      apply Quotient.sound
      exact ⟨⟨g, hg⟩, (hgu a).trans (congrArg u hp)⟩⟩
    have hj : Function.Bijective j := by
      constructor
      · intro b c hbc
        exact u.injective (congrArg Subtype.val hbc)
      · intro y
        obtain ⟨g, hg⟩ := Quotient.exact y.property
        obtain ⟨p, hp⟩ := hu.1 g.val g.property
        exact ⟨p.val a, Subtype.ext ((hp a).symm.trans hg)⟩
    refine ⟨i, Equiv.ofBijective j hj, ⟨u.injective, ?_, ?_⟩⟩
    · intro g
      exact hu.1 g.val g.property
    · intro p
      obtain ⟨g, hg, hgu⟩ := hu.2 p
      exact ⟨⟨g, hg⟩, hgu⟩
  choose kind chart hchart using hex
  refine ⟨kind,?_,fun o => ⟨chart o,hchart o⟩⟩
  have hcard (o : orbitRel.Quotient H (Fin n)) : Nat.card o.orbit = profileOrbitDegree (kind o) := by
    let e : o.orbit ≃ OrbitBlock π o := Equiv.subtypeEquivRight fun _ => orbitRel.Quotient.mem_orbit
    exact (Nat.card_congr (e.trans (chart o).symm)).trans (Nat.card_fin _)
  have htype (i : Fin 6) (k : ℕ) (hk : ∀ j : Fin 6, j = i ↔ profileOrbitDegree j = k) :
      Nat.card {o // kind o = i} = actualOrbitCount H k := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun o => (hk (kind o)).trans (by rw [hcard])
  have hfour := htype 4 3 (by intro j; fin_cases j <;> decide)
  have hfive := htype 5 1 (by intro j; fin_cases j <;> decide)
  exact (congrArg₂ (·+·) hfour hfive).trans ((Nat.add_comm _ _).trans hone)

/-- The physical cover with its unique odd orbit satisfies every polynomial
budget outside the configuration embedding. -/
theorem odd_noncanonical_orbit_cover_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop, Odd n →
      subgroupFamilyRatio n (fun H => (∀ x : Fin n, ∃ (i : Fin 6)
        (u : Fin (profileOrbitDegree i) ↪ Fin n), x ∈ Set.range u ∧
          InducesLocalAction H u (profileBlock i).group) ∧
          actualOrbitCount H 1 + actualOrbitCount H 3 = 1 ∧
          H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨K,hK,h⟩ := odd_noncanonical_orbit_profile_polynomial k
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn
  intro hodd
  apply le_trans ?_ (hn hodd)
  unfold subgroupFamilyRatio
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
  exact_mod_cast Nat.card_le_card_of_injective
    (fun (x : {H : Subgroup (Perm (Fin n)) // (∀ x : Fin n, ∃ (i : Fin 6)
        (u : Fin (profileOrbitDegree i) ↪ Fin n), x ∈ Set.range u ∧
          InducesLocalAction H u (profileBlock i).group) ∧
          actualOrbitCount H 1 + actualOrbitCount H 3 = 1 ∧
          H ∉ Set.range (configurationEmbedding n)}) => (⟨x.val,hasOddCriticalOrbitCharts_of_cover x.property.1 x.property.2.1,
      x.property.2.2⟩ : {H : Subgroup (Perm (Fin n)) // HasOddCriticalOrbitCharts H ∧
        H ∉ Set.range (configurationEmbedding n)}))
    (fun _ _ e => Subtype.ext (congrArg (fun y : {H : Subgroup (Perm (Fin n)) // HasOddCriticalOrbitCharts H ∧ H ∉ Set.range (configurationEmbedding n)} => y.val) e))

end Erdos1162

/-- info: 'Erdos1162.odd_noncanonical_orbit_cover_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.odd_noncanonical_orbit_cover_polynomial
