module

public import Erdos1162.BinarySemiregularGeneration
public import Erdos1162.BinaryTwoOrbitGeneration
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! # Generators of stable subspaces under transitive 2-groups -/

@[expose] public section

set_option autoImplicit false

open MulAction

namespace Erdos1162.BinaryPermutationGeneration

open BinaryTwoOrbitGeneration

universe u v

/-- In a finite `2`-group, an element whose powers form a proper subgroup lies in a
subgroup of index two. -/
private theorem exists_mem_index_eq_two {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {g : G} (hg : Subgroup.zpowers g ≠ ⊤) :
    ∃ K : Subgroup G, g ∈ K ∧ K.index = 2 := by
  obtain ⟨N,hN⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup (Subgroup.zpowers g))
  have hnN : n < N := by
    have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers g)
    rw [hn,hN] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    refine lt_of_le_of_ne hle fun h => hg (Subgroup.eq_top_of_card_eq _ ?_)
    rw [hn,hN,h]
  obtain ⟨m,rfl⟩ : ∃ m, N = m+1 := ⟨N-1,by omega⟩
  obtain ⟨K,hK,hle⟩ := Sylow.exists_subgroup_card_pow_prime_le 2
    (hN ▸ pow_dvd_pow 2 (Nat.le_succ m)) (Subgroup.zpowers g) hn (Nat.le_of_lt_succ hnN)
  refine ⟨K,hle (Subgroup.mem_zpowers g),?_⟩
  have hmul := K.card_mul_index
  rw [hK,hN,pow_succ] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-- If the powers of `g` form the whole group and the square of `g` moves a point, then a
power of `g` has all its cycles of length four, so a quarter of the points in seeds suffice. -/
private theorem generated_le_quarter_of_zpowers_eq_top {G I : Type*} [Group G] [Finite I]
    [MulAction G I] [IsPretransitive G I] (hG : IsPGroup 2 G) {g : G}
    (htop : Subgroup.zpowers g = ⊤) {i : I} (hi : g ^ 2 • i ≠ i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (Nat.card I / 4) := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp hG g
  obtain ⟨a,-,hda⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hk ▸ period_dvd_orderOf g i)
  have ha : 2 ≤ a := by
    by_contra h
    apply hi
    apply pow_smul_eq_iff_period_dvd.mpr
    rw [hda]
    interval_cases a <;> decide
  obtain ⟨q,hq⟩ : 4 ∣ period g i := hda ▸ (pow_dvd_pow 2 ha : 2 ^ 2 ∣ 2 ^ a)
  have hq0 : 0 < q := by
    have : 0 < period g i := hda ▸ by positivity
    omega
  have hfix (n : ℕ) (j : I) : g ^ n • j = j ↔ period g i ∣ n := by
    obtain ⟨x,rfl⟩ := exists_smul_eq G i j
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)
    rw [smul_smul,(((Commute.refl g).zpow_right m).pow_left n).eq,mul_smul,
      smul_left_cancel_iff]
    exact pow_smul_eq_iff_period_dvd
  refine generated_le_quarter_of_semiregular_four (g ^ q) (fun j => ?_) (fun j => ?_) M hM
  · rw [← pow_mul,hfix,hq,mul_comm]
  · rw [← pow_mul,Ne,hfix,hq]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

/-- The quarter bound for groups of order at most `n`, by induction on `n`. A subgroup of
index two containing the given element is either transitive, or has two orbits of half the
size on which the bound is glued together. -/
private theorem generated_le_quarter_of_card_le (n : ℕ) :
    ∀ (G : Type u) (I : Type v) [Group G] [Finite G] [Finite I] [MulAction G I]
      [IsPretransitive G I], Nat.card G ≤ n → IsPGroup 2 G → ∀ (g : G) (i : I),
      g ^ 2 • i ≠ i → ∀ M : Submodule (ZMod 2) (I → ZMod 2), Stable G M →
      Generated G M (Nat.card I / 4) := by
  induction n with
  | zero =>
    intro G I _ _ _ _ _ hcard
    have := Nat.card_pos (α := G)
    omega
  | succ n ih =>
    intro G I _ _ _ _ _ hcard hG g i hi M hM
    by_cases htop : Subgroup.zpowers g = ⊤
    · exact generated_le_quarter_of_zpowers_eq_top hG htop hi M hM
    obtain ⟨K,hgK,hK⟩ := exists_mem_index_eq_two hG htop
    have hKcard : Nat.card K ≤ n := by
      have hmul := K.card_mul_index
      have := Nat.card_pos (α := K)
      rw [hK] at hmul
      omega
    have hKG : IsPGroup 2 K := hG.to_subgroup K
    have hMK : Stable K M := fun k v hv => hM k v hv
    obtain ⟨p,hp⟩ : ∃ p : G, p ∉ K := by
      by_contra! h
      have hKtop : K = ⊤ := eq_top_iff.mpr fun x _ => h x
      rw [hKtop,Subgroup.index_top] at hK
      exact absurd hK (by decide)
    have hcover (j : I) : j ∈ orbit K i ∨ j ∈ orbit K (p • i) := by
      obtain ⟨x,rfl⟩ := exists_smul_eq G i j
      by_cases hx : x ∈ K
      · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
      · have hxp : x * p⁻¹ ∈ K :=
          (Subgroup.mul_mem_iff_of_index_two hK).mpr
            (iff_of_false hx fun h => hp (by simpa using K.inv_mem h))
        refine Or.inr ⟨⟨x * p⁻¹,hxp⟩,?_⟩
        change (x * p⁻¹) • p • i = x • i
        rw [smul_smul,inv_mul_cancel_right]
    by_cases hpi : p • i ∈ orbit K i
    · have : IsPretransitive K I := by
        refine (isPretransitive_iff_orbit_eq_univ i).mpr (Set.eq_univ_of_forall fun j => ?_)
        rcases hcover j with hj | hj
        · exact hj
        · rwa [← orbit_eq_iff.mpr hpi]
      exact Generated.of_subgroup K hM (ih K I hKcard hKG ⟨g,hgK⟩ i hi M hMK)
    have hdisj : Disjoint (orbit K i) (orbit K (p • i)) := by
      refine Set.disjoint_left.mpr fun j hjA hjB => hpi ?_
      exact orbit_eq_iff.mp ((orbit_eq_iff.mpr hjB).symm.trans (orbit_eq_iff.mpr hjA))
    let eA : orbit K i ↪ I := Function.Embedding.subtype _
    let eB : orbit K (p • i) ↪ I := Function.Embedding.subtype _
    have hA : ∀ (k : K) a, eA (k • a) = k • eA a := fun _ _ => rfl
    have hB : ∀ (k : K) b, eB (k • b) = k • eB b := fun _ _ => rfl
    have hgenA := ih K (orbit K i) hKcard hKG ⟨g,hgK⟩ ⟨i,mem_orbit_self i⟩
      (fun h => hi (congrArg Subtype.val h)) (M.map (restrict eA)) (stable_map eA hA M hMK)
    have hpgp : p * g * p⁻¹ ∈ K := (Subgroup.normal_of_index_eq_two hK).conj_mem g hgK p
    have hiB : (⟨p * g * p⁻¹,hpgp⟩ : K) ^ 2 • (⟨p • i,mem_orbit_self _⟩ : orbit K (p • i)) ≠
        ⟨p • i,mem_orbit_self _⟩ := by
      intro h
      apply hi
      have hv := congrArg Subtype.val h
      change (p * g * p⁻¹) ^ 2 • p • i = p • i at hv
      rwa [conj_pow,mul_smul,mul_smul,inv_smul_smul,smul_left_cancel_iff] at hv
    have hgenB := ih K (orbit K (p • i)) hKcard hKG ⟨p * g * p⁻¹,hpgp⟩
      ⟨p • i,mem_orbit_self _⟩ hiB ((M ⊓ LinearMap.ker (restrict eA)).map (restrict eB))
      (stable_map eB hB _ (stable_inf_ker eA hA M hMK))
    have hglue := glue eA eB hA hB
      (fun j => (hcover j).imp (fun h => ⟨⟨j,h⟩,rfl⟩) (fun h => ⟨⟨j,h⟩,rfl⟩)) M hMK hgenA hgenB
    have hunion : orbit K i ∪ orbit K (p • i) = Set.univ := Set.eq_univ_of_forall hcover
    have hcard : Nat.card (orbit K i) + Nat.card (orbit K (p • i)) = Nat.card I := by
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,← Set.ncard_union_eq hdisj,hunion,
        Set.ncard_univ]
    refine Generated.of_subgroup K hM (Generated.mono hMK ?_ hglue)
    rw [← hcard]
    exact Nat.div_add_div_le_add_div

/-- Let a finite `2`-group `G` act transitively on a finite set `I`, and let the square of
some element of `G` move some point. Then every stable subspace of `𝔽₂^I` is generated by
`⌊|I| / 4⌋` seeds. -/
theorem generated_le_quarter_of_isPGroup {G : Type u} {I : Type v} [Group G] [Finite G]
    [Finite I] [MulAction G I] [IsPretransitive G I] (hG : IsPGroup 2 G) {g : G} {i : I}
    (hi : g ^ 2 • i ≠ i) (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (Nat.card I / 4) :=
  generated_le_quarter_of_card_le (Nat.card G) G I le_rfl hG g i hi M hM

end Erdos1162.BinaryPermutationGeneration
