module

public import Erdos1162.BoundedQuartetResidualRecognition

/-!
# Reduction of wide marked actions to one original minimal block

Suppose every orbit of `H` has width below `c` and `H` induces a transitive action `U` on a mark of
width `w ≥ 12`. By `wide_marked_action_reduction`, either `U` is primitive, `H` belongs to the
bounded nonabelian minimal block family or a quartet family with three, four or six blocks, or `U`
has a minimal block satisfying `WideOriginalBlockCases`. Such a block has size two or three,
prime-power size at least five with an abelian minimal normal subgroup in its component, or size
four with restrictions on its number of translates.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- The remaining choices on a single original minimal block. The component
and block count refer to the same action that induces the marked orbit. -/
def WideOriginalBlockCases {w : ℕ} {U : Subgroup (Perm (Fin w))}
    [IsPretransitive U (Fin w)] {x : Fin w} {B : Set (Fin w)} (_hB : IsMinimalBlock U x B) : Prop :=
  Nat.card B = 2 ∨ Nat.card B = 3 ∨
  (∃ (M : Subgroup (inducedGroup (stabilizer U B) B)) (p d : ℕ), M.Normal ∧ M ≠ ⊥ ∧
    (∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧
    IsMulCommutative M ∧ p.Prime ∧ Nat.card B = p^d ∧ 5 ≤ Nat.card B) ∨
  (Nat.card B = 4 ∧
    ((∃ p d : ℕ, p.Prime ∧ p ≠ 2 ∧ 5 ≤ p^d ∧ p^d ∣ Nat.card (blockSystem U B)) ∨
     (∃ d : ℕ, 3 ≤ d ∧ Nat.card (blockSystem U B) = 2^d) ∨ 12 ∣ Nat.card (blockSystem U B)))

/-- After removing the primitive and nonabelian block rows, one may choose
any original minimal block. The exceptional quartet sizes give the three
already counted marked families. -/
theorem wide_original_block_cases_of_mark {n w c : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} [ht : IsPretransitive U (Fin w)]
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) (hw : 12 ≤ w)
    (hcut : HasOrbitCutoff c H) (hblock : ¬ HasBoundedNonabelianMinimalBlockAction c H)
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) :
    WideOriginalBlockCases hB ∨ HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  classical
  have hwc := induced_transitive_width_lt_cutoff u x hu ht hcut
  let hP := hB.isPreprimitive_inducedGroup
  let := hP
  let : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by decide : 1 < 2) hB.two_le_card)
  let : Nontrivial (inducedGroup (stabilizer U B) B) := by
    obtain ⟨a,b,hab⟩ := exists_pair_ne B
    obtain ⟨g,hg⟩ := exists_smul_eq (inducedGroup (stabilizer U B) B) a b
    exact ⟨⟨g,1,fun he => hab (by simpa only [he,one_smul] using hg)⟩⟩
  obtain ⟨M,hM,hm,hmin⟩ := exists_nontrivial_minimal_normal_subgroup (inducedGroup (stabilizer U B) B)
  let := hM
  have hc : IsMulCommutative M := by
    by_contra h
    exact hblock ⟨w,hwc,U,⟨ht,x,B,hB,M,hM,hmin,h⟩,u,hu⟩
  let := hc
  obtain ⟨p,d,hp,hpd⟩ := primitive_commutative_minimal_normal_degree_prime_power hP
    (⟨x,hB.mem⟩ : B) M hm hmin
  by_cases h2 : Nat.card B = 2
  · exact Or.inl (Or.inl h2)
  by_cases h3 : Nat.card B = 3
  · exact Or.inl (Or.inr (Or.inl h3))
  by_cases h4 : Nat.card B = 4
  · by_cases hr : WideOriginalBlockCases hB
    · exact Or.inl hr
    have hn := fun h => hr (Or.inr (Or.inr (Or.inr ⟨h4,h⟩)))
    have hprod := hB.card_mul_card_blockSystem
    rw [h4,Nat.card_fin] at hprod
    apply Or.inr
    apply has_quartet_orbit_of_induced_minimal_block u hu hB h4
    exact quartet_residual_counts_of_not_dvd_twelve (by omega)
      (fun p d hp hodd hlarge hd => hn (Or.inl ⟨p,d,hp,hodd,hlarge,hd⟩))
      (fun d hd he => hn (Or.inr (Or.inl ⟨d,hd,he⟩)))
      (fun hd => hn (Or.inr (Or.inr hd)))
  · have hge := hB.two_le_card
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨M,p,d,hM,hm,hmin,hc,hp,hpd,by omega⟩)))

/-- A wide physical mark either belongs to a counted family or has the
displayed original minimal block on that very mark. -/
theorem wide_marked_action_reduction {n w c : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)]
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) (hw : 12 ≤ w)
    (hcut : HasOrbitCutoff c H) :
    IsPreprimitive U (Fin w) ∨ HasBoundedNonabelianMinimalBlockAction c H ∨
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H ∨
    ∃ (B : Set (Fin w)) (hB : IsMinimalBlock U (⟨0,by omega⟩ : Fin w) B), WideOriginalBlockCases hB := by
  classical
  by_cases hp : IsPreprimitive U (Fin w)
  · exact Or.inl hp
  by_cases hb : HasBoundedNonabelianMinimalBlockAction c H
  · exact Or.inr (Or.inl hb)
  let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hp (⟨0,by omega⟩ : Fin w)
  rcases wide_original_block_cases_of_mark u hu hw hcut hb hB with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨B,hB,h⟩))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

end Erdos1162

/-- info: 'Erdos1162.wide_marked_action_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.wide_marked_action_reduction
