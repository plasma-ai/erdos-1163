module

public import Erdos1162.JointCriticalExclusion
public import Erdos1162.ConfigurationJointProjectionRemainder

/-!
# Point-stabilizer comparators in even degree

For even `n`, `w ≥ 13` and a primitive `U ≤ S_w`, the subgroups that come from canonical
configurations and induce the point-stabilizer comparator of `U` have family ratio at most
`10·2^{4w}(w+1)(n+1)^w·2^{-n/8}` (`even_canonical_pointStabilizer_ratio_le`), so the whole family is
bounded by the noncanonical ratio plus this error
(`even_pointStabilizer_ratio_le_outside_canonical`).
`even_any_pointStabilizer_ratio_le_outside_canonical` gives the same bound, with one
joint-projection error, for the union over all primitive actions of width `w`.
-/

public section

open Equiv MulAction

namespace Erdos1162

private theorem marked_degree_transport {m n v : ℕ} (h : m = n)
    (H : Subgroup (Perm (Fin m))) (V : Subgroup (Perm (Fin v))) :
    (∃ u, InducesLocalAction (subgroupDegreeEquiv h H) u V) → ∃ u, InducesLocalAction H u V := by
  subst n
  exact id

private theorem marked_even_configuration {R w : ℕ} {ε : Bool} (hε : ε = false)
    (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (c : LabelledConfiguration R ε) (hc : ConfigurationFull c)
    (hmark : ∃ u, InducesLocalAction (realizeProfileConfiguration profileBlock c) u
      (pointStabilizerComparator U x)) : ¬ ConfigurationJointFull w c := by
  subst ε
  obtain ⟨u,hu⟩ := hmark
  exact even_marked_pointStabilizer_not_jointFull profileBlock hw U hU x c hc u hu

theorem even_canonical_pointStabilizer_ratio_le {n w : ℕ} (hn : Even n) (hw : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w) :
    subgroupFamilyRatio n (fun H =>
      (∃ u, InducesLocalAction H u (pointStabilizerComparator U x)) ∧
        H ∈ Set.range (configurationEmbedding n)) ≤
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  apply (familyRatio_mono n ?_).trans (jointProjectionDeficientRealizedRatio_le n w)
  rintro _ ⟨hm,⟨c,rfl⟩⟩
  refine ⟨c.val,?_,rfl⟩
  have hε : decide (n % 2 = 1) = false := by obtain ⟨k,hk⟩ := hn; simp [show n%2 ≠ 1 by omega]
  exact marked_even_configuration hε hw U hU x c.val c.property
    (marked_degree_transport (degree_from_rank_parity n) _ _ hm)

theorem even_pointStabilizer_ratio_le_outside_canonical {n w : ℕ} (hn : Even n) (hw : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w) :
    subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u (pointStabilizerComparator U x)) ≤
      subgroupFamilyRatio n (fun H => H ∉ Set.range (configurationEmbedding n)) +
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  rw [← familyRatio_split n (fun H => ∃ u, InducesLocalAction H u (pointStabilizerComparator U x))
    (fun H => H ∈ Set.range (configurationEmbedding n)), add_comm]
  exact add_le_add (familyRatio_mono n fun _ h => h.2) (even_canonical_pointStabilizer_ratio_le hn hw U hU x)

/-- Uniform marking over primitive actions of the same width incurs one
joint-projection error for the entire union. -/
theorem even_any_pointStabilizer_ratio_le_outside_canonical {n w : ℕ} (hn : Even n) (hw : 13 ≤ w) :
    subgroupFamilyRatio n (fun H => ∃ (U : Subgroup (Perm (Fin w))) (_ : IsPreprimitive U (Fin w))
      (x : Fin w) (u : Fin (w-1) ↪ Fin n), InducesLocalAction H u (pointStabilizerComparator U x)) ≤
      subgroupFamilyRatio n (fun H => H ∉ Set.range (configurationEmbedding n)) +
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  let P (H : Subgroup (Perm (Fin n))) := ∃ (U : Subgroup (Perm (Fin w))) (_ : IsPreprimitive U (Fin w))
    (x : Fin w) (u : Fin (w-1) ↪ Fin n), InducesLocalAction H u (pointStabilizerComparator U x)
  rw [← familyRatio_split n P (fun H => H ∈ Set.range (configurationEmbedding n)), add_comm]
  apply add_le_add (familyRatio_mono n fun _ h => h.2)
  apply (familyRatio_mono n ?_).trans (jointProjectionDeficientRealizedRatio_le n w)
  rintro _ ⟨⟨U,hU,x,u,hu⟩,c,rfl⟩
  have hε : decide (n % 2 = 1) = false := by obtain ⟨k,hk⟩ := hn; simp [show n%2 ≠ 1 by omega]
  exact ⟨c.val,marked_even_configuration hε hw U hU x c.val c.property
    (marked_degree_transport (degree_from_rank_parity n) _ _ ⟨u,hu⟩),rfl⟩

end Erdos1162

/-- info: 'Erdos1162.even_pointStabilizer_ratio_le_outside_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_pointStabilizer_ratio_le_outside_canonical
