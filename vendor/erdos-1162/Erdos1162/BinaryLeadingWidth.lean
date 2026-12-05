module

public import Erdos1162.BinaryPermutationGeneration
public import Erdos1162.LeadingCoordinates
public import Erdos1162.CoinvariantLeadingCoordinates

/-!
# Seeds supplying leading coordinates of a stable module

The translate span `translateSpan G v` is closed under differences `shift u w - w` for `w` in the
span. In injective linear coordinates, seeds generate a stable binary function space if their
translate spans supply every attainable leading coordinate (`generated_of_leading_seeds`). If the
labels are partitioned into chains and the translate span of each vector supplies all smaller labels
in its chain from its leading label, one seed suffices for each chain containing an attainable label
(`generated_of_leading_chains`).
-/

@[expose] public section

set_option autoImplicit false


namespace Erdos1162.BinaryPermutationGeneration

variable (G : Type*) {I : Type*} [Group G] [MulAction G I]

/-- The span of the translates of an individual function. -/
def translateSpan (v : I → ZMod 2) : Submodule (ZMod 2) (I → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun g : G => shift g v)

theorem mem_translateSpan_self (v : I → ZMod 2) : v ∈ translateSpan G v := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  funext i
  simp

/-- The original permutation difference preserves the span of translates. -/
theorem shift_sub_mem_translateSpan (v : I → ZMod 2) (u : G) {w : I → ZMod 2}
    (hw : w ∈ translateSpan G v) : shift u w - w ∈ translateSpan G v := by
  apply (translateSpan G v).sub_mem _ hw
  change w ∈ (translateSpan G v).comap (shift u)
  refine (Submodule.map_le_iff_le_comap.mp ?_) hw
  unfold translateSpan
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨u * g, ?_⟩
  funext i
  simp only [shift_apply, mul_inv_rev, mul_smul]

/-- If the translates of the seeds supply every attainable leading
coordinate, then the seeds generate the stable submodule. -/
theorem generated_of_leading_seeds {d k : ℕ}
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (hC : Function.Injective C)
    (seed : Fin k → M)
    (hsupply : ∀ (v : I → ZMod 2), v ∈ M → ∀ a : Fin d, IsLeadingCoordinate C v a →
      ∃ j : Fin k, ∃ w ∈ translateSpan G (seed j).val, IsLeadingCoordinate C w a) :
    Generated G M k := by
  classical
  let W := Submodule.span (ZMod 2) (Set.range fun gj : G × Fin k => shift gj.1 (seed gj.2).val)
  have hWM : W ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, j⟩, rfl⟩
    exact hM g _ (seed j).property
  have hcorrect (v : I → ZMod 2) (hv : v ∈ M) (a : Fin d) (ha : IsLeadingCoordinate C v a) :
      ∃ w ∈ W, IsLeadingCoordinate C w a := by
    obtain ⟨j, w, hw, hlead⟩ := hsupply v hv a ha
    refine ⟨w, ?_, hlead⟩
    have hs : translateSpan G (seed j).val ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨(g, j), rfl⟩
    exact hs hw
  have hmemW (n : ℕ) : ∀ (v : I → ZMod 2), v ∈ M → ∀ a : Fin d,
      a.val = n → IsLeadingCoordinate C v a → v ∈ W := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv a ha hlead
      obtain ⟨w, hw, hleadw⟩ := hcorrect v hv a hlead
      let c := C v a / C w a
      let z := v - c • w
      have hzM : z ∈ M := M.sub_mem hv (M.smul_mem c (hWM hw))
      have hzW : z ∈ W := by
        by_cases hz : z = 0
        · rw [hz]
          exact W.zero_mem
        · obtain ⟨b, hb, hleadz⟩ :=
            IsLeadingCoordinate.exists_lt_isLeadingCoordinate_sub_smul hC hleadw hlead hz
          change b.val < a.val at hb
          exact ih b.val (ha ▸ hb) z hzM b rfl hleadz
      simpa only [z, sub_add_cancel] using W.add_mem hzW (W.smul_mem c hw)
  refine ⟨seed, le_antisymm hWM ?_⟩
  intro v hv
  by_cases hz : v = 0
  · rw [hz]
    exact W.zero_mem
  · obtain ⟨a, ha⟩ := (existsUnique_isLeadingCoordinate_of_injective (C := C) hC hz).exists
    exact hmemW a.val v hv a rfl ha

/-- Within each chain, a vector with the greatest leading coordinate can
supply all smaller leading coordinates through its translates. One such
vector per nonempty chain suffices to generate the stable submodule. -/
theorem generated_of_leading_chains {d k : ℕ}
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M)
    (C : (I → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (hC : Function.Injective C)
    (chain : Fin d → Fin k)
    (hraise : ∀ (v : I → ZMod 2), v ∈ M → ∀ a b : Fin d,
      b ≤ a → chain a = chain b → IsLeadingCoordinate C v a →
      ∃ w ∈ translateSpan G v, IsLeadingCoordinate C w b) :
    Generated G M k := by
  classical
  let leads (j : Fin k) : Finset (Fin d) :=
    Finset.univ.filter fun a => chain a = j ∧ ∃ v : M, IsLeadingCoordinate C v.val a
  have hchoose (j : Fin k) (hn : (leads j).Nonempty) :
      ∃ v : M, IsLeadingCoordinate C v.val ((leads j).max' hn) :=
    (Finset.mem_filter.mp ((leads j).max'_mem hn)).2.2
  let seed (j : Fin k) : M := if hn : (leads j).Nonempty then (hchoose j hn).choose else 0
  apply generated_of_leading_seeds G M hM C hC seed
  intro v hv a ha
  let j := chain a
  have hmem : a ∈ leads j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ⟨⟨v, hv⟩, ha⟩⟩
  let hn : (leads j).Nonempty := ⟨a, hmem⟩
  let b := (leads j).max' hn
  have hba : a ≤ b := Finset.le_max' _ _ hmem
  have hbchain : chain b = chain a := (Finset.mem_filter.mp ((leads j).max'_mem hn)).2.1
  have hseed : IsLeadingCoordinate C (seed j).val b := by
    dsimp only [seed, b]
    rw [dite_eq_left hn]
    exact (hchoose j hn).choose_spec
  exact ⟨j, hraise (seed j).val (seed j).property b a hba hbchain hseed⟩

end Erdos1162.BinaryPermutationGeneration
