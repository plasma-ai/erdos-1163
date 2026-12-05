module

public import Erdos1162.OperatorGenerators
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-! Seeds of a permutation and cycle covers.

Elements `s 0, …, s (r - 1)` of `I` are seeds for a permutation `σ` of `I` if every `i ∈ I` is
`σ ^ n (s j)` for some `j` and some natural number `n`; when `I` is finite, every cycle of `σ`
contains some `s j`.

Let `ρ` be a representation of `G` on `V`, let `b` be a spanning family of `V` indexed by `I`, and
let `g ∈ G` move it along `σ` up to nonzero scalars: `ρ(g) b_i = a_i b_{σ(i)}` with `a_i ≠ 0`.
Then `ρ(g) ^ n b_i` is a nonzero multiple of `b_{σ ^ n (i)}`, so the vectors `b_{s j}` at seeds
`s j` span `V` as a module over `k[X]` with `X` acting as `ρ(g)`, and `ρ` has uniform generator
bound `r`. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162

open Polynomial

/-- Seeds of a permutation: the elements `s j` are seeds for `σ` if every `i` is `σ ^ n (s j)`
for some `j` and some natural number `n`. For finite `I` this says that every cycle of `σ`
contains some `s j`. -/
def IsSeeds {I : Type*} {r : ℕ} (σ : Equiv.Perm I) (s : Fin r → I) : Prop :=
  ∀ i, ∃ j, ∃ n : ℕ, (σ ^ n) (s j) = i

/-- Seeds for the permutation of `I` given by an element `q` of a group acting on `I`: the
elements `s j` are seeds exactly when every `i` is `q ^ n • s j` for some `j` and some natural
number `n`. -/
theorem isSeeds_toPerm_iff {Q I : Type*} [Group Q] [MulAction Q I] {r : ℕ} (q : Q)
    (s : Fin r → I) :
    IsSeeds (MulAction.toPerm q) s ↔ ∀ i, ∃ j, ∃ n : ℕ, q ^ n • s j = i := by
  have hpow (n : ℕ) (x : I) : (MulAction.toPerm q ^ n) x = q ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, MulAction.toPerm_apply, pow_succ',
        mul_smul]
  simp only [IsSeeds, hpow]

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- If `ρ(g) b_i = a_i b_{σ(i)}` with every `a_i ≠ 0`, then `ρ(g) ^ n b_i` is a nonzero multiple
of `b_{σ ^ n (i)}`. -/
private theorem exists_pow_apply_eq_smul (ρ : Representation k G V) (g : G) {I : Type*}
    {b : I → V} {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, ρ g (b i) = a i • b (σ i)) (n : ℕ) (i : I) :
    ∃ c : k, c ≠ 0 ∧ (ρ g ^ n) (b i) = c • b ((σ ^ n) i) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨a ((σ ^ n) i) * c, mul_ne_zero (ha _) hc, ?_⟩
    rw [pow_succ', Module.End.mul_apply, h, map_smul, hb, smul_smul, mul_comm c, pow_succ',
      Equiv.Perm.mul_apply]

/-- **Cycle covers.** Let `b` span `V` over `k`, and let `g ∈ G` move it along a permutation `σ`
up to nonzero scalars: `ρ(g) b_i = a_i b_{σ(i)}` with every `a_i ≠ 0`. If `s 0, …, s (r - 1)` are
seeds for `σ`, then `ρ` has uniform generator bound `r`. -/
theorem SubrepresentationsGeneratedByAtMost.of_isSeeds (ρ : Representation k G V) (g : G)
    {I : Type*} {b : I → V} (hspan : Submodule.span k (Set.range b) = ⊤) {σ : Equiv.Perm I}
    {a : I → k} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, ρ g (b i) = a i • b (σ i)) {r : ℕ}
    {s : Fin r → I} (hs : IsSeeds σ s) :
    SubrepresentationsGeneratedByAtMost ρ r := by
  refine SubrepresentationsGeneratedByAtMost.of_aeval_span_eq_top ρ g
    (s := fun j => Module.AEval'.of (ρ g) (b (s j))) ?_
  set N := Submodule.span k[X] (Set.range fun j => Module.AEval'.of (ρ g) (b (s j)))
  -- every `b_i` is a nonzero multiple of some `ρ(g) ^ n b_{s j} = X ^ n • b_{s j}`
  have hmem (i : I) : Module.AEval'.of (ρ g) (b i) ∈ N := by
    obtain ⟨j, n, rfl⟩ := hs i
    obtain ⟨c, hc, h⟩ := exists_pow_apply_eq_smul ρ g ha hb n (s j)
    have hX : (X ^ n : k[X]) • Module.AEval'.of (ρ g) (b (s j)) ∈ N :=
      N.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Module.AEval'.X_pow_smul_of, Module.End.smul_def, h, map_smul] at hX
    have hc' := N.smul_of_tower_mem c⁻¹ hX
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hc'
  -- so `N` contains the `k`-span of the `b_i`, which is everything
  have hle : Submodule.span k (Set.range b) ≤
      (N.restrictScalars k).comap (Module.AEval'.of (ρ g)).toLinearMap :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  rw [hspan] at hle
  refine top_unique fun v _ => ?_
  have hv := hle (Submodule.mem_top (x := (Module.AEval'.of (ρ g)).symm v))
  simpa using hv

end Erdos1162
