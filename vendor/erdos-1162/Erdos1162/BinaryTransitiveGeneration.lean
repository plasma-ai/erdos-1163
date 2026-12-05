module

public import Erdos1162.BinaryPermutationGeneration
public import Mathlib.GroupTheory.PGroup
import Erdos1162.CoinducedCoinvariants
import Erdos1162.CoinvariantBasisLifts
import Mathlib.GroupTheory.Index

/-!
# Binomial generator bound for binary modules of transitive 2-groups

If a finite 2-group `G` acts transitively on `2^k` points `I`, then every `G`-stable subspace of
`I → ZMod 2` is spanned by the `G`-translates of at most `k.choose (k / 2)` vectors, by
`generated_choose_half_of_isPGroup`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped MonoidAlgebra

namespace Erdos1162.BinaryPermutationGeneration

variable {G I : Type} [Group G] [MulAction G I]

/-- The pullback action of `G` on a stable submodule of `I → ZMod 2`. -/
private def stableSubmoduleRep (M : Submodule (ZMod 2) (I → ZMod 2))
    (hM : Stable G M) : Representation (ZMod 2) G M where
  toFun g := LinearMap.restrict (shift g) fun v hv => hM g v hv
  map_one' := LinearMap.ext fun w => Subtype.ext <| funext fun i => by simp
  map_mul' g h := LinearMap.ext fun w => Subtype.ext <| funext fun i => by
    simp [mul_smul]

/-- Reading a function along the orbit of `x` embeds a stable submodule into the
representation coinduced from the trivial representation of the stabilizer of `x`. -/
private def orbitReadout (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) (x : I) :
    Representation.IntertwiningMap (stableSubmoduleRep M hM) <|
      Representation.coind (MulAction.stabilizer G x).subtype <|
        Representation.trivial (ZMod 2) (MulAction.stabilizer G x) (ZMod 2) where
  toFun w := ⟨fun g => w.val (g⁻¹ • x), fun s g => by
    have hs : MulAut.conj g⁻¹ (↑(s⁻¹) : G) ∈ MulAction.stabilizer G (g⁻¹ • x) := by
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact ⟨_, (s⁻¹).property, rfl⟩
    change w.val (((s : G) * g)⁻¹ • x) = w.val (g⁻¹ • x)
    apply congrArg w.val
    simpa only [MulAut.conj_apply, inv_inv, Subgroup.coe_inv, mul_inv_rev, mul_smul, smul_inv_smul]
      using MulAction.mem_stabilizer_iff.mp hs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' g := by
    let S := MulAction.stabilizer G x
    let V := Rep.of (stableSubmoduleRep M hM)
    let W := Rep.of (Representation.trivial (ZMod 2) S (ZMod 2))
    let ev : Rep.res S.subtype V ⟶ W := Rep.ofHom
      { __ := (LinearMap.proj x).comp M.subtype
        isIntertwining' s := by
          apply LinearMap.ext
          intro w
          have hs : (↑(s⁻¹) : G) • x = x := MulAction.mem_stabilizer_iff.mp (s⁻¹).property
          exact congrArg w.val hs }
    exact (Rep.resCoindToHom S.subtype V W ev).hom.isIntertwining' g

private theorem orbitReadout_injective [MulAction.IsPretransitive G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) (x : I) :
    Function.Injective (orbitReadout M hM x) := by
  let orbit : G → I := fun g => g⁻¹ • x
  have htrans : Function.Surjective (fun g : G => g • x) :=
    MulAction.exists_smul_eq G x
  have horbit : Function.Surjective orbit := htrans.comp inv_involutive.surjective
  intro w v h
  have heval : w.val ∘ orbit = v.val ∘ orbit := congrArg Subtype.val h
  exact Subtype.ext (horbit.injective_comp_right heval)

/-- Generators over the group algebra give generators in the sense of `Generated`. -/
private theorem generated_of_span_groupAlgebra_eq_top
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) {n : ℕ}
    (gens : Fin n → (stableSubmoduleRep M hM).asModule)
    (hgens : Submodule.span (ZMod 2)[G] (Set.range gens) = ⊤) : Generated G M n := by
  let ρ := stableSubmoduleRep M hM
  let seeds : Fin n → M := fun i => ρ.asModuleEquiv (gens i)
  let T := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin n => shift gi.1 (seeds gi.2).val)
  have hTM : T ≤ M := Submodule.span_le.mpr <| by
    rintro _ ⟨⟨g, i⟩, rfl⟩
    exact hM g _ (seeds i).property
  have hTstable : ∀ (g : G) (v : I → ZMod 2), v ∈ T → shift g v ∈ T := by
    intro g v hv
    have hmap : T.map (shift g) ≤ T := by
      rw [Submodule.map_span_le]
      rintro _ ⟨⟨h, i⟩, rfl⟩
      refine Submodule.subset_span ⟨(g * h, i), ?_⟩
      funext j
      simp [mul_smul]
    exact hmap ⟨v, hv, rfl⟩
  let σ : Subrepresentation ρ :=
    { toSubmodule := T.comap M.subtype
      apply_mem_toSubmodule := fun g w hw => hTstable g w.val hw }
  have hall : ∀ w : M, w.val ∈ T := by
    intro w
    have hgen : Submodule.span (ZMod 2)[G] (Set.range gens) ≤
        Subrepresentation.asSubmodule σ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨(1, i), ?_⟩
      funext j
      simp [seeds]
      rfl
    have hw : (ρ.asModuleEquiv.symm w) ∈ Subrepresentation.asSubmodule σ :=
      hgen (hgens ▸ Submodule.mem_top)
    exact hw
  exact ⟨seeds, le_antisymm hTM fun v hv => hall ⟨v, hv⟩⟩

/-- A transitive `2`-group action on `2 ^ k` points generates every stable submodule of
`I → ZMod 2` from `k.choose (k / 2)` seeds. -/
theorem generated_choose_half_of_isPGroup [Finite G] [Finite I] [MulAction.IsPretransitive G I]
    (hG : IsPGroup 2 G) (k : ℕ) (hcard : Nat.card I = 2 ^ k)
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M) :
    Generated G M (k.choose (k / 2)) := by
  have hpos : 0 < Nat.card I := by
    rw [hcard]
    exact Nat.two_pow_pos k
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp hpos).1
  have hindex : (MulAction.stabilizer G x).index = 2 ^ k := by
    rw [MulAction.index_stabilizer_of_transitive, hcard]
  have hcoinv := finrank_coinvariants_le_mul_middleLevelNumber hG hindex
    (Representation.trivial (ZMod 2) (MulAction.stabilizer G x) (ZMod 2))
    (stableSubmoduleRep M hM) (orbitReadout M hM x) (orbitReadout_injective M hM x)
  have hmiddle : Grid.middleLevelNumber 2 k = k.choose (k / 2) := by
    rw [Grid.middleLevelNumber_def, show k * (2 - 1) = k by omega]
    exact Grid.card_filter_digitSum_eq_choose k (k / 2)
  rw [Module.finrank_self, one_mul, hmiddle] at hcoinv
  obtain ⟨gens, hgens⟩ := GeneratedByAtMost.of_isPGroup hG (stableSubmoduleRep M hM)
  exact Generated.mono hM hcoinv (generated_of_span_groupAlgebra_eq_top M hM gens hgens)

end Erdos1162.BinaryPermutationGeneration
