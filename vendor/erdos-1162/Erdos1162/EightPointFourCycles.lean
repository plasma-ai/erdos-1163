module

public import Erdos1162.ClassificationTransport
import Erdos1162.FastMaskComplete

/-!
# Two four-cycles in transitive binary groups of degree eight

A transitive `2`-subgroup of `S₈` with an element whose square is not the identity contains an
element `g` with `g⁴ = 1` and two points whose images under `1, g, g², g³` cover all eight points,
so `g` is a product of two four-cycles (`exists_two_four_cycles`). The proof checks every transitive
mask of the subgroup census against masks of the noninvolutions and of the products of two
four-cycles.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.TreeSylowEight

open Equiv

/-- Switch words whose squares are nonidentity. -/
private def noninvolutionMask : Mask := 54409727243677721824032987131839180328

/-- Switch words whose action is a product of two four-cycles. -/
private def twoFourCyclesMask : Mask := 53169133300465233702117542901690925096

private theorem noninvolutionMask_spec :
    ∀ g : Element, maskHas noninvolutionMask g ↔ g * g ≠ 1 := by
  decide +kernel

private def iterateLeaf (g : Fin 128) : ℕ → Fin 8 → Fin 8
  | 0, x => x
  | n + 1, x => bitAction g (iterateLeaf g n x)

private theorem iterateLeaf_eq_pow (g : Element) (n : ℕ) (x : Fin 8) :
    iterateLeaf g.val n x = (elementPermutation g ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateLeaf, pow_succ', Equiv.Perm.mul_apply, ih, elementPermutation_apply]

set_option maxRecDepth 10000 in
private theorem twoFourCyclesMask_spec :
    ∀ g : Element, maskHas twoFourCyclesMask g ↔
      (∀ x, iterateLeaf g.val 4 x = x) ∧
      ∃ y : Fin 8, ∀ x : Fin 8, ∃ n : Fin 4,
        iterateLeaf g.val n.val 0 = x ∨ iterateLeaf g.val n.val y = x := by
  decide +kernel

private def twoFourCyclesCheck (m : Mask) : Bool :=
  !(decide (TransitiveMask m)) || (m &&& noninvolutionMask == 0) || (m &&& twoFourCyclesMask != 0)

set_option maxRecDepth 10000 in
private theorem twoFourCyclesCheck_layers :
    fastMasks0.all twoFourCyclesCheck = true ∧
    fastMasks1.all twoFourCyclesCheck = true ∧
    fastMasks2.all twoFourCyclesCheck = true ∧
    fastMasks3.all twoFourCyclesCheck = true ∧
    fastMasks4.all twoFourCyclesCheck = true ∧
    fastMasks5.all twoFourCyclesCheck = true ∧
    fastMasks6.all twoFourCyclesCheck = true ∧
    fastMasks7.all twoFourCyclesCheck = true := by
  decide +kernel

private theorem transitive_masks_meet_twoFourCyclesMask {m : Mask} (hm : m ∈ fastMasks)
    (htrans : TransitiveMask m) (hnon : m &&& noninvolutionMask ≠ 0) :
    m &&& twoFourCyclesMask ≠ 0 := by
  obtain ⟨layer, hlayer, hm⟩ := List.mem_flatten.mp hm
  have hcheck : layer.all twoFourCyclesCheck = true := by
    simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hlayer
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := twoFourCyclesCheck_layers
    rcases hlayer with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5, h6, h7]
  have h := List.all_eq_true.mp hcheck m hm
  have h' : m &&& noninvolutionMask = 0 ∨ m &&& twoFourCyclesMask ≠ 0 := by
    simpa [twoFourCyclesCheck, htrans] using h
  exact h'.resolve_left hnon

private theorem and_ne_zero_iff {m n : Mask} :
    m &&& n ≠ 0 ↔ ∃ g : Element, maskHas m g ∧ maskHas n g := by
  constructor
  · intro h
    by_contra! hnone
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    specialize hnone ⟨⟨i, hi⟩⟩
    by_cases hm : m.getLsbD i
    · have hn := Bool.eq_false_iff.mpr (hnone hm)
      simp [hm, show n.getLsbD i = false from hn]
    · simp [Bool.eq_false_iff.mpr hm]
  · rintro ⟨g, hm, hn⟩ he
    have hh := congrArg (fun m : Mask => maskHas m g) he
    change (m &&& n).getLsbD g.val.val = (0 : Mask).getLsbD g.val.val at hh
    rw [BitVec.getLsbD_and, show m.getLsbD g.val.val = true from hm,
      show n.getLsbD g.val.val = true from hn] at hh
    simp at hh

/-- A transitive binary subgroup of the permutations of eight points containing
a noninvolution has an element with two cycles of length four, given by two orbit
representatives whose first four iterates cover the points. -/
theorem exists_two_four_cycles (P : Subgroup (Perm (Fin 8))) (hP : IsPGroup 2 P)
    [MulAction.IsPretransitive P (Fin 8)] (hnon : ∃ g : P, g * g ≠ 1) :
    ∃ g : P, g.val ^ 4 = 1 ∧ ∃ i j : Fin 8, ∀ x : Fin 8, ∃ n : Fin 4,
      (g.val ^ n.val) i = x ∨ (g.val ^ n.val) j = x := by
  obtain ⟨p, G, e, he, hG⟩ := transport_ambient P hP
  obtain ⟨m, hm, hmG⟩ := fast_census_complete G
  have hmem (g : Element) : maskHas m g ↔ g ∈ G := by
    rw [← mem_maskRow, ← hmG, IndexTwoCensus.mem_members]
  have hmtrans := transitiveMask_of_reachesAllLeaves hmG.symm hG
  obtain ⟨g, hg⟩ := hnon
  have hgn : (e g).val * (e g).val ≠ 1 := by
    intro h
    apply hg (e.injective _)
    rw [map_mul, map_one]
    exact Subtype.ext h
  have hmn := and_ne_zero_iff.mpr ⟨(e g).val, (hmem _).mpr (e g).property,
    noninvolutionMask_spec _ |>.mpr hgn⟩
  obtain ⟨t, ht, htcycle⟩ :=
    and_ne_zero_iff.mp (transitive_masks_meet_twoFourCyclesMask hm hmtrans hmn)
  obtain ⟨k, hk⟩ := e.surjective ⟨t, (hmem t).mp ht⟩
  have htconj : elementPermutation t = MulAut.conj p k.val :=
    (congrArg (fun a : G => elementPermutation a.val) hk).symm.trans (he k)
  have hiterate (n : ℕ) (x : Fin 8) :
      iterateLeaf t.val n x = p ((k.val ^ n) (p.symm x)) := by
    rw [iterateLeaf_eq_pow, htconj, ← map_pow, MulAut.conj_apply]
    rfl
  obtain ⟨hfour, j, hj⟩ := (twoFourCyclesMask_spec t).mp htcycle
  refine ⟨k, Equiv.ext (fun x => ?_), p.symm 0, p.symm j, fun x => ?_⟩
  · change (k.val ^ 4) x = x
    apply p.injective
    simpa only [hiterate, p.symm_apply_apply] using hfour (p x)
  · obtain ⟨n, hn⟩ := hj (p x)
    refine ⟨n, hn.imp (fun h => p.injective ?_) (fun h => p.injective ?_)⟩
    · exact (hiterate _ _).symm.trans h
    · exact (hiterate _ _).symm.trans h

end Erdos1162.TreeSylowEight
