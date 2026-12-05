module

public import Erdos1162.TwoQuartetCubicMover

/-!
# Minimality of the Klein translation kernel for two quartets

Suppose a transitive permutation group `U` has two minimal blocks of four points with distinct cubic
coordinate kernels. Then every subgroup normal in `U` and contained in the translation kernel is
trivial or equals the whole translation kernel (`two_quartet_independent_klein_kernel_minimal`). The
localized cubic movers change a nonzero vector to any other nonzero vector at the same block while
preserving the other block's coordinate.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem quartet_binary_plane_distinct_nonzero :
    ∀ v : QuartetBinaryPlane, ∃ z : QuartetBinaryPlane, z ≠ 0 ∧ z ≠ v := by
  decide

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- Independent rotations make the translation kernel minimal among the
nontrivial normal subgroups of the original permutation group. -/
theorem two_quartet_independent_klein_kernel_minimal
    (hblocks : Nat.card (blockSystem U B) = 2)
    (hind : TwoQuartetIndependentCubic U hB hsize)
    (N : Subgroup U) (hN : N.Normal) (hNV : N ≤ quartetTranslationKernel U hB hsize) :
    N = ⊥ ∨ N = quartetTranslationKernel U hB hsize := by
  classical
  let V := quartetTranslationKernel U hB hsize
  let c := quartetTranslationCoordinates U hB hsize
  let vec (k : V) := (c k).toAdd
  have hinj : Function.Injective vec :=
    Multiplicative.toAdd.injective.comp (quartetTranslationCoordinates_injective U hB hsize)
  have hone : vec 1 = 0 := congrArg Multiplicative.toAdd (map_one c)
  have hmul (k l : V) : vec (k*l) = vec k + vec l :=
    congrArg Multiplicative.toAdd (map_mul c k l)
  have hinv (k : V) : vec k⁻¹ = -vec k :=
    congrArg Multiplicative.toAdd (map_inv c k)
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  have plane (k : V) (hk : k.val ∈ N) (i : blockSystem U B) (hi : vec k i ≠ 0) (z : QuartetBinaryPlane) :
      ∃ l : V, l.val ∈ N ∧ vec l = Pi.single i z := by
    by_cases hz : z = 0
    · exact ⟨1,N.one_mem,by rw [hone,hz,Pi.single_zero]⟩
    obtain ⟨y,hy,hyne⟩ := quartet_binary_plane_distinct_nonzero (vec k i)
    obtain ⟨a,ha,hstay⟩ := two_quartet_localized_cubic_mover U hB hsize hblocks hind i
      (vec k i) y hi hy
    let l := MulAut.conjNormal a k * k⁻¹
    have hlN : l.val ∈ N := N.mul_mem (hN.conj_mem k.val hk a) (N.inv_mem hk)
    have hnonzero : y - vec k i ≠ 0 := sub_ne_zero.mpr hyne
    have hl : vec l = Pi.single i (y - vec k i) := by
      funext j
      change vec (MulAut.conjNormal a k * k⁻¹) j = _
      rw [hmul,hinv,Pi.add_apply,Pi.neg_apply]
      by_cases hj : j = i
      · subst j
        have hmove : vec (MulAut.conjNormal a k) i = y := ha k rfl
        rw [hmove,Pi.single_eq_same,sub_eq_add_neg]
      · have hkeep : vec (MulAut.conjNormal a k) j = vec k j := hstay j hj k
        rw [hkeep,Pi.single_eq_of_ne hj,add_neg_cancel]
    obtain ⟨b,hb,hstay'⟩ := two_quartet_localized_cubic_mover U hB hsize hblocks hind i
      (y - vec k i) z hnonzero hz
    refine ⟨MulAut.conjNormal b l,hN.conj_mem l.val hlN b,?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      have hlo : vec l i = y - vec k i := by rw [hl,Pi.single_eq_same]
      have hmove : vec (MulAut.conjNormal b l) i = z := hb l hlo
      rw [hmove,Pi.single_eq_same]
    · have hkeep : vec (MulAut.conjNormal b l) j = vec l j := hstay' j hj l
      rw [hkeep,hl,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj]
  obtain ⟨⟨u,hu⟩,hu₁⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hbot
  let k : V := ⟨u,hNV hu⟩
  obtain ⟨i,hi⟩ : ∃ i : blockSystem U B, vec k i ≠ 0 := by
    by_contra! h
    apply hu₁
    apply Subtype.ext
    have hz : vec k = 0 := funext h
    have he : k = 1 := hinj (hz.trans hone.symm)
    change u = 1
    exact congrArg (fun a : V => a.val) he
  -- Write the base group with `B`, as in `φ`.
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  have all_planes (j : blockSystem U B) (z : QuartetBinaryPlane) :
      ∃ l : V, l.val ∈ N ∧ vec l = Pi.single j z := by
    obtain ⟨a,ha⟩ := exists_smul_eq U i j
    let l := MulAut.conjNormal a k
    have htop : (ρ a).right • i = j := ha
    have hpre : (ρ a).right⁻¹ • j = i := by rw [← htop,inv_smul_smul]
    have he : vec l j = quartetPairingRepresentation (φ ((ρ a).left j)).val (vec k i) := by
      have h := quartet_original_kernel_coordinate_conj U hB hsize a j k
      change vec l j = quartetPairingRepresentation (φ ((ρ a).left j)).val
        (vec k ((ρ a).right⁻¹ • j)) at h
      rwa [hpre] at h
    have hnonzero : vec l j ≠ 0 := by
      intro hz
      rw [he] at hz
      have hh := congrArg (quartetPairingRepresentation (φ ((ρ a).left j)).val⁻¹) hz
      rw [Representation.inv_self_apply,map_zero] at hh
      exact hi hh
    exact plane l (hN.conj_mem k.val hu a) j hnonzero z
  apply le_antisymm hNV
  intro v hv
  let v' : V := ⟨v,hv⟩
  let e : blockSystem U B ≃ Fin 2 := Finite.equivFinOfCardEq hblocks
  let j₀ := e.symm 0
  let j₁ := e.symm 1
  have hne : j₀ ≠ j₁ := e.symm.injective.ne (by decide)
  have htwo (j : blockSystem U B) : j = j₀ ∨ j = j₁ := by
    have hf : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    exact (hf (e j)).imp
      (fun h => e.injective (h.trans (e.apply_symm_apply 0).symm))
      (fun h => e.injective (h.trans (e.apply_symm_apply 1).symm))
  obtain ⟨l,hlN,hl⟩ := all_planes j₀ (vec v' j₀)
  obtain ⟨r,hrN,hr⟩ := all_planes j₁ (vec v' j₁)
  have he : l*r = v' := by
    apply hinj
    rw [hmul,hl,hr]
    funext j
    rcases htwo j with h | h
    · rw [h,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne,add_zero]
    · rw [h,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne.symm,zero_add]
  have hval : l.val * r.val = v := congrArg (fun a : V => a.val) he
  rw [← hval]
  exact N.mul_mem hlN hrN

/-- info: 'Erdos1162.two_quartet_independent_klein_kernel_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_independent_klein_kernel_minimal

end Erdos1162
