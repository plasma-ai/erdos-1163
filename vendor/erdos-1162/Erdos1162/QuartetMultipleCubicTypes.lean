module

public import Erdos1162.CubicKernelProjectors
public import Erdos1162.CubicKernelClasses
public import Erdos1162.QuartetTranslationDual
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Pi

/-!
# Translation dual capacity with two cubic kernel classes

Let `U` be transitive with a minimal four-point block having four translates. If two blocks have
cubic coordinate maps with distinct kernels,
`quartet_translation_dual_uniform_of_multiple_cubic_types` shows that every subrepresentation of the
translation dual needs at most two generators. The corresponding coordinate bound holds for faithful
wreath images with local group `L ≤ S₃`, transitive top action on four blocks and two distinct cubic
coordinate kernels, using the dual of the binary pairing representation of `L`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

private theorem distinct_kernels_cover_cubic_coordinate
    {O D : Type} [Group O] [Finite O] [Group D] [Finite D]
    (c d : O →* D) (hc : Nat.card c.range = 3) (hd : Nat.card d.range = 3)
    (hne : c.ker ≠ d.ker) (g : O) : ∃ a : c.ker, d a.val = d g := by
  have hindex (s : O →* D) (hs : Nat.card s.range = 3) : Nat.card O = 3 * Nat.card s.ker := by
    have h := s.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange s).toEquiv,hs] at h
    exact h
  have h1 := hindex c hc
  have h2 := hindex d hd
  have hle : ¬ c.ker ≤ d.ker := fun h => hne (Subgroup.eq_of_le_of_card_ge h (by omega))
  obtain ⟨a,ha,hna⟩ := Set.not_subset.mp hle
  let e := d.comp c.ker.subtype
  have he : e.range ≤ d.range := by
    rintro _ ⟨b,rfl⟩
    exact ⟨b.val,rfl⟩
  have hdvd := Subgroup.card_dvd_of_le he
  rw [hd] at hdvd
  have hpos : Nat.card e.range = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · have hz : e.range = ⊥ := e.range.eq_bot_of_card_eq h
      have hm : d a ∈ e.range := ⟨⟨a,ha⟩,rfl⟩
      exact False.elim (hna (Subgroup.mem_bot.mp (hz ▸ hm)))
    · exact h
  have heq : e.range = d.range := Subgroup.eq_of_le_of_card_ge he (by rw [hpos,hd])
  have hg : d g ∈ e.range := heq.symm ▸ (show d g ∈ d.range from ⟨g,rfl⟩)
  exact hg

private theorem quartet_dual_fixed_zero_of_local_orbit
    {O : Type} [Group O]
    (R : Representation (ZMod 2) O (Module.Dual (ZMod 2) QuartetBinaryPlane))
    (s : Module.Dual (ZMod 2) QuartetBinaryPlane)
    (hr : ∀ z, z ≠ 0 → ∃ n : O, R n s = z)
    (u : Module.Dual (ZMod 2) QuartetBinaryPlane) (hu : ∀ n : O, R n u = u) : u = 0 := by
  by_contra hne
  obtain ⟨a,ha⟩ := hr u hne
  have hsu : s = u := by
    have h := congrArg (R a⁻¹) ha
    rw [R.inv_self_apply,hu] at h
    exact h
  have hconst (z : Module.Dual (ZMod 2) QuartetBinaryPlane) (hz : z ≠ 0) : z = u := by
    obtain ⟨n,hn⟩ := hr z hz
    rw [hsu,hu] at hn
    exact hn.symm
  have hn (i : Fin 2) : (LinearMap.proj i : Module.Dual (ZMod 2) QuartetBinaryPlane) ≠ 0 := by
    intro h
    have hh := LinearMap.congr_fun h (fun _ => 1)
    exact one_ne_zero (show (1 : ZMod 2) = 0 from hh)
  have h := (hconst (LinearMap.proj 0) (hn 0)).trans (hconst (LinearMap.proj 1) (hn 1)).symm
  let v : QuartetBinaryPlane := Pi.single 0 1
  have hh := LinearMap.congr_fun h v
  change v 0 = v 1 at hh
  dsimp only [v] at hh
  rw [Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hh
  exact one_ne_zero hh

open WreathProduct

/-- Two distinct cubic kernel classes on four transitive blocks give a uniform
two-generator bound on the dual coordinates of a faithful wreath image. -/
private theorem wreath_dual_uniform_of_multiple_cubic_types
    {O Q I : Type} [Group O] [Finite O] [Group Q] [MulAction Q I] [Fintype I]
    (L : Subgroup (Perm (Fin 3))) (ρ : O →* WreathProduct L Q I)
    (hi : Function.Injective ρ) (ht : ∀ i j : I, ∃ a, (ρ a).right • i = j)
    (hs : Nat.card I = 4)
    (htypes : ∃ i j : I,
      (quartetCubicCoordinate ρ L.subtype i).ker ≠ (quartetCubicCoordinate ρ L.subtype j).ker) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation ρ
        (Representation.dual (quartetPairingRepresentation.comp L.subtype))) 2 := by
  let f := L.subtype
  let N := quartetCubicCore ρ f
  let c (i : I) := quartetCubicCoordinate ρ f i
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp f
  let A := wreathCoordinateRepresentation ρ ℓ.dual
  have hN : N ≠ ⊥ := by
    intro h
    obtain ⟨i,j,hij⟩ := htypes
    apply hij
    ext n
    have hn : n = 1 := Subtype.ext (Subgroup.mem_bot.mp (h ▸ n.property))
    rw [hn]
    simp
  have hcard (i : I) : Nat.card (c i).range = 3 :=
    quartet_cubic_coordinate_card ρ f hi Subtype.val_injective ht hN i
  obtain ⟨color,hcolor⟩ := exists_label_injOn_cubicKernelClass (ρ := ρ) (f := f) hs ht htypes
  have hvec (i : I) : ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane,
      ∀ z, z ≠ 0 → ∃ n : N, ℓ.dual (c i n) v = z := by
    obtain ⟨v,_,hv⟩ := quartet_cubic_core_local_dual_orbit ρ f hi Subtype.val_injective ht hN i
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨n,hn⟩ := hv z hz
    refine ⟨n,?_⟩
    rw [Representation.dual_apply] at hn ⊢
    change (Module.Dual.transpose (quartetPairingRepresentation (f ((c i n)⁻¹)))) v = z
    rw [map_inv]
    exact hn
  have hkill (i j : I) (hne : (c i).ker ≠ (c j).ker)
      (v : Module.Dual (ZMod 2) QuartetBinaryPlane)
      (hv : ∀ a : (c i).ker, ℓ.dual (c j a.val) v = v) : v = 0 := by
    obtain ⟨s,hs⟩ := hvec j
    apply quartet_dual_fixed_zero_of_local_orbit (ℓ.dual.comp (c j)) s hs v
    intro g
    obtain ⟨a,ha⟩ := distinct_kernels_cover_cubic_coordinate (c i) (c j) (hcard i) (hcard j) hne g
    change ℓ.dual (c j g) v = v
    rw [← ha]
    exact hv a
  have hcoord (g : N) (v : I → Module.Dual (ZMod 2) QuartetBinaryPlane) (i : I) :
      (A.comp N.subtype) g v i = ℓ.dual (c i g) (v i) := by
    change A g.val v i = _
    rw [wreathCoordinateRepresentation_apply,quartet_cubic_core_top ρ f g,inv_one,one_smul]
    rfl
  have hNp := quartet_cubic_core_isPGroup ρ f hi Subtype.val_injective
  have h := cubic_kernel_projectors_uniform_two (A.comp N.subtype) ℓ.dual c hcoord hNp hkill hvec
    color hcolor
  exact SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) N.subtype h

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- Two distinct cubic kernel classes on four quartet blocks give a uniform
two-generator bound on the actual translation dual. -/
theorem quartet_translation_dual_uniform_of_multiple_cubic_types
    (hs : Nat.card (blockSystem U B) = 4)
    (htypes : let ρ := quartetPairingWreath U hB hsize
      let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
      ∃ i j : blockSystem U B,
        (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual 2 := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  exact (wreath_dual_uniform_of_multiple_cubic_types _ (quartetPairingWreath U hB hsize)
    (quartetPairingWreath_injective U hB hsize) (quartetPairingWreath_top_transitive U hB hsize)
    hs htypes).of_surjective_intertwining
    (quartetTranslationDualProjection U hB hsize)
    (quartetTranslationDualProjection_surjective U hB hsize)

/-- info: 'Erdos1162.quartet_translation_dual_uniform_of_multiple_cubic_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_translation_dual_uniform_of_multiple_cubic_types

end Erdos1162
