module

public import Erdos1162.QuartetMultipleCubicTypes
import all Erdos1162.QuartetMultipleCubicTypes
import Mathlib.FieldTheory.Finiteness

/-!
# Localized cubic movers for two quartets

For a transitive group `U` with a minimal block of four points, `TwoQuartetIndependentCubic` means
that some two translates of the block have distinct cubic coordinate kernels. If there are exactly
two blocks and this condition holds, then for each block `i` and nonzero binary plane vectors `v`
and `z`, `two_quartet_localized_cubic_mover` gives an element of `U` whose conjugation sends
coordinate `v` to `z` at `i` on translation kernel elements and preserves the other block's
coordinate.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem quartet_binary_primal_orbit_of_card_three {G : Type} [Group G] [Finite G]
    (ρ : Representation (ZMod 2) G QuartetBinaryPlane) (hG : Nat.card G = 3)
    (hρ : Function.Injective ρ) :
    ∀ v z : QuartetBinaryPlane, v ≠ 0 → z ≠ 0 → ∃ g : G, ρ g v = z := by
  classical
  let X := {v : QuartetBinaryPlane // v ≠ 0}
  let : MulAction G X := {
    smul := fun g v => ⟨ρ g v.val, by
      intro h
      apply v.property
      have hh := congrArg (ρ g⁻¹) h
      rw [map_zero] at hh
      change (ρ g⁻¹ * ρ g) v.val = 0 at hh
      rw [← map_mul, inv_mul_cancel, map_one] at hh
      exact hh⟩
    one_smul := fun v => Subtype.ext (by
      change ρ 1 v.val = v.val
      rw [map_one]
      rfl)
    mul_smul := fun g h v => Subtype.ext (by
      change ρ (g*h) v.val = ρ g (ρ h v.val)
      rw [map_mul]
      rfl) }
  have hX : Nat.card X = 3 := by
    change Nat.card {v : QuartetBinaryPlane // ¬ v = 0} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
      Fintype.card_subtype_eq]
    decide
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨x,hx⟩ : ∃ x : X, g • x ≠ x := by
    by_contra h
    apply hg
    apply hρ
    apply LinearMap.ext
    intro v
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · have hh : g • (⟨v,hv⟩ : X) = ⟨v,hv⟩ := not_ne_iff.mp fun hz => h ⟨⟨v,hv⟩,hz⟩
      rw [map_one]
      exact congrArg Subtype.val hh
  let O := orbit G x
  let x₀ : O := ⟨x,mem_orbit_self x⟩
  let x₁ : O := ⟨g • x,⟨g,rfl⟩⟩
  let : Nontrivial O := ⟨⟨x₁,x₀,fun h => hx (congrArg Subtype.val h)⟩⟩
  have hdvd : Nat.card O ∣ 3 := by
    have h := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
    rw [Nat.card_prod, hG] at h
    exact ⟨_,h.symm⟩
  have hcard : Nat.card O = 3 := ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
    (Nat.ne_of_gt Finite.one_lt_card)
  let : Fintype O := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  have hs : Function.Surjective (Subtype.val : O → X) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hX]⟩).2
  have horbit (y : X) : ∃ a : G, a • x = y := by
    obtain ⟨z,hz⟩ := hs y
    exact mem_orbit_iff.mp (hz ▸ z.property)
  intro v z hv hz
  obtain ⟨a,ha⟩ := horbit ⟨v,hv⟩
  obtain ⟨b,hb⟩ := horbit ⟨z,hz⟩
  refine ⟨b*a⁻¹,?_⟩
  have h : (b*a⁻¹) • (⟨v,hv⟩ : X) = ⟨z,hz⟩ := by
    rw [← ha, mul_smul, inv_smul_smul, hb]
  exact congrArg Subtype.val h

private theorem third_of_two_points (i j k : Fin 2) :
    i ≠ j → k ≠ i → k = j := by
  revert i j k
  decide

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- The two original blocks have distinct cubic pairing kernels. -/
def TwoQuartetIndependentCubic : Prop :=
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  ∃ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker

/-- One localized rotation can send any nonzero coordinate to any other,
while fixing the other translation coordinate. -/
theorem two_quartet_localized_cubic_mover (hblocks : Nat.card (blockSystem U B) = 2)
    (hind : TwoQuartetIndependentCubic U hB hsize) (i : blockSystem U B)
    (v z : QuartetBinaryPlane) (hv : v ≠ 0) (hz : z ≠ 0) :
    ∃ a : U,
      (∀ k : quartetTranslationKernel U hB hsize,
        (quartetTranslationCoordinates U hB hsize k).toAdd i = v →
        (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd i = z) ∧
      ∀ j : blockSystem U B, j ≠ i → ∀ k : quartetTranslationKernel U hB hsize,
        (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd j =
          (quartetTranslationCoordinates U hB hsize k).toAdd j := by
  classical
  -- Write the base group with `B`, as in `φ`.
  let ρ₀ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  let φ := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).rangeRestrict
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let ρ := quartetPairingWreath U hB hsize
  let N := quartetCubicCore ρ f
  let c (j : blockSystem U B) := quartetCubicCoordinate ρ f j
  let e : blockSystem U B ≃ Fin 2 := Finite.equivFinOfCardEq hblocks
  obtain ⟨i₀,i₁,hker⟩ := hind
  have hne : i₀ ≠ i₁ := fun h => hker (by rw [h])
  have hthird (a b d : blockSystem U B) (hab : a ≠ b) (hda : d ≠ a) : d = b :=
    e.injective (third_of_two_points _ _ _ (e.injective.ne hab) (e.injective.ne hda))
  obtain ⟨j,hji,hkern⟩ : ∃ j : blockSystem U B, j ≠ i ∧ (c j).ker ≠ (c i).ker := by
    by_cases hi : i = i₀
    · subst i
      exact ⟨i₁,hne.symm,hker.symm⟩
    · have hi' := hthird i₀ i₁ i hne hi
      subst i
      exact ⟨i₀,hne,hker⟩
  have hN : N ≠ ⊥ := by
    intro h
    apply hkern
    ext n
    have hn : n = 1 := Subtype.ext (Subgroup.mem_bot.mp (h ▸ n.property))
    rw [hn]
    exact iff_of_true (one_mem _) (one_mem _)
  have hcard (d : blockSystem U B) : Nat.card (c d).range = 3 :=
    quartet_cubic_coordinate_card ρ f (quartetPairingWreath_injective U hB hsize)
      Subtype.val_injective (quartetPairingWreath_top_transitive U hB hsize) hN d
  let σ := quartetPairingRepresentation.comp (f.comp (c i).range.subtype)
  have hσ : Function.Injective σ :=
    quartetPairingRepresentation_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  obtain ⟨u,hu⟩ := quartet_binary_primal_orbit_of_card_three σ (hcard i) hσ v z hv hz
  obtain ⟨g,hg⟩ := u.property
  obtain ⟨n,hn⟩ := distinct_kernels_cover_cubic_coordinate (c j) (c i)
    (hcard j) (hcard i) hkern g
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (quartetTranslationKernel U hB hsize) n.val.val
  have hw : WreathProduct.map φ (ρ₀ a) = ρ n.val.val := by
    change ρ (QuotientGroup.mk' _ a) = ρ n.val.val
    rw [ha]
  have ht : (ρ₀ a).right = 1 :=
    (congrArg SemidirectProduct.right hw).trans (quartet_cubic_core_top ρ f n.val)
  have hl (d : blockSystem U B) : φ ((ρ₀ a).left d) = c d n.val :=
    congrArg (fun W => W.left d) hw
  have hfix : c j n.val = 1 := n.property
  have hrotate : quartetPairingRepresentation (f (c i n.val)) v = z := by
    rw [hn,hg]
    exact hu
  have hconj (k : quartetTranslationKernel U hB hsize) (d : blockSystem U B) :
      (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd d =
        quartetPairingRepresentation (f (c d n.val))
          ((quartetTranslationCoordinates U hB hsize k).toAdd d) := by
    have h := quartet_original_kernel_coordinate_conj U hB hsize a d k
    change (quartetTranslationCoordinates U hB hsize (MulAut.conjNormal a k)).toAdd d =
      quartetPairingRepresentation (f (φ ((ρ₀ a).left d)))
      ((quartetTranslationCoordinates U hB hsize k).toAdd ((ρ₀ a).right⁻¹ • d)) at h
    simpa only [ht, inv_one, one_smul, hl] using h
  refine ⟨a,fun k hk => ?_,fun d hd k => ?_⟩
  · exact (hconj k i).trans
      ((congrArg (fun y => quartetPairingRepresentation (f (c i n.val)) y) hk).trans hrotate)
  · have hdj := hthird i j d hji.symm hd
    rw [hdj,hconj,hfix,map_one,map_one]
    rfl

/-- info: 'Erdos1162.two_quartet_localized_cubic_mover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_localized_cubic_mover

end Erdos1162
