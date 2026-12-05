module

public import Erdos1162.AffineFunctionCharts
public import Erdos1162.BinaryRegularFullConstantRadical
public import Erdos1162.RegularPairConfiguration
import Mathlib.Tactic.NormNum

/-!
# Six generators of the sixteen-point affine flip group

`binaryPairLabels` identifies the eight pair labels with binary digit vectors. The translations form
the regular group `octetTranslationGroup` of order eight, and its affine functions form
`affineFlipDisplacementSpace`. The six involutions `affineFlipGeneratorPerm` generate the
sixteen-point affine flip group of order 128, and `exists_blockPerm_eq_affineFlipGeneratorPerm`
gives a lift of each generator whenever the relabelled block image equals that group.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.RegularOuterCarry

open Equiv
open scoped BigOperators

/-- The three binary digits of a pair label in the affine flip numbering. -/
def binaryPairLabels : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun j := digitVector 3 j
  invFun a := ⟨((a 0).val + 2 * (a 1).val + 4 * (a 2).val) % 8,
    Nat.mod_lt _ (by decide)⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The change from the K33 pair labels to the affine flip pair numbers. -/
def affinePairLabels : Fin 8 ≃ Fin 8 :=
  pairLabelEquiv.trans binaryPairLabels.symm

private theorem affinePairLabels_eq_carryPairLabel :
    ∀ j : Fin 8, affinePairLabels j = carryPairLabel j := by
  decide +kernel

/-- Translation of the pair labels by a vector of their three binary digits. -/
def octetTranslation (t : Fin 3 → ZMod 2) : Perm (Fin 8) :=
  affinePairLabels.permCongr (pairTranslation t)

/-- Conjugation into the affine flip numbering sends a K33 pair translation to the
translation of the corresponding binary digit vector. -/
theorem binaryPairLabels_octetTranslation (t : Fin 3 → ZMod 2) (j : Fin 8) :
    binaryPairLabels (octetTranslation t j) = binaryPairLabels j + t := by
  change binaryPairLabels (affinePairLabels (pairTranslation t (affinePairLabels.symm j))) = _
  rw [show ∀ x, binaryPairLabels (affinePairLabels x) = pairLabel x from fun x =>
    binaryPairLabels.apply_symm_apply (pairLabelEquiv x), pairLabel_pairTranslation]
  change pairLabelEquiv (pairLabelEquiv.symm (binaryPairLabels j)) + t = _
  rw [Equiv.apply_symm_apply]

/-- The translation subgroup of the eight pair labels in the affine flip numbering. -/
def octetTranslationGroup : Subgroup (Perm (Fin 8)) :=
  RegularPairConfiguration.pairGroup.map affinePairLabels.permCongrHom.toMonoidHom

/-- Every element of the pair translation subgroup is translation by a binary digit vector. -/
theorem mem_octetTranslationGroup {p : Perm (Fin 8)} :
    p ∈ octetTranslationGroup ↔ ∃ t, octetTranslation t = p := by
  exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨pairTranslation t, ⟨t, rfl⟩, h⟩⟩

private theorem octetTranslation_injective : Function.Injective octetTranslation := by
  intro a b h
  have ha := binaryPairLabels_octetTranslation a 0
  rw [h, binaryPairLabels_octetTranslation] at ha
  exact add_left_cancel ha.symm

/-- The eight pair translations have order eight, square to the identity and act regularly. -/
theorem octetTranslationGroup_regular :
    Nat.card octetTranslationGroup = 8 ∧ (∀ p : octetTranslationGroup, p ^ 2 = 1) ∧
      ∀ j k : Fin 8, ∃! p : octetTranslationGroup, p.val j = k := by
  let f (t : Fin 3 → ZMod 2) : octetTranslationGroup :=
    ⟨octetTranslation t, mem_octetTranslationGroup.mpr ⟨t, rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h => octetTranslation_injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨a, ha⟩ := mem_octetTranslationGroup.mp hp
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨?_, ?_, fun j k => ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_fun]
    simp
  · intro p
    obtain ⟨a, rfl⟩ := hs p
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply binaryPairLabels.injective
    change binaryPairLabels ((octetTranslation a * octetTranslation a) j) = binaryPairLabels j
    rw [Perm.mul_apply, binaryPairLabels_octetTranslation, binaryPairLabels_octetTranslation,
      add_assoc, show a + a = 0 from funext (fun i => CharTwo.add_self_eq_zero (a i)), add_zero]
  · let t := binaryPairLabels k - binaryPairLabels j
    refine ⟨f t, binaryPairLabels.injective ?_, fun p hp => ?_⟩
    · change binaryPairLabels (octetTranslation t j) = _
      rw [binaryPairLabels_octetTranslation, add_sub_cancel]
    · obtain ⟨a, rfl⟩ := hs p
      apply congrArg f
      have h := congrArg binaryPairLabels hp
      change binaryPairLabels (octetTranslation a j) = _ at h
      rw [binaryPairLabels_octetTranslation] at h
      exact eq_sub_of_add_eq (by rwa [add_comm])

/-- The pair translations are transitive on the eight pairs. -/
theorem octetTranslationGroup_isPretransitive : MulAction.IsPretransitive octetTranslationGroup (Fin 8) :=
  ⟨fun j k => (octetTranslationGroup_regular.2.2 j k).exists⟩

/-- The affine displacement space of P00 in the binary digit numbering of the pairs. -/
def affineFlipDisplacementSpace : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  (linearMapOfCodes 8 ![255, 170, 204, 240]).range

private theorem exists_octetTranslation_coordinates :
    ∃ d : octetTranslationGroup → (Fin 3 → ZMod 2), Function.Surjective d ∧
      ∀ p j, binaryPairLabels (p.val j) = binaryPairLabels j + d p := by
  let d (p : octetTranslationGroup) := binaryPairLabels (p.val 0) - binaryPairLabels 0
  have hd (t : Fin 3 → ZMod 2) : binaryPairLabels (octetTranslation t 0) - binaryPairLabels 0 = t := by
    rw [binaryPairLabels_octetTranslation, add_comm, add_sub_cancel_right]
  refine ⟨d, fun t => ⟨⟨octetTranslation t, mem_octetTranslationGroup.mpr ⟨t, rfl⟩⟩, hd t⟩, ?_⟩
  rintro ⟨p, hp⟩ j
  obtain ⟨t, rfl⟩ := mem_octetTranslationGroup.mp hp
  change binaryPairLabels (octetTranslation t j) =
    binaryPairLabels j + (binaryPairLabels (octetTranslation t 0) - binaryPairLabels 0)
  rw [hd, binaryPairLabels_octetTranslation]

private theorem mem_affineFunctions_octetTranslationGroup_iff {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions octetTranslationGroup ↔ ∃ a, affineFunctionInChart binaryPairLabels a = f := by
  obtain ⟨d, hd, he⟩ := exists_octetTranslation_coordinates
  exact mem_affineFunctions_iff_exists_coefficients binaryPairLabels d hd he

private theorem affineFunctionInChart_binaryPairLabels_eq_columns :
    ∀ (a : ZMod 2) (v : Fin 3 → ZMod 2) (j : Fin 8),
      affineFunctionInChart binaryPairLabels (a, v) j =
        linearMapOfCodes 8 ![255, 170, 204, 240] (Fin.cons a v) j := by
  decide +kernel

/-- The affine functions of the listed pair translations form the displacement space of P00. -/
theorem affineFunctions_octetTranslationGroup_eq :
    affineFunctions octetTranslationGroup = affineFlipDisplacementSpace := by
  ext f
  rw [mem_affineFunctions_octetTranslationGroup_iff, affineFlipDisplacementSpace, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨a, v⟩, rfl⟩
    exact ⟨Fin.cons a v, funext (affineFunctionInChart_binaryPairLabels_eq_columns a v) |>.symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(a 0, fun j => a j.succ), ?_⟩
    have h : Fin.cons (a 0) (fun j : Fin 3 => a j.succ) = a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    exact (funext (affineFunctionInChart_binaryPairLabels_eq_columns _ _)).trans
      (congrArg (linearMapOfCodes 8 ![255, 170, 204, 240]) h)

/-- The six involutions of P00, in the specified order, as permutations of the numbered points. -/
def affineFlipGeneratorPerm (i : Fin 6) : Perm (Fin 16) where
  toFun := affineFlipGenerator i
  invFun := affineFlipGenerator i
  left_inv := generator_involution i
  right_inv := generator_involution i

/-- All six specified affine flip permutations square to the identity. -/
theorem affineFlipGeneratorPerm_sq_eq_one (i : Fin 6) : affineFlipGeneratorPerm i ^ 2 = 1 := by
  apply Equiv.ext
  intro j
  exact generator_involution i j

/-- The restrictions of the last three affine flip generators to the eight lower points. -/
def affinePairTranslationGenerator (i : Fin 3) : Perm (Fin 8) :=
  octetTranslation (Pi.single i 1)

/-- Each of the last three generators induces the listed translation on the lower points. -/
theorem affineFlipGeneratorPerm_translation_apply :
    ∀ (i : Fin 3) (j : Fin 8),
      affineFlipGeneratorPerm (Fin.natAdd 3 i) (Fin.castAdd 8 j) =
        Fin.castAdd 8 (affinePairTranslationGenerator i j) := by
  decide +kernel

private def supportedGenerator (p : Perm (Fin 16)) (a : ZMod 2) : Perm (Fin 16) :=
  if a = 0 then 1 else p

private def affineFlipWord (t : Fin 3 → ZMod 2) (a : ZMod 2 × (Fin 3 → ZMod 2)) : Perm (Fin 16) :=
  supportedGenerator (affineFlipGeneratorPerm 3) (t 0) *
    supportedGenerator (affineFlipGeneratorPerm 4) (t 1) *
    supportedGenerator (affineFlipGeneratorPerm 5) (t 2) *
    supportedGenerator (affineFlipGeneratorPerm 0 * affineFlipGeneratorPerm 3 *
      affineFlipGeneratorPerm 0 * affineFlipGeneratorPerm 3) a.1 *
    supportedGenerator (affineFlipGeneratorPerm 0) (a.2 0) *
    supportedGenerator (affineFlipGeneratorPerm 1) (a.2 1) *
    supportedGenerator (affineFlipGeneratorPerm 2) (a.2 2)

set_option maxRecDepth 10000 in
private theorem affineFlipWord_apply :
    ∀ (t : Fin 3 → ZMod 2) (a : ZMod 2 × (Fin 3 → ZMod 2)) (j : Fin 16),
      affineFlipWord t a j =
        affinePairPermutation (octetTranslation t) (affineFunctionInChart binaryPairLabels a) j := by
  decide +kernel

private theorem affineFlipGeneratorPerm_exists_parameters :
    ∀ i : Fin 6, ∃ (t : Fin 3 → ZMod 2) (a : ZMod 2 × (Fin 3 → ZMod 2)), ∀ j : Fin 16,
      affinePairPermutation (octetTranslation t) (affineFunctionInChart binaryPairLabels a) j =
        affineFlipGeneratorPerm i j := by
  intro i
  fin_cases i
  · refine ⟨0, (0, Pi.single 0 1), ?_⟩
    decide +kernel
  · refine ⟨0, (0, Pi.single 1 1), ?_⟩
    decide +kernel
  · refine ⟨0, (0, Pi.single 2 1), ?_⟩
    decide +kernel
  · refine ⟨Pi.single 0 1, (0, 0), ?_⟩
    decide +kernel
  · refine ⟨Pi.single 1 1, (0, 0), ?_⟩
    decide +kernel
  · refine ⟨Pi.single 2 1, (0, 0), ?_⟩
    decide +kernel

/-- The group generated by the six specified affine flip permutations. -/
def affineFlipGeneratorGroup : Subgroup (Perm (Fin 16)) :=
  Subgroup.closure (Set.range affineFlipGeneratorPerm)

/-- The affine flip group of the listed pair translations is generated by the six P00 permutations. -/
theorem affineFlipGroup_octetTranslationGroup_eq :
    affineFlipGroup octetTranslationGroup = affineFlipGeneratorGroup := by
  apply le_antisymm
  · intro p hp
    obtain ⟨q, hq, f, hf, rfl⟩ := mem_affineFlipGroup.mp hp
    obtain ⟨t, rfl⟩ := mem_octetTranslationGroup.mp hq
    obtain ⟨a, rfl⟩ := mem_affineFunctions_octetTranslationGroup_iff.mp hf
    rw [← Equiv.ext (affineFlipWord_apply t a)]
    have hgen (i : Fin 6) : affineFlipGeneratorPerm i ∈ affineFlipGeneratorGroup :=
      Subgroup.subset_closure (Set.mem_range_self i)
    have hword (s : Perm (Fin 16)) (h : s ∈ affineFlipGeneratorGroup) (z : ZMod 2) :
        supportedGenerator s z ∈ affineFlipGeneratorGroup := by
      by_cases hz : z = 0 <;> simp [supportedGenerator, hz, h]
    apply affineFlipGeneratorGroup.mul_mem
    repeat' first | apply affineFlipGeneratorGroup.mul_mem | apply hword | exact hgen _
  · rw [affineFlipGeneratorGroup, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨t, a, h⟩ := affineFlipGeneratorPerm_exists_parameters i
    exact mem_affineFlipGroup.mpr ⟨_, mem_octetTranslationGroup.mpr ⟨t, rfl⟩, _,
      mem_affineFunctions_octetTranslationGroup_iff.mpr ⟨a, rfl⟩, Equiv.ext h⟩

/-- The group generated by the six affine flip permutations has order 128. -/
theorem card_affineFlipGeneratorGroup : Nat.card affineFlipGeneratorGroup = 128 := by
  let : MulAction.IsPretransitive octetTranslationGroup (Fin 8) :=
    octetTranslationGroup_isPretransitive
  rw [← affineFlipGroup_octetTranslationGroup_eq]
  exact card_affineFlipGroup _ octetTranslationGroup_regular.1 octetTranslationGroup_regular.2.1

/-- The eight pair translations are generated by the restrictions of the last three P00 generators. -/
theorem octetTranslationGroup_eq_closure :
    octetTranslationGroup = Subgroup.closure (Set.range affinePairTranslationGenerator) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨t, rfl⟩ := mem_octetTranslationGroup.mp hp
    let H := Subgroup.closure (Set.range affinePairTranslationGenerator)
    have hgen (i : Fin 3) : affinePairTranslationGenerator i ∈ H :=
      Subgroup.subset_closure (Set.mem_range_self i)
    have hword (i : Fin 3) : (if t i = 0 then 1 else affinePairTranslationGenerator i) ∈ H := by
      by_cases hi : t i = 0 <;> simp [hi, hgen]
    have hformula : ∀ (t : Fin 3 → ZMod 2) (j : Fin 8), octetTranslation t j =
        ((if t 0 = 0 then 1 else affinePairTranslationGenerator 0) *
          (if t 1 = 0 then 1 else affinePairTranslationGenerator 1) *
          (if t 2 = 0 then 1 else affinePairTranslationGenerator 2) : Perm (Fin 8)) j := by
      decide +kernel
    rw [Equiv.ext (hformula t)]
    exact H.mul_mem (H.mul_mem (hword 0) (hword 1)) (hword 2)
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact mem_octetTranslationGroup.mpr ⟨Pi.single i 1, rfl⟩

private theorem mem_affineFunctions_regularPairGroup_iff_coefficients {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions RegularPairConfiguration.pairGroup ↔
      ∃ a, affineFunctionInChart pairLabelEquiv a = f := by
  let d (p : RegularPairConfiguration.pairGroup) := pairLabel (p.val 0) - pairLabel 0
  have hd (t : Fin 3 → ZMod 2) : pairLabel (pairTranslation t 0) - pairLabel 0 = t := by
    rw [pairLabel_pairTranslation, add_comm, add_sub_cancel_right]
  apply mem_affineFunctions_iff_exists_coefficients pairLabelEquiv d
  · intro t
    exact ⟨⟨pairTranslation t, ⟨t, rfl⟩⟩, hd t⟩
  · rintro ⟨p, hp⟩ j
    obtain ⟨t, rfl⟩ := RegularPairConfiguration.mem_pairGroup.mp hp
    change pairLabel (pairTranslation t j) =
      pairLabel j + (pairLabel (pairTranslation t 0) - pairLabel 0)
    rw [hd, pairLabel_pairTranslation]

/-- The affine displacement space in the K33 pair numbering is its regular configuration space. -/
theorem affineFunctions_regularPairGroup_eq :
    affineFunctions RegularPairConfiguration.pairGroup = RegularPairConfiguration.displacementSpace := by
  ext f
  rw [mem_affineFunctions_regularPairGroup_iff_coefficients, RegularPairConfiguration.mem_displacementSpace]
  constructor
  · rintro ⟨⟨c, a⟩, rfl⟩
    exact ⟨c, a 0, a 1, a 2, fun j => by
      simp [affineFunctionInChart, Fin.sum_univ_three, add_assoc]⟩
  · rintro ⟨c, a₀, a₁, a₂, hf⟩
    refine ⟨(c, ![a₀, a₁, a₂]), funext fun j => ?_⟩
    rw [hf]
    simp [affineFunctionInChart, Fin.sum_univ_three, add_assoc]

private theorem carryPointLabels_pair (j : Fin 8) (b : ZMod 2) :
    carryPointLabels (eightPairPointIndex (j, b)) =
      eightPairPointIndex (affinePairLabels j, b) := by
  simp [carryPointLabels, affinePairLabels_eq_carryPairLabel]

private theorem carryPointLabels_affinePairPermutation (p : Perm (Fin 8)) (f : Fin 8 → ZMod 2) :
    carryPointLabels.permCongr (affinePairPermutation p f) =
      affinePairPermutation (affinePairLabels.permCongr p) (f ∘ affinePairLabels.symm) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j, b⟩, rfl⟩ :=
    ((affinePairLabels.prodCongr (Equiv.refl (ZMod 2))).trans eightPairPointIndex).surjective x
  change (carryPointLabels.permCongr (affinePairPermutation p f))
    (eightPairPointIndex (affinePairLabels j, b)) =
    affinePairPermutation (affinePairLabels.permCongr p) (f ∘ affinePairLabels.symm)
      (eightPairPointIndex (affinePairLabels j, b))
  rw [← carryPointLabels_pair, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    affinePairPermutation_apply, carryPointLabels_pair, carryPointLabels_pair, affinePairPermutation_apply,
    Equiv.permCongr_apply, Equiv.symm_apply_apply, Function.comp_apply, Equiv.symm_apply_apply]

private theorem affineFunctions_comp_affinePairLabels_symm_iff {f : Fin 8 → ZMod 2} :
    f ∘ affinePairLabels.symm ∈ affineFunctions octetTranslationGroup ↔
      f ∈ affineFunctions RegularPairConfiguration.pairGroup := by
  have h (a : ZMod 2 × (Fin 3 → ZMod 2)) (j : Fin 8) :
      affineFunctionInChart binaryPairLabels a (affinePairLabels j) =
        affineFunctionInChart pairLabelEquiv a j := by
    simp [affineFunctionInChart, affinePairLabels]
  rw [mem_affineFunctions_octetTranslationGroup_iff, mem_affineFunctions_regularPairGroup_iff_coefficients]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, funext fun j => by rw [← h, ha, Function.comp_apply, Equiv.symm_apply_apply]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun j => ?_⟩
    have hj := h a (affinePairLabels.symm j)
    simpa only [Equiv.apply_symm_apply, ha, Function.comp_apply] using hj

/-- The affine flip group in the K33 numbering of the pairs is carried to the P00
numbering by the change of pair labels that preserves the fibre bit. -/
theorem map_carryPointLabels_affineFlipGroup_regularPairGroup :
    (affineFlipGroup RegularPairConfiguration.pairGroup).map carryPointLabels.permCongrHom.toMonoidHom =
      affineFlipGroup octetTranslationGroup := by
  ext s
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨p, hp, f, hf, rfl⟩ := mem_affineFlipGroup.mp hg
    exact mem_affineFlipGroup.mpr ⟨_, ⟨p, hp, rfl⟩, _, affineFunctions_comp_affinePairLabels_symm_iff.mpr hf,
      (carryPointLabels_affinePairPermutation p f).symm⟩
  · intro hs
    obtain ⟨q, ⟨p, hp, rfl⟩, f, hf, rfl⟩ := mem_affineFlipGroup.mp hs
    have hcomp : (f ∘ affinePairLabels) ∘ affinePairLabels.symm = f :=
      funext fun j => congrArg f (affinePairLabels.apply_symm_apply j)
    refine ⟨affinePairPermutation p (f ∘ affinePairLabels), mem_affineFlipGroup.mpr ⟨p, hp, _, ?_, rfl⟩, ?_⟩
    · exact affineFunctions_comp_affinePairLabels_symm_iff.mp (hcomp.symm ▸ hf)
    · change carryPointLabels.permCongr (affinePairPermutation p (f ∘ affinePairLabels)) = _
      rw [carryPointLabels_affinePairPermutation, hcomp]
      rfl

end Erdos1162.RegularOuterCarry

namespace Erdos1162.CyclicBlockCoordinates

open Equiv RegularOuterCarry

variable {I X : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
  {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- Under the split hypotheses with the pair translations of P00, the numbered block
group is exactly the subgroup generated by the six P00 generators. -/
theorem reindex_octetPointLabels_range_eq_affineFlipGeneratorGroup
    (houter : F.blockPerm.range = T)
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = octetTranslationGroup)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = affineFlipDisplacementSpace) :
    (F.reindex E.octetPointLabels).blockPerm.range = affineFlipGeneratorGroup := by
  rw [E.reindex_octetPointLabels_range_eq_affineFlipGroup F houter hzero htop
    (hdisp.trans affineFunctions_octetTranslationGroup_eq.symm), affineFlipGroup_octetTranslationGroup_eq]

/-- In the K33 regular configuration, compose the pair-numbering map with the binary
digit relabelling to obtain the block group in the precise P00 numbering. -/
theorem reindex_carryPointLabels_range_eq_affineFlipGeneratorGroup
    (houter : F.blockPerm.range = T)
    (hzero : ∀ p ∈ E.blockPerm.range, ∃ t : T, E.blockPerm t = p ∧ E.displacement t = 0)
    (htop : E.blockPerm.range = RegularPairConfiguration.pairGroup)
    (hdisp : E.displacementSubmodule E.blockKernel le_rfl = RegularPairConfiguration.displacementSpace) :
    (F.reindex (E.octetPointLabels.trans carryPointLabels)).blockPerm.range = affineFlipGeneratorGroup := by
  rw [F.reindex_range_blockPerm, houter]
  have he : (E.octetPointLabels.trans carryPointLabels).permCongrHom.toMonoidHom =
      carryPointLabels.permCongrHom.toMonoidHom.comp E.octetPointLabels.permCongrHom.toMonoidHom := rfl
  rw [he, ← Subgroup.map_map, E.map_octetPointLabels_eq_affineFlipGroup hzero htop
    (hdisp.trans affineFunctions_regularPairGroup_eq.symm),
    map_carryPointLabels_affineFlipGroup_regularPairGroup, affineFlipGroup_octetTranslationGroup_eq]

/-- When the block group in the chosen numbering is the affine flip group, every
listed generator lifts to an element of the original permutation group. -/
theorem exists_blockPerm_eq_affineFlipGeneratorPerm (e : I ≃ Fin 16)
    (h : (F.reindex e).blockPerm.range = affineFlipGeneratorGroup) (i : Fin 6) :
    ∃ u : U, (F.reindex e).blockPerm u = affineFlipGeneratorPerm i := by
  have hi : affineFlipGeneratorPerm i ∈ affineFlipGeneratorGroup :=
    Subgroup.subset_closure (Set.mem_range_self i)
  change affineFlipGeneratorPerm i ∈ (F.reindex e).blockPerm.range
  rwa [h]

end Erdos1162.CyclicBlockCoordinates
