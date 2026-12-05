module

public import Erdos1162.BinaryExtraspecialNormalFAxisCheck
public import Erdos1162.BinaryExtraspecialNormalFCenter

/-!
# Axis envelopes for the extraspecial Normal-F bounds

Transfers the coded checks to actual subspaces: the fixed axis, the top axis and the central top
axis are bounded by the lengths of the corresponding coded lists (`fixed_axis_le`, `top_axis_le`,
`central_axis_le`). `normalF_axis_envelope` then gives, for every head-two stable extraspecial
kernel `K` and stable `A ≤ K`, exponents `d`, `z` bounding the derived and central contributions
with `4d + 5z ≤ 32` and `z ≤ 4`.
-/

public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight BinaryPermutationGeneration

/-- A finite type injected into a list of codes has cardinality at most its length. -/
theorem card_code_list {C : Type*} {α : Type*} [DecidableEq α]
    (l : List α) (f : C → {a : α // a ∈ l}) (hf : Function.Injective f) :
    Nat.card C ≤ l.length := by
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_le l

/-- A coded displacement is the corresponding displacement in the actual permutation module. -/
theorem vector_word_difference {g : finBlock} {w : Fin 128}
    (hg : g.val = action (word w)) (a : BitVec 8) :
    vector (actWord w a ^^^ a) = shift g⁻¹ (vector a) + vector a := by
  funext i
  rw [vector_xor,Pi.add_apply,Pi.add_apply,vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) + vector a i = vector a (g.val i) + vector a i
  rw [hg]

variable {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {k a : Fin 15}

/-- The coded test on generators bounds the actual fixed-vector axis. -/
theorem fixed_axis_le (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {v : Fin 8 → ZMod 2 // fixedAxis K A v} ≤ (carryFixedCodes k a).length := by
  classical
  let e := Equiv.ofBijective vector ⟨vector_injective,vector_surjective⟩
  let f (v : {v : Fin 8 → ZMod 2 // fixedAxis K A v}) : {b : BitVec 8 // b ∈ carryFixedCodes k a} := by
    let b := e.symm v.val
    have hb : vector b = v.val := e.apply_symm_apply v.val
    refine ⟨b,List.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact (inMask_span b _).mp ((hk b).mp (hb.symm ▸ v.property.1))
    · apply List.all_eq_true.mpr
      intro j _
      have hw : carryGenerator j ∈ actionWords := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_finRange _,(show ∀ j : Fin 4,
          blockWordMask.testBit (carryGenerator j).val = true by decide +kernel) j⟩
      let g : finBlock := ⟨action (word (carryGenerator j)),(mem_actionWords _).mp hw⟩
      apply (ha _).mp
      rw [vector_word_difference (g := g) rfl,hb]
      exact v.property.2 g
  apply card_code_list _ f
  intro v w h
  apply Subtype.ext
  exact e.symm.injective (congrArg Subtype.val h)

private noncomputable def wordFor (g : finBlock) : Fin 128 :=
  (mem_finBlock_iff_exists_masked_word.mp g.property).choose

private theorem wordFor_spec (g : finBlock) :
    wordFor g ∈ actionWords ∧ g.val = action (word (wordFor g)) := by
  obtain ⟨hw,he⟩ := (mem_finBlock_iff_exists_masked_word.mp g.property).choose_spec
  exact ⟨List.mem_filter.mpr ⟨List.mem_finRange _,hw⟩,he⟩

private theorem wordFor_injective : Function.Injective wordFor := by
  intro g h he
  apply Subtype.ext
  rw [(wordFor_spec g).2,(wordFor_spec h).2,he]

private theorem wordFor_mem_admissible (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) (g : finBlock)
    (hg : topAxis K A g) : wordFor g ∈ axisTrivialWords k a := by
  apply List.mem_filter.mpr
  refine ⟨(wordFor_spec g).1,List.all_eq_true.mpr ?_⟩
  intro v hv
  apply (ha _).mp
  rw [vector_word_difference (wordFor_spec g).2]
  exact hg (vector v) ((hk v).mpr
    ((inMask_span v _).mpr (basis_mem_codedSpan hv)))

/-- The coded test on basis vectors bounds the actual top axis. -/
theorem top_axis_le (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g : finBlock // topAxis K A g} ≤ (axisTrivialWords k a).length := by
  apply card_code_list _ (fun g => ⟨wordFor g.val,wordFor_mem_admissible hk ha g.val g.property⟩)
  intro g h he
  exact Subtype.ext (wordFor_injective (congrArg Subtype.val he))

/-- The coded test on the central group elements bounds the actual central top axis. -/
theorem central_axis_le (hk : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g : finBlock // centralTopAxis K A g} ≤ (axisTrivialCentralWords k a).length := by
  let f (g : {g : finBlock // centralTopAxis K A g}) :
      {w : Fin 128 // w ∈ axisTrivialCentralWords k a} := by
    refine ⟨wordFor g.val,List.mem_filter.mpr
      ⟨wordFor_mem_admissible hk ha g.val g.property.2,?_⟩⟩
    have hc : (⟨action (word (wordFor g.val)),(mem_actionWords _).mp (wordFor_spec g.val).1⟩ :
        finBlock) = g.val := Subtype.ext (wordFor_spec g.val).2.symm
    have hw := eq_zero_or_eq_120_of_mem_center (wordFor_spec g.val).1 (hc.symm ▸ g.property.1)
    simpa only [Bool.or_eq_true_iff,beq_iff_eq] using hw
  apply card_code_list _ f
  intro g h he
  exact Subtype.ext (wordFor_injective (congrArg Subtype.val he))

/-- Inclusion of two actual subspaces implies inclusion of their masks. -/
theorem mask_join_of_subspace_le {P Q : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    {m n : BitVec 256} (hm : ∀ b, vector b ∈ P ↔ inMask m b = true)
    (hn : ∀ b, vector b ∈ Q ↔ inMask n b = true) (hpq : P ≤ Q) :
    m ||| n = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or]
  cases h : m.getLsbD i
  · simp
  · have he := (hn (BitVec.ofFin ⟨i,hi⟩)).mp (hpq ((hm _).mpr h))
    change n.getLsbD i = true at he
    rw [he,Bool.true_or]

private theorem card_intersectionCodes {R : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hr : ∀ v, vector v ∈ R ↔ inMask (augmentationMask k) v = true)
    (ha : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) = (axisAugmentationCodes k a).length := by
  classical
  let f (v : {v : BitVec 8 // v ∈ axisAugmentationCodes k a}) :
      (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) := by
    have h := List.mem_filter.mp v.property
    exact ⟨vector v.val,(ha _).mpr ((inMask_span _ _).mpr h.1),(hr _).mpr h.2⟩
  let e := Equiv.ofBijective f (by
    constructor
    · intro x y h
      exact Subtype.ext (vector_injective (congrArg Subtype.val h))
    · intro v
      obtain ⟨b,hb⟩ := vector_surjective v.val
      have he : vector b ∈ A ⊓ R := hb.symm ▸ v.property
      exact ⟨⟨b,List.mem_filter.mpr ⟨(inMask_span _ _).mp ((ha _).mp he.1),
        (hr _).mp he.2⟩⟩,Subtype.ext hb⟩)
  rw [← Nat.card_congr e]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  have hn : (axisAugmentationCodes k a).Nodup := (axis_codedSpan_nodup a).1.filter _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup hn]

/-- All head-two extraspecial kernels and all literal stable subspaces admit
joint bounds for the derived and center contributions. -/
theorem normalF_axis_envelope (hK : Stable finBlock K) (hA : Stable finBlock A) (hAK : A ≤ K)
    (hcard : Nat.card K = 4 * Nat.card (binaryAugmentation finBlock K)) :
    let R := binaryAugmentation finBlock K
    ∃ d z : ℕ,
      2 * Nat.card R ≤ Nat.card (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) * 2^d ∧
      Nat.card {v : Fin 8 → ZMod 2 // fixedAxis K A v} *
        Nat.card {g : finBlock // centralTopAxis K A g} ≤ Nat.card A * 2^z ∧
      4*d + 5*z ≤ 32 ∧ z ≤ 4 ∧
      (R ≤ A ∨ ∃ zn : ℕ,
        Nat.card {v : Fin 8 → ZMod 2 // fixedAxis K A v} *
          Nat.card {g : finBlock // topAxis K A g} ≤ 2 * Nat.card A * 2^zn ∧
        4*d + 5*zn ≤ 32 ∧ zn ≤ 4) := by
  let R := binaryAugmentation finBlock K
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨a,ha⟩ := exists_moduleMask A hA
  have hr (b : BitVec 8) : vector b ∈ R ↔ inMask (augmentationMask k) b = true := by
    rw [show R = binaryAugmentation finBlock K from rfl,augmentation_eq_submoduleOfCodes K k hk,
      mem_submoduleOfCodes,augmentationMask,inMask_span]
  have hks : Nat.card K = axisCodeCount k := card_of_codedSpan K (moduleBasis k)
    (axis_codedSpan_nodup k).1 (fun v => (hk v).trans (inMask_span _ _))
  have has : Nat.card A = axisCodeCount a := card_of_codedSpan A (moduleBasis a)
    (axis_codedSpan_nodup a).1 (fun v => (ha v).trans (inMask_span _ _))
  have hrs : Nat.card R = axisAugmentationCount k := card_of_codedSpan R (augmentationBasis k)
    (axis_codedSpan_nodup k).2 (fun v => (hr v).trans (inMask_span _ _))
  have his := card_intersectionCodes hr ha
  have hhead : axisCodeCount k = 4 * axisAugmentationCount k := by
    rw [← hks,← hrs]
    exact hcard
  obtain ⟨d,z,hd,hz,hcost,hzle,hother⟩ :=
    exists_axis_exponents k a hhead (mask_join_of_subspace_le ha hk hAK)
  refine ⟨d.val,z.val,?_,?_,hcost,hzle,?_⟩
  · rwa [hrs,his]
  · rw [has]
    exact (Nat.mul_le_mul (fixed_axis_le hk ha) (central_axis_le hk ha)).trans hz
  · rcases hother with hRA | ⟨zn,hn,hcost⟩
    · left
      intro v hv
      obtain ⟨w,rfl⟩ := vector_surjective v
      exact (ha w).mpr (mask_transfer hRA ((hr w).mp hv))
    · right
      refine ⟨zn.val,?_,hcost,Nat.le_of_lt_succ zn.isLt⟩
      rw [has]
      exact (Nat.mul_le_mul (fixed_axis_le hk ha) (top_axis_le hk ha)).trans hn

end Erdos1162.ExtraspecialBinaryModule
