module

public import Erdos1162.BinaryHighTopQuotientCheck
public import Erdos1162.BinaryTopQuotientCenter

/-!
# Quotient envelope counts for the high tops

Relates tree-word census masks to subgroup orders, word membership and containment. For represented
kernel and denominator spaces, `fixedAxis_card_le_codes` bounds the fixed axis by the number of
carry codes when the top contains `finBlock`, and `topAxis_card_le_codes` bounds the top axis by the
number of quotient actor words for a checked rank-five pair. The top image of a normal subgroup
passes the displacement test for the rows encoding the kernel and its intersection with that
subgroup (`denominator_top_test`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.BinaryHighTop

open Equiv TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule

theorem subgroup_card_eq_row {G : Subgroup Element} {m : Mask}
    (hm : IndexTwoCensus.members G = maskRow m) : Nat.card G = (maskRow m).card := by
  classical
  rw [← hm,Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype (IndexTwoCensus.members G) (fun _ => IndexTwoCensus.mem_members)

theorem mem_group_iff_mem_topWords {G : Subgroup Element} {m : Mask}
    (hm : IndexTwoCensus.members G = maskRow m) (w : Fin 128) :
    (⟨w⟩ : Element) ∈ G ↔ w ∈ topWords m := by
  rw [← IndexTwoCensus.mem_members,hm,mem_maskRow,mem_topWords]
  rfl

theorem subgroup_mask_join {G H : Subgroup Element} {m n : Mask}
    (hm : IndexTwoCensus.members G = maskRow m) (hn : IndexTwoCensus.members H = maskRow n)
    (hGH : G ≤ H) : m ||| n = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or]
  cases hm' : m.getLsbD i
  · simp
  · let w : Fin 128 := ⟨i,hi⟩
    have hG : (⟨w⟩ : Element) ∈ G := (mem_group_iff_mem_topWords hm w).mpr
      ((mem_topWords m w).mpr hm')
    have hn' := (mem_topWords n w).mp ((mem_group_iff_mem_topWords hn w).mp (hGH hG))
    change n.getLsbD i = true at hn'
    rw [hn',Bool.true_or]

theorem card_comap_elementPermutation (J : Subgroup (Perm (Fin 8))) (hJ : J ≤ elementPermutation.range) :
    Nat.card (J.comap elementPermutation) = Nat.card J := by
  have he := Subgroup.equivMapOfInjective (J.comap elementPermutation) elementPermutation
    elementPermutation_injective
  rw [Nat.card_congr he.toEquiv,Subgroup.map_comap_eq_self hJ]

private theorem vector_actWord_top {T : Subgroup (Perm (Fin 8))}
    (g : T) (w : Fin 128) (hg : g.val = elementPermutation ⟨w⟩) (a : BitVec 8) :
    vector (actWord w a ^^^ a) = shift g⁻¹ (vector a) + vector a := by
  funext i
  rw [vector_xor,Pi.add_apply,Pi.add_apply,vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) + vector a i = vector a (g.val i) + vector a i
  rw [hg,elementPermutation_apply,action_word_eq_bitAction]

theorem fixedAxis_card_le_codes {T : Subgroup (Perm (Fin 8))}
    {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {k a : Fin 15}
    (hE : ExtraspecialBlock.finBlock ≤ T)
    (hK : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {v // BinaryTopQuotient.fixedAxis T K A v} ≤ (carryFixedCodes k a).length := by
  let f (v : {v // BinaryTopQuotient.fixedAxis T K A v}) : {v // fixedAxis K A v} :=
    ⟨v.val,v.property.1,fun g => v.property.2 ⟨g.val,hE g.property⟩⟩
  refine (Nat.card_le_card_of_injective f ?_).trans (fixed_axis_le hK hA)
  intro v w hvw
  apply Subtype.ext
  exact congrArg (fun x : {v // fixedAxis K A v} => x.val) hvw

theorem topAxis_card_le_codes {G : Subgroup Element} {m j : Mask}
    {T J : Subgroup (Perm (Fin 8))} {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {k a : Fin 15}
    (hT : T = G.map elementPermutation)
    (hm : IndexTwoCensus.members G = maskRow m)
    (hj : IndexTwoCensus.members (J.comap elementPermutation) = maskRow j)
    (hpair : RankFivePair m k)
    (hK : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g // BinaryTopQuotient.topAxis T K A J g} ≤ (quotientActorWords m k a j).length := by
  classical
  have hword (g : T) : ∃ w : Fin 128, w ∈ topWords m ∧ g.val = elementPermutation ⟨w⟩ := by
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp (hT.le g.property)
    exact ⟨x.val,(mem_group_iff_mem_topWords hm x.val).mp hx,he.symm⟩
  let f (g : {g // BinaryTopQuotient.topAxis T K A J g}) :
      {w : Fin 128 // w ∈ quotientActorWords m k a j} := by
    let w := (hword g.val).choose
    obtain ⟨hwm,hwg⟩ := (hword g.val).choose_spec
    refine ⟨w,List.mem_filter.mpr ⟨hwm,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩⟩
    · apply List.all_eq_true.mpr
      intro v hv
      apply (hA _).mp
      rw [vector_actWord_top g.val w hwg]
      exact g.property.1 (vector v) ((hK v).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hv)))
    · apply List.all_eq_true.mpr
      intro u hu
      have hut := actorTest_mem_top hpair hu
      have huG := (mem_group_iff_mem_topWords hm u).mpr hut
      let t : T := ⟨elementPermutation ⟨u⟩,hT.ge ⟨⟨u⟩,huG,rfl⟩⟩
      have huJ : (⟨commutatorWord w u⟩ : Element) ∈ J.comap elementPermutation := by
        change elementPermutation ⟨commutatorWord w u⟩ ∈ J
        rw [commutatorWord_action,← hwg]
        exact g.property.2 t
      exact (mem_topWords j _).mp ((mem_group_iff_mem_topWords hj _).mp huJ)
  apply card_code_list _ f
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  have hwh : (hword g.val).choose = (hword h.val).choose := congrArg Subtype.val he
  rw [(hword g.val).choose_spec.2,(hword h.val).choose_spec.2,hwh]

open scoped commutatorElement

/-- The denominator's top image acts trivially on the actual quotient flip space. -/
theorem denominator_top_test {X : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (N : Subgroup U) [N.Normal]
    {k a : Fin 15} {j : Mask}
    (hj : IndexTwoCensus.members ((N.map F.blockPerm).comap elementPermutation) = maskRow j)
    (hk : ∀ v : BitVec 8, vector v ∈ F.normalSpace F.blockKernel le_rfl ↔
      inMask (moduleMask k) v = true)
    (ha : ∀ v : BitVec 8, vector v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right ↔
      inMask (moduleMask a) v = true) :
    (topWords j).all (trivialOnKernel k a) = true := by
  apply List.all_eq_true.mpr
  intro w hw
  have htop := (mem_group_iff_mem_topWords hj w).mpr hw
  obtain ⟨u,hu,hwu⟩ := htop
  let g : F.blockPerm.range := F.blockPerm.rangeRestrict u
  apply List.all_eq_true.mpr
  intro v hv
  have hvK := (hk v).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hv))
  obtain ⟨x,hx⟩ := hvK
  let y : F.blockKernel := ⟨x.val,x.property⟩
  let d : F.blockKernel := MulAut.conjNormal u⁻¹ y * y⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel :=
    ⟨Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator
      (N.inv_mem hu) (Subgroup.mem_top _)),d.property⟩
  have hbits : F.displacement d = shift g⁻¹ (vector v) + vector v := by
    change F.displacement (↑(MulAut.conjNormal u⁻¹ y * y⁻¹) : U) = _
    rw [F.bits_commutator_eq_top_difference,map_inv]
    change shift g⁻¹ (F.displacement y) + F.displacement y = _
    rw [show F.displacement y = vector v from hx]
  apply (ha _).mp
  rw [vector_actWord_top g w hwu,← hbits]
  exact ⟨⟨d.val,hd⟩,rfl⟩

end Erdos1162.BinaryHighTop
