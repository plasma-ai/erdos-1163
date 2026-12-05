module

public import Erdos1162.ExceptionalMaskTransport
public import Erdos1162.FastMaskComplete
public import Erdos1162.SectionCoverageBooleanData
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Dispatch of transitive 2-groups of order 32 on eight points

Generator rows checked by computation show that the retained nonextraspecial top, the permutation
image of the subgroup with census mask `112984386376317983100976908038895042645`, has rank at most
three (`canonical_rank_le_three`). Using the fast mask census, `inner_order_thirty_two_dispatch`
shows that every transitive 2-subgroup of `S_8` of order 32 has rank at most two, or has rank at
most three and a transitive cyclic subgroup, or is conjugate to `ExtraspecialBlock.finBlock` or to
that retained top.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.InnerOrderThirtyTwo

open TreeSylowEight

private structure GeneratorRow where
  mask : Mask
  seeds : List Element

private def generatorPairs : List GeneratorRow := [
  ⟨4050235191345198725203904916502612995, [⟨1⟩, ⟨10⟩]⟩,
  ⟨4988499503946589572771001576225554435, [⟨1⟩, ⟨14⟩]⟩,
  ⟨86608328059033922603608154638618470465, [⟨6⟩, ⟨11⟩]⟩,
  ⟨87077460221020038291127261229920453185, [⟨6⟩, ⟨9⟩]⟩,
  ⟨139568947876500663712225096350679695465, [⟨3⟩, ⟨40⟩]⟩,
  ⟨139568947876555277880612199649551319145, [⟨3⟩, ⟨41⟩]⟩,
  ⟨171658074537847838659917626931157410945, [⟨7⟩, ⟨10⟩]⟩,
  ⟨171814451928966824064914367969218413185, [⟨7⟩, ⟨9⟩]⟩,
  ⟨259199474627623104388971011897504563395, [⟨1⟩, ⟨42⟩]⟩]

private def standardRow : Mask := 112984386376317983100976908038895042645

private def generatorTriples : List GeneratorRow := [
  ⟨4237888033856722959720982217782996995, [⟨1⟩, ⟨12⟩, ⟨20⟩]⟩,
  ⟨171595523590343997248411934497397282945, [⟨7⟩, ⟨11⟩, ⟨19⟩]⟩,
  ⟨standardRow, [⟨2⟩, ⟨4⟩, ⟨41⟩]⟩]

private def GeneratorRow.reachable (r : GeneratorRow) : ℕ → List Element
  | 0 => [1]
  | n + 1 =>
    let ws := r.reachable n
    (ws ++ ws.flatMap (fun w => r.seeds.map (w * ·))).eraseDups

private def GeneratorRow.checked (r : GeneratorRow) (n : ℕ) : Prop :=
  r.seeds.length ≤ n ∧ (r.seeds.all (fun g => maskHas r.mask g)) = true ∧
    32 ≤ (r.reachable 8).toFinset.card

private instance (r : GeneratorRow) (n : ℕ) : Decidable (r.checked n) := by
  unfold GeneratorRow.checked
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem generatorPairs_checked : ∀ r ∈ generatorPairs, r.checked 2 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem generatorTriples_checked : ∀ r ∈ generatorTriples, r.checked 3 := by
  apply all_decide_sound
  decide +kernel

private theorem GeneratorRow.reachable_subset_closure (r : GeneratorRow) (n : ℕ) :
    ∀ x ∈ r.reachable n, x ∈ Subgroup.closure (r.seeds.toFinset : Set Element) := by
  let C := Subgroup.closure (r.seeds.toFinset : Set Element)
  induction n with
  | zero =>
    intro x hx
    have he : x = 1 := by simpa [GeneratorRow.reachable] using hx
    rw [he]
    exact C.one_mem
  | succ n ih =>
    intro x hx
    simp only [GeneratorRow.reachable,List.mem_eraseDups,List.mem_append,List.mem_flatMap,
      List.mem_map] at hx
    rcases hx with hx | ⟨y,hy,g,hg,rfl⟩
    · exact ih x hx
    · exact C.mul_mem (ih y hy) (Subgroup.subset_closure (List.mem_toFinset.mpr hg))

private theorem card_mask_eq_card_group {H : Subgroup Element} {m : Mask}
    (h : IndexTwoCensus.members H = maskRow m) :
    (maskRow m).card = Nat.card H := by
  let : Fintype H := Fintype.ofFinite H
  rw [← h, Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
    (fun _ => IndexTwoCensus.mem_members)).symm

private theorem mem_group_iff_mem_mask {H : Subgroup Element} {m : Mask}
    (h : IndexTwoCensus.members H = maskRow m) (g : Element) :
    g ∈ H ↔ maskHas m g := by
  rw [← IndexTwoCensus.mem_members,h,mem_maskRow]

private theorem GeneratorRow.rank_le (r : GeneratorRow) {n : ℕ} (hr : r.checked n)
    (H : Subgroup Element) (hH : IndexTwoCensus.members H = maskRow r.mask)
    (hcard : Nat.card H = 32) : Group.rank H ≤ n := by
  classical
  let S : Finset Element := r.seeds.toFinset
  let C := Subgroup.closure (S : Set Element)
  have hCH : C ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro x hx
    exact (mem_group_iff_mem_mask hH _).mpr
      (List.all_eq_true.mp hr.2.1 _ (List.mem_toFinset.mp hx))
  let found := (r.reachable 8).toFinset
  let lift (x : found) : C := ⟨x.val,r.reachable_subset_closure 8 x.val
    (List.mem_toFinset.mp x.property)⟩
  have hle := Nat.card_le_card_of_injective lift
    (fun x y h => Subtype.ext (congrArg (fun z : C => z.val) h))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hle
  change (r.reachable 8).toFinset.card ≤ Nat.card C at hle
  have heq : C = H := Subgroup.eq_of_le_of_card_ge hCH (by rw [hcard]; exact hr.2.2.trans hle)
  have hrank := Subgroup.rank_closure_finset_le_card S
  change Group.rank C ≤ S.card at hrank
  exact (Group.rank_congr (MulEquiv.subgroupCongr heq)).ge.trans
    (hrank.trans ((List.toFinset_card_le _).trans hr.1))

private theorem triples_rank_le_three {H : Subgroup Element} (m : Mask)
    (hm : m ∈ generatorTriples.map GeneratorRow.mask)
    (hH : IndexTwoCensus.members H = maskRow m) (hcard : Nat.card H = 32) :
    Group.rank H ≤ 3 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact r.rank_le (generatorTriples_checked r hr) H hH hcard

/-- The retained nonextraspecial order-32 top is generated by three elements. -/
theorem canonical_rank_le_three {H : Subgroup Element}
    (hH : IndexTwoCensus.members H = maskRow (112984386376317983100976908038895042645 : Mask)) :
    Group.rank (H.map elementPermutation) ≤ 3 := by
  change IndexTwoCensus.members H = maskRow standardRow at hH
  have hcard : Nat.card H = 32 := (card_mask_eq_card_group hH).symm.trans (by decide +kernel)
  have h := triples_rank_le_three standardRow (by decide +kernel) hH hcard
  exact (Group.rank_congr (H.equivMapOfInjective elementPermutation elementPermutation_injective)).ge.trans h

private def cycleWords : List (Mask × Element) := [
  (4237888033856722959720982217782996995, ⟨13⟩),
  (171595523590343997248411934497397282945, ⟨11⟩)]

private def cycleWordChecked (r : Mask × Element) : Prop :=
  maskHas r.1 r.2 ∧ ∀ x y : Fin 8, ∃ n : Fin 8, bitAction (r.2^n.val).val x = y

private instance (r : Mask × Element) : Decidable (cycleWordChecked r) := by
  unfold cycleWordChecked
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem cycleWords_checked : ∀ r ∈ cycleWords, cycleWordChecked r := by
  apply all_decide_sound
  decide +kernel

private theorem exists_transitive_cyclic_subgroup
    {T : Subgroup (Perm (Fin 8))} {H : Subgroup Element} {p : Perm (Fin 8)}
    (e : T ≃* H) (he : ∀ t : T, elementPermutation (e t).val = MulAut.conj p t.val)
    (r : Mask × Element) (hr : cycleWordChecked r)
    (hH : IndexTwoCensus.members H = maskRow r.1) :
    ∃ g : T, IsPretransitive (Subgroup.zpowers g) (Fin 8) := by
  let g := e.symm ⟨r.2,(mem_group_iff_mem_mask hH _).mpr hr.1⟩
  have hval : (e g).val = r.2 := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨g,⟨fun x y => ?_⟩⟩
  obtain ⟨n,hn⟩ := hr.2 (p x) (p y)
  refine ⟨⟨g^n.val,Subgroup.npow_mem_zpowers _ _⟩,?_⟩
  have hh := congrArg (fun q : Perm (Fin 8) => q (p x)) (he (g^n.val))
  rw [elementPermutation_apply,map_pow,Subgroup.coe_pow,hval,hn,MulAut.conj_apply] at hh
  change p y = p ((g^n.val).val (p.symm (p x))) at hh
  rw [p.symm_apply_apply] at hh
  exact p.injective hh.symm

private def relabeledRow : Mask := 338953159128334988727876886729473392895

private def lastSwap : Element := ⟨64⟩

private theorem lastSwap_checked (g : Element) :
    maskHas standardRow g ↔ maskHas relabeledRow (lastSwap⁻¹ * g * lastSwap) := by
  revert g
  decide +kernel

private theorem relabel_row (H : Subgroup Element)
    (hH : IndexTwoCensus.members H = maskRow relabeledRow) :
    IndexTwoCensus.members (H.map (MulAut.conj lastSwap).toMonoidHom) = maskRow standardRow := by
  ext g
  rw [IndexTwoCensus.mem_members,mem_maskRow,lastSwap_checked,
    ← mem_group_iff_mem_mask hH]
  constructor
  · rintro ⟨x,hx,he⟩
    change lastSwap * x * lastSwap⁻¹ = g at he
    rw [← he]
    simpa [← mul_assoc, mul_assoc lastSwap⁻¹ lastSwap] using hx
  · intro hg
    refine ⟨lastSwap⁻¹ * g * lastSwap,hg,?_⟩
    change lastSwap * (lastSwap⁻¹ * g * lastSwap) * lastSwap⁻¹ = g
    group

private theorem transport_relabeled_row
    {T : Subgroup (Perm (Fin 8))} {H : Subgroup Element} (p : Perm (Fin 8))
    (hT : T.map (MulAut.conj p).toMonoidHom = H.map elementPermutation)
    (hH : IndexTwoCensus.members H = maskRow relabeledRow) :
    ∃ (q : Perm (Fin 8)) (J : Subgroup Element),
      T.map (MulAut.conj q).toMonoidHom = J.map elementPermutation ∧
        IndexTwoCensus.members J = maskRow standardRow := by
  refine ⟨elementPermutation lastSwap * p,H.map (MulAut.conj lastSwap).toMonoidHom,?_,relabel_row H hH⟩
  have hcomp₁ : (MulAut.conj (elementPermutation lastSwap * p)).toMonoidHom =
      (MulAut.conj (elementPermutation lastSwap)).toMonoidHom.comp (MulAut.conj p).toMonoidHom := by
    ext y
    simp [MulAut.conj_apply,mul_assoc]
  have hcomp₂ : (MulAut.conj (elementPermutation lastSwap)).toMonoidHom.comp elementPermutation =
      elementPermutation.comp (MulAut.conj lastSwap).toMonoidHom := by
    ext g
    simp [MulAut.conj_apply]
  rw [hcomp₁,← Subgroup.map_map,hT,Subgroup.map_map,hcomp₂,← Subgroup.map_map]

private def groupsCovered (m : Mask) : Prop :=
  m ∈ generatorPairs.map GeneratorRow.mask ∨ m ∈ cycleWords.map Prod.fst ∨
    m = exceptionalSectionMask ∨ m = standardRow ∨ m = relabeledRow

private instance (m : Mask) : Decidable (groupsCovered m) := by
  unfold groupsCovered
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem order32_groups_covered :
    ∀ m ∈ transitiveSectionMasks, (maskRow m).card = 32 → groupsCovered m := by
  apply all_decide_sound
  decide +kernel

/-- Every transitive binary order-32 top has at most two generators, contains
a transitive cyclic subgroup, or has one of the two retained point actions. -/
theorem inner_order_thirty_two_dispatch (T : Subgroup (Perm (Fin 8))) (hT : IsPGroup 2 T)
    [IsPretransitive T (Fin 8)] (hcard : Nat.card T = 32) :
    Group.rank T ≤ 2 ∨
      (Group.rank T ≤ 3 ∧ ∃ g : T, IsPretransitive (Subgroup.zpowers g) (Fin 8)) ∨
      (∃ p : Perm (Fin 8), T.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock) ∨
      (∃ (p : Perm (Fin 8)) (H : Subgroup Element),
        T.map (MulAut.conj p).toMonoidHom = H.map elementPermutation ∧
          IndexTwoCensus.members H = maskRow (112984386376317983100976908038895042645 : Mask)) := by
  obtain ⟨p,H,e,he,htrans⟩ := transport_ambient T hT
  obtain ⟨m,hm,hH⟩ := fast_census_complete H
  have hHcard := (Nat.card_congr e.toEquiv).symm.trans hcard
  have hmaskCard := (card_mask_eq_card_group hH).trans hHcard
  have htransMask := transitiveMask_of_reachesAllLeaves hH.symm htrans
  have hCover := order32_groups_covered m (fastMasks_transitive_covered m hm htransMask) hmaskCard
  rcases hCover with h | h | rfl | rfl | rfl
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact Or.inl ((Group.rank_congr e).le.trans (r.rank_le (generatorPairs_checked r hr) H hH hHcard))
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have htriples : r.1 ∈ generatorTriples.map GeneratorRow.mask := by
      have hc : ∀ q ∈ cycleWords, q.1 ∈ generatorTriples.map GeneratorRow.mask := by
        apply all_decide_sound
        decide +kernel
      exact hc r hr
    exact Or.inr (Or.inl ⟨(Group.rank_congr e).le.trans (triples_rank_le_three r.1 htriples hH hHcard),
      exists_transitive_cyclic_subgroup e he r (cycleWords_checked r hr) hH⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p,(map_eq_conj_of_transport e he).symm.trans
      (finBlock_of_exceptional_mask hH.symm)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p,H,(map_eq_conj_of_transport e he).symm,hH⟩))
  · exact Or.inr (Or.inr (Or.inr (transport_relabeled_row p (map_eq_conj_of_transport e he).symm hH)))

/-- info: 'Erdos1162.InnerOrderThirtyTwo.inner_order_thirty_two_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_order_thirty_two_dispatch

end Erdos1162.InnerOrderThirtyTwo
