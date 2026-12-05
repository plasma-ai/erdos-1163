module

public import Erdos1162.MaskCensus
public import Erdos1162.RelativeBurnsideIndex
import Mathlib.Data.Fintype.Card

/-!
# Rank certificates in the binary-tree group of degree eight

A `Defect` encodes a square or commutator in the eight-leaf binary-tree group. For `N ⊴ G`
represented by the certificate masks, `rank_certificate` assumes `k` words of valid defects with
pairwise distinct products and `|N| ≤ 8k`, and bounds the index in `N` of the normal closure of its
relative Burnside defects by eight. Given a checked row whose masks match `G` and `N`,
`RankRow.normalGen_le` yields `normalGenerationNumber N ≤ 3`.
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

inductive Defect where
  | square (n : Element)
  | comm (g n : Element)

def Defect.eval : Defect → Element
  | .square n => n*n
  | .comm g n => ⁅g,n⁆

def Defect.valid (gm nm : Mask) : Defect → Prop
  | .square n => maskHas nm n
  | .comm g n => maskHas gm g ∧ maskHas nm n

instance (gm nm : Mask) (d : Defect) : Decidable (d.valid gm nm) := by
  cases d <;> unfold Defect.valid <;> infer_instance

private theorem card_members {G : Type*} [Group G] [DecidableEq G] [Fintype G] (H : Subgroup G) :
    (IndexTwoCensus.members H).card = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
    (fun _ => IndexTwoCensus.mem_members)).symm

/-- Check raw square and commutator words in the compressed group, then transport
the resulting relative index bound to the genuine normal section. -/
theorem rank_certificate {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    {k : ℕ} (words : Fin k → List Defect)
    (hvalid : ∀ i, ∀ d ∈ words i, d.valid gm nm)
    (hdistinct : Function.Injective (fun i => ((words i).map Defect.eval).prod))
    (hsize : (maskRow nm).card ≤ 8*k) :
    (Subgroup.normalClosure (relativeBurnsideDefects N)).relIndex N ≤ 8 := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  rw [← Subgroup.relIndex_map_map_of_injective D N G.subtype_injective]
  have hcard : Nat.card (N.map G.subtype) ≤ 8*k := by
    simpa only [hnm,card_members] using hsize
  refine IndexTwoCensus.relIndex_le_of_distinct_words _ _ (Subgroup.map_mono hDN)
    (fun i => (words i).map Defect.eval) ?_ hdistinct hcard
  · intro i d hd
    obtain ⟨letter,hm,rfl⟩ := List.mem_map.mp hd
    have hw := hvalid i letter hm
    have hg (x : Element) (hx : maskHas gm x) : x ∈ G :=
      IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr hx)
    have hn (x : Element) (hx : maskHas nm x) : x ∈ N.map G.subtype :=
      IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr hx)
    cases letter with
    | square x =>
      obtain ⟨y,hy,rfl⟩ := hn x hw
      refine ⟨y ^ 2,Subgroup.subset_normalClosure (Or.inr ⟨⟨y,hy⟩,rfl⟩),?_⟩
      simp [Defect.eval,pow_two]
    | comm g n =>
      obtain ⟨y,hy,rfl⟩ := hn n hw.2
      let x : G := ⟨g,hg g hw.1⟩
      refine ⟨⁅x,y⁆,Subgroup.subset_normalClosure (Or.inl ⟨⟨x,⟨y,hy⟩⟩,rfl⟩),?_⟩
      simp [Defect.eval,commutatorElement_def,x]

/-- A witness row stores only enough distinct defect products to prove index at most eight. -/
structure RankRow where
  ambient : Mask
  normal : Mask
  words : List (List Defect)

def RankRow.word (r : RankRow) (i : Fin r.words.length) : List Defect := r.words[i]

def RankRow.checked (r : RankRow) : Prop :=
  (∀ i, ∀ d ∈ r.word i, d.valid r.ambient r.normal) ∧
  Function.Injective (fun i => ((r.word i).map Defect.eval).prod) ∧
  (maskRow r.normal).card ≤ 8*r.words.length

instance instDecidableRankRowChecked (r : RankRow) : Decidable r.checked := by
  unfold RankRow.checked Function.Injective
  infer_instance

/-- The checked finite witness gives three relative normal generators. -/
theorem RankRow.normalGen_le (r : RankRow) (h : r.checked)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hgm : maskRow r.ambient = IndexTwoCensus.members G)
    (hnm : maskRow r.normal = IndexTwoCensus.members (N.map G.subtype)) : normalGenerationNumber N ≤ 3 := by
  apply normalGen_le_of_relativeBurnside_relIndex (element_isPGroup.to_subgroup G)
  exact rank_certificate N hgm hnm r.word h.1 h.2.1 h.2.2

/-- info: 'Erdos1162.TreeSylowEight.rank_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_certificate

end Erdos1162.TreeSylowEight
