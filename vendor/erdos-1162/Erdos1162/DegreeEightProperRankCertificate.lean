module

public import Erdos1162.SectionCoverageFast

/-!
# Rank-two certificates for proper degree-eight sections

For a normal subgroup `N` of a subgroup of the degree-eight binary-tree group,
`normalGen_le_of_defect_products` gives at most `b` normal generators if `k` valid defect words have
distinct products and `|N| ≤ 2^b k`. A checked `RankRow` specializes this bound to two generators.
For transitive ambient groups with nonexceptional masks, `proper_section_coverage` gives the same
bound for proper normal subgroups when both masks belong to the specified census and the checked
blocks cover the required large masks.
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

private theorem relIndex_le_of_defect_products {a k : ℕ} (D N : Subgroup Element) (hDN : D ≤ N)
    (words : Fin k → List Element) (hmem : ∀ i, ∀ g ∈ words i, g ∈ D)
    (hwords : Function.Injective (fun i => (words i).prod))
    (hsize : Nat.card N ≤ a*k) : D.relIndex N ≤ a := by
  have hc : k ≤ Nat.card D := by
    let f (i : Fin k) : D := ⟨(words i).prod,D.list_prod_mem (hmem i)⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f
      (fun _ _ eq => hwords (congrArg Subtype.val eq))
  have hi := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN] at hi
  have hb : D.relIndex N * Nat.card D ≤ a * Nat.card D := by
    rw [hi]
    exact hsize.trans (Nat.mul_le_mul_left _ hc)
  exact Nat.le_of_mul_le_mul_right hb Nat.card_pos

private theorem card_subgroup_members (H : Subgroup Element) :
    (IndexTwoCensus.members H).card = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
    (fun _ => IndexTwoCensus.mem_members)).symm

private theorem defect_mem_mapped_closure {G : Subgroup Element} (N : Subgroup G)
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (d : Defect) (hd : d.valid gm nm) :
    d.eval ∈ (Subgroup.normalClosure (relativeBurnsideDefects N)).map G.subtype := by
  have hg (x : Element) (hx : maskHas gm x) : x ∈ G :=
    IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr hx)
  have hn (x : Element) (hx : maskHas nm x) : x ∈ N.map G.subtype :=
    IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr hx)
  cases d with
  | square x =>
    obtain ⟨y,hy,rfl⟩ := hn x hd
    refine ⟨y ^ 2,Subgroup.subset_normalClosure (Or.inr ⟨⟨y,hy⟩,rfl⟩),?_⟩
    simp [Defect.eval,pow_two]
  | comm g n =>
    obtain ⟨y,hy,rfl⟩ := hn n hd.2
    let x : G := ⟨g,hg g hd.1⟩
    refine ⟨⁅x,y⁆,Subgroup.subset_normalClosure (Or.inl ⟨⟨x,⟨y,hy⟩⟩,rfl⟩),?_⟩
    simp [Defect.eval,commutatorElement_def,x]

/-- A certificate with enough distinct defect products bounds the relative
normal-generator number by the given threshold. -/
theorem normalGen_le_of_defect_products {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype)) {b k : ℕ}
    (words : Fin k → List Defect) (hvalid : ∀ i, ∀ d ∈ words i, d.valid gm nm)
    (hdistinct : Function.Injective (fun i => ((words i).map Defect.eval).prod))
    (hsize : (maskRow nm).card ≤ 2^b*k) : normalGenerationNumber N ≤ b := by
  apply normalGen_le_of_relativeBurnside_relIndex (element_isPGroup.to_subgroup G)
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  change D.relIndex N ≤ 2^b
  rw [← Subgroup.relIndex_map_map_of_injective D N G.subtype_injective]
  have hcard : Nat.card (N.map G.subtype) ≤ 2^b*k := by
    simpa only [hnm,card_subgroup_members] using hsize
  refine relIndex_le_of_defect_products _ _ (Subgroup.map_mono hDN)
    (fun i => (words i).map Defect.eval) ?_ hdistinct hcard
  intro i d hd
  obtain ⟨letter, hm, rfl⟩ := List.mem_map.mp hd
  exact defect_mem_mapped_closure N hgm hnm letter (hvalid i letter hm)

/-- A rank-two certificate supplies one distinct defect product per four elements. -/
def RankRow.checkedTwo (r : RankRow) : Prop :=
  (∀ i, ∀ d ∈ r.word i, d.valid r.ambient r.normal) ∧
  Function.Injective (fun i => ((r.word i).map Defect.eval).prod) ∧
  (maskRow r.normal).card ≤ 4*r.words.length

instance instDecidableRankRowCheckedTwo (r : RankRow) : Decidable r.checkedTwo := by
  unfold RankRow.checkedTwo Function.Injective
  infer_instance

theorem RankRow.normalGen_le_two (r : RankRow) (h : r.checkedTwo)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hgm : maskRow r.ambient = IndexTwoCensus.members G)
    (hnm : maskRow r.normal = IndexTwoCensus.members (N.map G.subtype)) : normalGenerationNumber N ≤ 2 :=
  normalGen_le_of_defect_products N hgm hnm r.word h.1 h.2.1 h.2.2

/-- A proper-section outcome certifies rank at most two or exhibits a failure of normality. -/
inductive ProperSectionOutcome where
  | rank (row : RankRow) (sound : row.checkedTwo)
  | nonnormal (ambientElement normalElement : Element)

def ProperSectionOutcome.checked (gm nm : Mask) : ProperSectionOutcome → Prop
  | .rank row _ => row.ambient = gm ∧ row.normal = nm
  | .nonnormal g n => (SectionOutcome.nonnormal g n).checked gm nm

instance instDecidableProperSectionOutcomeChecked (gm nm : Mask) (outcome : ProperSectionOutcome) :
    Decidable (outcome.checked gm nm) := by
  cases outcome <;> unfold ProperSectionOutcome.checked <;> infer_instance

theorem ProperSectionOutcome.sound {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (outcome : ProperSectionOutcome) (h : outcome.checked gm nm) : normalGenerationNumber N ≤ 2 := by
  cases outcome with
  | rank row hc =>
    exact row.normalGen_le_two hc N (h.1 ▸ hgm) (h.2 ▸ hnm)
  | nonnormal g n =>
    exfalso
    have hg : g ∈ G := IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr h.1)
    have hn := IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr h.2.1)
    obtain ⟨y,hy,rfl⟩ := hn
    let x : G := ⟨g,hg⟩
    have hc : g * y.val * g⁻¹ ∈ N.map G.subtype :=
      ⟨x*y*x⁻¹,Subgroup.Normal.conj_mem inferInstance y hy x,rfl⟩
    have hh := mem_maskRow.mp (hnm.symm ▸ IndexTwoCensus.mem_members.mpr hc)
    have hf : maskHas nm (g * y.val * g⁻¹) = false := h.2.2
    change maskHas nm (g * y.val * g⁻¹) = true at hh
    rw [hf] at hh
    contradiction

/-- The table for one nonexceptional ambient mask omits the whole ambient subgroup. -/
structure ProperSectionBlock where
  ambient : Mask
  outcomes : List (Mask × ProperSectionOutcome)

def ProperSectionBlock.checked (masks : List Mask) (block : ProperSectionBlock) : Prop :=
  (∀ c ∈ block.outcomes, c.2.checked block.ambient c.1) ∧
  ∀ nm ∈ masks, nm ≠ block.ambient → nm &&& block.ambient = nm →
    nm ∈ block.outcomes.map Prod.fst

def ProperSectionBlock.check (masks : List Mask) (block : ProperSectionBlock) : Bool :=
  block.outcomes.all (fun c => decide (c.2.checked block.ambient c.1)) &&
    masks.all (fun nm =>
      (nm == block.ambient) || (nm &&& block.ambient != nm) ||
      block.outcomes.any (fun c => c.1 == nm))

theorem ProperSectionBlock.check_sound (masks : List Mask) (block : ProperSectionBlock)
    (h : block.check masks = true) : block.checked masks := by
  simp only [ProperSectionBlock.check,Bool.and_eq_true] at h
  obtain ⟨hlocal,hcover⟩ := h
  refine ⟨all_decide_sound hlocal,?_⟩
  intro nm hn hproper hsub
  have hh := (List.all_eq_true.mp hcover) nm hn
  have he : block.outcomes.any (fun c => c.1 == nm) = true := by
    simpa [hproper,hsub] using hh
  obtain ⟨candidate,hc,heq⟩ := List.any_eq_true.mp he
  exact List.mem_map.mpr ⟨candidate,hc,beq_iff_eq.mp heq⟩

/-- Coverage reduces the rank-two bound for a proper nonexceptional section to
its checked orbit block, with groups of order at most four handled directly. -/
theorem proper_section_coverage {masks largeMasks : List Mask} {blocks : List ProperSectionBlock}
    (hlarge : ∀ nm ∈ masks, nm ∈ largeMasks ∨ (maskRow nm).card ≤ 4)
    (htrans : ∀ gm ∈ masks, TransitiveMask gm → gm ≠ exceptionalSectionMask →
      gm ∈ blocks.map ProperSectionBlock.ambient)
    (hblocks : ∀ block ∈ blocks, block.checked largeMasks)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hG : ReachesAllLeaves G) {gm nm : Mask}
    (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (hgm_mem : gm ∈ masks) (hnm_mem : nm ∈ masks) (hproper : nm ≠ gm)
    (hnonexceptional : gm ≠ exceptionalSectionMask) : normalGenerationNumber N ≤ 2 := by
  rcases hlarge nm hnm_mem with hnlarge | hnsmall
  · obtain ⟨block,hb,rfl⟩ := List.mem_map.mp
      (htrans gm hgm_mem (transitiveMask_of_reachesAllLeaves hgm hG) hnonexceptional)
    have hsub : maskRow nm ⊆ maskRow block.ambient := by
      intro x hx
      rw [hnm,IndexTwoCensus.mem_members] at hx
      rw [hgm,IndexTwoCensus.mem_members]
      obtain ⟨y,_,rfl⟩ := hx
      exact y.property
    have hm := (hblocks block hb).2 nm hnlarge hproper (and_eq_of_maskRow_subset hsub)
    obtain ⟨⟨m,outcome⟩,ho,rfl⟩ := List.mem_map.mp hm
    exact outcome.sound N hgm hnm ((hblocks block hb).1 (m,outcome) ho)
  · apply normalGen_le_of_defect_products (k := 1) N hgm hnm (fun _ => [])
    · simp
    · intro i j _
      exact Subsingleton.elim i j
    · simpa using hnsmall

/-- info: 'Erdos1162.TreeSylowEight.proper_section_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proper_section_coverage

end Erdos1162.TreeSylowEight
