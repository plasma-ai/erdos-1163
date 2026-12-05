module

public import Erdos1162.RankCertificate
import Mathlib.Data.Fin.VecNotation

/-!
# Coverage of normal sections in the binary-tree Sylow group

Defines the action of the encoded binary-tree Sylow group on its eight leaves and the checked
outcomes for a pair of subgroup masks: a rank row, a non-normality witness, or the exceptional pair
`exceptionalSectionMask`. Given a list of masks, each large or of size at most eight, and outcomes
covering every large mask below each leaf-transitive ambient mask in the list, `section_coverage`
gives `normalGenerationNumber N ≤ 3` for each normal subgroup `N` of a subgroup `G` reaching every
leaf, with the masks of `G` and `N` in the list, unless both are exceptional.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

/-- The masks of switch words taking leaf zero to each of the eight leaves. -/
def zeroFibers (point : Fin 8) : Mask :=
  ![88270393494406864711640624495919121,
    22597220734568157366179999870955294976,
    353081573977627458846562497983676484,
    90388882938272629464719999483821179904,
    176540786988813729423281248991838242,
    45194441469136314732359999741910589952,
    706163147955254917693124995967352968,
    180777765876545258929439998967642359808] point

set_option maxRecDepth 10000 in
theorem zeroFibers_exact : ∀ (x : Fin 8) (g : Element),
    maskHas (zeroFibers x) g ↔ bitAction g.val 0 = x := by
  decide +kernel

def ReachesAllLeaves (G : Subgroup Element) : Prop :=
  ∀ x : Fin 8, ∃ g ∈ G, bitAction g.val 0 = x

/-- The word action on eight leaves, as a homomorphism from the encoded group. -/
def elementPermutation : Element →* Equiv.Perm (Fin 8) :=
  action.comp elementEquiv.toMonoidHom

@[simp] theorem elementPermutation_apply (g : Element) (x : Fin 8) :
    elementPermutation g x = bitAction g.val x :=
  action_word_eq_bitAction g.val x

theorem reachesAllLeaves_iff_image (G : Subgroup Element) :
    ReachesAllLeaves G ↔
      ∀ x : Fin 8, ∃ g ∈ G.map elementPermutation, g 0 = x := by
  constructor
  · intro h x
    obtain ⟨g, hg, hx⟩ := h x
    exact ⟨elementPermutation g, ⟨g, hg, rfl⟩, (elementPermutation_apply g 0).trans hx⟩
  · intro h x
    obtain ⟨g, ⟨u, hu, rfl⟩, hx⟩ := h x
    exact ⟨u, hu, (elementPermutation_apply u 0).symm.trans hx⟩

def TransitiveMask (m : Mask) : Prop :=
  ∀ x : Fin 8, (m &&& zeroFibers x) ≠ 0

instance instDecidableTransitiveMask (m : Mask) : Decidable (TransitiveMask m) := by
  unfold TransitiveMask
  infer_instance

theorem transitiveMask_of_reachesAllLeaves {G : Subgroup Element}
    {gm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hG : ReachesAllLeaves G) : TransitiveMask gm := by
  intro x hx
  obtain ⟨g, hg, he⟩ := hG x
  have hg' : maskHas gm g :=
    mem_maskRow.mp (hgm ▸ IndexTwoCensus.mem_members.mpr hg)
  have hf := (zeroFibers_exact x g).mpr he
  have hh : maskHas (gm &&& zeroFibers x) g := by
    simp [maskHas, show gm.getLsbD g.val.val = true from hg',
      show (zeroFibers x).getLsbD g.val.val = true from hf]
  simp [hx, maskHas] at hh

theorem and_eq_of_maskRow_subset {gm nm : Mask}
    (hle : maskRow nm ⊆ maskRow gm) : nm &&& gm = nm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let g : Element := ⟨⟨i, hi⟩⟩
  change maskHas (nm &&& gm) g = maskHas nm g
  apply Bool.eq_iff_iff.mpr
  have hh : maskHas (nm &&& gm) g ↔ maskHas nm g ∧ maskHas gm g := by
    simp [maskHas, Bool.and_eq_true]
  rw [hh]
  exact ⟨And.left, fun h => ⟨h, mem_maskRow.mp (hle (mem_maskRow.mpr h))⟩⟩

/-- The mask on both sides of the exceptional branch. -/
def exceptionalSectionMask : Mask := 259199474627786946894132321794119434435

/-- An outcome supplies either a checked relative rank bound, a concrete failure of
normality, or the distinguished pair of exceptional masks. -/
inductive SectionOutcome where
  | rank (row : RankRow) (sound : row.checked)
  | nonnormal (ambientElement normalElement : Element)
  | exception

def SectionOutcome.checked (gm nm : Mask) : SectionOutcome → Prop
  | .rank row _ => row.ambient = gm ∧ row.normal = nm
  | .nonnormal g n =>
    maskHas gm g ∧ maskHas nm n ∧ maskHas nm (g * n * g⁻¹) = false
  | .exception => gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask

instance instDecidableSectionOutcomeChecked (gm nm : Mask) (outcome : SectionOutcome) : Decidable (outcome.checked gm nm) := by
  cases outcome <;> unfold SectionOutcome.checked <;> infer_instance

theorem SectionOutcome.sound {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (outcome : SectionOutcome) (h : outcome.checked gm nm) :
    normalGenerationNumber N ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask) := by
  cases outcome with
  | rank row hc =>
    exact Or.inl (row.normalGen_le hc N (h.1 ▸ hgm) (h.2 ▸ hnm))
  | nonnormal g n =>
    exfalso
    have hg : g ∈ G := IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr h.1)
    have hn := IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr h.2.1)
    obtain ⟨y, hy, rfl⟩ := hn
    let x : G := ⟨g, hg⟩
    have hc : g * y.val * g⁻¹ ∈ N.map G.subtype :=
      ⟨x*y*x⁻¹, Subgroup.Normal.conj_mem inferInstance y hy x, rfl⟩
    have hh := mem_maskRow.mp (hnm.symm ▸ IndexTwoCensus.mem_members.mpr hc)
    have hf : maskHas nm (g * y.val * g⁻¹) = false := h.2.2
    change maskHas nm (g * y.val * g⁻¹) = true at hh
    rw [hf] at hh
    contradiction
  | exception =>
    exact Or.inr h

/-- A fixed ambient mask has a short list of outcomes for large contained sections. -/
structure SectionBlock where
  ambient : Mask
  outcomes : List (Mask × SectionOutcome)

def SectionBlock.checked (largeMasks : List Mask) (block : SectionBlock) : Prop :=
  (∀ c ∈ block.outcomes, c.2.checked block.ambient c.1) ∧
  ∀ nm ∈ largeMasks, nm &&& block.ambient = nm → nm ∈ block.outcomes.map Prod.fst

instance instDecidableSectionBlockChecked (largeMasks : List Mask) (block : SectionBlock) :
    Decidable (block.checked largeMasks) := by
  unfold SectionBlock.checked
  infer_instance

/-- A table covers every normal section of a transitive ambient subgroup if it
covers all large normal masks and all masks whose actions reach every leaf. -/
theorem section_coverage {masks largeMasks : List Mask} {blocks : List SectionBlock}
    (hlarge : ∀ nm ∈ masks, nm ∈ largeMasks ∨ (maskRow nm).card ≤ 8)
    (htrans : ∀ gm ∈ masks, TransitiveMask gm → gm ∈ blocks.map SectionBlock.ambient)
    (hblocks : ∀ block ∈ blocks, block.checked largeMasks)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hG : ReachesAllLeaves G) {gm nm : Mask}
    (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (hgm_mem : gm ∈ masks) (hnm_mem : nm ∈ masks) :
    normalGenerationNumber N ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask) := by
  rcases hlarge nm hnm_mem with hnlarge | hnsmall
  · obtain ⟨block, hb, rfl⟩ :=
      List.mem_map.mp (htrans gm hgm_mem (transitiveMask_of_reachesAllLeaves hgm hG))
    have hsub : maskRow nm ⊆ maskRow block.ambient := by
      intro x hx
      rw [hnm, IndexTwoCensus.mem_members] at hx
      rw [hgm, IndexTwoCensus.mem_members]
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    have hbm := (hblocks block hb).2 nm hnlarge (and_eq_of_maskRow_subset hsub)
    obtain ⟨⟨m, outcome⟩, ho, rfl⟩ := List.mem_map.mp hbm
    exact outcome.sound N hgm hnm ((hblocks block hb).1 (m, outcome) ho)
  · left
    apply normalGen_le_of_relativeBurnside_relIndex (element_isPGroup.to_subgroup G)
    apply rank_certificate (k := 1) N hgm hnm (fun _ => [])
    · simp
    · intro i j _
      exact Subsingleton.elim i j
    · simpa using hnsmall

/-- info: 'Erdos1162.TreeSylowEight.section_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms section_coverage

end Erdos1162.TreeSylowEight
