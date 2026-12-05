module

public import Erdos1162.DegreeEightPacketBounds
public import Erdos1162.SectionCoverageBooleanData

/-!
# Packet certificates for degree-eight quotients

For matching subgroups `F ≤ G`, a checked `PacketBlueprint` bounds `[F,G]` by its defect subgroup
(`PacketBlueprint.mixed_bound`). Given a checked `ProperPacket` and a quotient block checked against
it, `DegreeEightQuotientBlock.sound` treats normal subgroups `N` whose census masks lie below the
matching ambient mask. If `G ⧸ N` is nonabelian, it contains a normal subgroup `P` with
`commutatorLog P + centralizerLog P ≤ 4` and `centralizerLog P ≤ 2`.
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

structure PacketBlueprint where
  ambient : Mask
  focus : Mask
  defect : Mask
  ambientGenerators : List Element
  focusGenerators : List Element

def PacketBlueprint.check (b : PacketBlueprint) : Bool :=
  maskSubgroupCheck b.defect && maskLe b.defect b.ambient &&
  packetGenerationCheck b.ambient b.ambientGenerators &&
  packetGenerationCheck b.focus b.focusGenerators && packetNormalCheck b.ambient b.defect &&
  packetGenComms b.focusGenerators b.ambientGenerators b.defect

theorem PacketBlueprint.mixed_bound (b : PacketBlueprint) (hb : b.check = true)
    {G F : Subgroup Element} (hg : Matches b.ambient G) (hf : Matches b.focus F) (hFG : F ≤ G) :
    ∃ D : Subgroup Element, Matches b.defect D ∧ D ≤ G ∧
      ⁅F.comap G.subtype,(⊤ : Subgroup G)⁆ ≤ D.comap G.subtype := by
  simp only [PacketBlueprint.check,Bool.and_eq_true,and_assoc] at hb
  obtain ⟨hd,hDG,hggen,hfgen,hn,hcheck⟩ := hb
  let D := maskSubgroup b.defect hd
  have hm : Matches b.defect D := maskSubgroup_matches _ _
  exact ⟨D,hm,maskLe_matches hm hg hDG,packet_mixed_le hg hf hm hFG hggen hfgen hn hcheck⟩

theorem PacketBlueprint.focus_checked (b : PacketBlueprint) (hb : b.check = true) :
    packetGenerationCheck b.focus b.focusGenerators = true := by
  simp only [PacketBlueprint.check,Bool.and_eq_true,and_assoc] at hb
  exact hb.2.2.2.1

/-- The single proper packet supplies the subgroup for the full Sylow group with trivial denominator. -/
structure ProperPacket where
  blueprint : PacketBlueprint
  denominator : Mask
  center : Mask

def ProperPacket.check (p : ProperPacket) : Bool :=
  p.blueprint.check && maskSubgroupCheck p.blueprint.focus &&
    maskLe p.blueprint.focus p.blueprint.ambient &&
    packetNormalCheck p.blueprint.ambient p.blueprint.focus &&
    centralUpperCheck p.blueprint.ambient p.denominator p.center p.blueprint.focusGenerators &&
    quotientBoundsCheck p.blueprint.defect p.denominator p.center

theorem ProperPacket.sound (p : ProperPacket) (hp : p.check = true)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hg : Matches p.blueprint.ambient G) (hn : Matches p.denominator (N.map G.subtype)) :
    ∃ F : Subgroup (G ⧸ N), F.Normal ∧ commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2 := by
  simp only [ProperPacket.check,Bool.and_eq_true,and_assoc] at hp
  obtain ⟨hblue,hF,hFG,hFn,hC,hnum⟩ := hp
  let F := maskSubgroup p.blueprint.focus hF
  have hf : Matches p.blueprint.focus F := maskSubgroup_matches _ _
  have hFG' : F ≤ G := maskLe_matches hf hg hFG
  obtain ⟨D,hd,hDG,hcomm⟩ := p.blueprint.mixed_bound hblue hg hf hFG'
  exact quotient_packet_of_masks N hg hf hd hn hFG' hDG (packetNormalCheck_sound hg hf hFn)
    hcomm (p.blueprint.focus_checked hblue) hC hnum

inductive DegreeEightQuotientOutcome where
  | nonnormal (g n : Element)
  | top (center : Mask)
  | proper

def DegreeEightQuotientOutcome.check (b : PacketBlueprint) (p : ProperPacket) (nm : Mask) :
    DegreeEightQuotientOutcome → Bool
  | .nonnormal g n => maskHas b.ambient g && maskHas nm n && !(maskHas nm (g*n*g⁻¹))
  | .top c => centralUpperCheck b.ambient nm c b.focusGenerators && quotientBoundsCheck b.defect nm c
  | .proper => (b.ambient == p.blueprint.ambient) && (nm == p.denominator)

structure DegreeEightQuotientBlock where
  blueprint : PacketBlueprint
  outcomes : List (Mask × DegreeEightQuotientOutcome)

def DegreeEightQuotientBlock.check (p : ProperPacket) (b : DegreeEightQuotientBlock) : Bool :=
  (b.blueprint.focus == b.blueprint.ambient) && b.blueprint.check &&
    b.outcomes.all (fun c => c.2.check b.blueprint p c.1) &&
    fastMasks.all (fun nm => !maskLe nm b.blueprint.ambient || maskLe b.blueprint.defect nm ||
      b.outcomes.any fun c => c.1 == nm)

theorem DegreeEightQuotientBlock.sound (p : ProperPacket) (hp : p.check = true)
    (b : DegreeEightQuotientBlock) (hb : b.check p = true)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hg : Matches b.blueprint.ambient G) {nm : Mask} (hn : Matches nm (N.map G.subtype))
    (hnm : nm ∈ fastMasks) (hsub : maskLe nm b.blueprint.ambient = true)
    (hnonab : ¬ IsMulCommutative (G ⧸ N)) :
    ∃ F : Subgroup (G ⧸ N), F.Normal ∧ commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2 := by
  simp only [DegreeEightQuotientBlock.check,Bool.and_eq_true,beq_iff_eq,and_assoc] at hb
  obtain ⟨hf,hblue,hloc,hcov⟩ := hb
  have hfocus : Matches b.blueprint.focus G := hf.symm ▸ hg
  obtain ⟨D,hd,hDG,hcomm⟩ := b.blueprint.mixed_bound hblue hg hfocus le_rfl
  have hGtop : G.comap G.subtype = ⊤ := G.subgroupOf_self
  have hC := List.all_eq_true.mp hcov nm hnm
  simp only [hsub,Bool.not_true,Bool.false_or,Bool.or_eq_true] at hC
  rcases hC with hab | hC
  · have hDN := maskLe_matches hd hn hab
    have h' : D.comap G.subtype ≤ N := by
      intro x hx
      exact (Subgroup.mem_map_iff_mem G.subtype_injective).mp (hDN hx)
    rw [hGtop,← commutator_def] at hcomm
    exact (hnonab (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (hcomm.trans h'))).elim
  · obtain ⟨⟨m,o⟩,ho,he⟩ := List.any_eq_true.mp hC
    have he' : m = nm := beq_iff_eq.mp he
    subst m
    have hc := List.all_eq_true.mp hloc _ ho
    cases o with
    | nonnormal g y =>
      simp only [DegreeEightQuotientOutcome.check,Bool.and_eq_true,and_assoc] at hc
      obtain ⟨hg',hy,hr⟩ := hc
      obtain ⟨z,hz,he⟩ := (hn y).mp hy
      subst y
      let g' : G := ⟨g,(hg _).mp hg'⟩
      have hmem : g*z.val*g⁻¹ ∈ N.map G.subtype :=
        ⟨g'*z*g'⁻¹,Subgroup.Normal.conj_mem inferInstance z hz g',rfl⟩
      have h := (hn _).mpr hmem
      simp [h] at hr
    | top cm =>
      simp only [DegreeEightQuotientOutcome.check,Bool.and_eq_true] at hc
      exact quotient_packet_of_masks N hg hfocus hd hn le_rfl hDG
        (hGtop.symm ▸ inferInstanceAs (⊤ : Subgroup G).Normal) hcomm
        (b.blueprint.focus_checked hblue) hc.1 hc.2
    | proper =>
      simp only [DegreeEightQuotientOutcome.check,Bool.and_eq_true,beq_iff_eq] at hc
      exact p.sound hp N (hc.1 ▸ hg) (hc.2 ▸ hn)

/-- info: 'Erdos1162.TreeSylowEight.DegreeEightQuotientBlock.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DegreeEightQuotientBlock.sound

end Erdos1162.TreeSylowEight
