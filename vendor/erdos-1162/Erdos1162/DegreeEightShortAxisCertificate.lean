module

public import Erdos1162.DegreeEightFullShortCosetRows
import all Erdos1162.DegreeEightCosetMaskCount

/-!
# Short-axis certificates for degree-eight ambient masks

For a matching ambient group, a `ShortAxisWitness` that passes its check certifies the joint normal
core bound for its two coset stabilizers (`ShortAxisWitness.pairCheck`). If `G` matches a checked
`ShortAxisBlock` and a normal subgroup `N` matches a census mask below its ambient mask, then some
homomorphism `G → S₇` has kernel contained in `N`, or the mask of `N` occurs in the block’s
remaining list (`ShortAxisBlock.sound`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv

namespace Erdos1162.TreeSylowEight

/-- The two stabilizers and the conjugators that witness the joint kernel
bound for an original local axis. -/
structure ShortAxisWitness where
  axis : Mask
  first : Mask
  second : Mask
  tests : List Element

/-- Verify the short comparison using only the listed conjugators. -/
def ShortAxisWitness.check (gm : Mask) (r : ShortAxisWitness) : Bool :=
  (r.first == gm || maskSubgroupCheck r.first) &&
    (r.second == gm || maskSubgroupCheck r.second) &&
    maskLe r.first gm && maskLe r.second gm && r.tests.all (maskHas gm) &&
    (packetElements gm).all (fun x =>
      maskHas r.axis x || r.tests.any fun y =>
        !(maskHas r.first (y*x*y⁻¹)) || !(maskHas r.second (y*x*y⁻¹))) &&
    decide ((maskRow gm).card / (maskRow r.first).card +
      (maskRow gm).card / (maskRow r.second).card ≤ 7)

private theorem maskSubgroupCheck_of_matches {G : Subgroup Element} {gm : Mask}
    (hg : Matches gm G) : maskSubgroupCheck gm = true := by
  simp only [maskSubgroupCheck,Bool.and_eq_true]
  refine ⟨(hg _).mpr G.one_mem,?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  exact (hg _).mpr (G.mul_mem ((hg _).mp ((mem_packetElements _ _).mp hx))
    (G.inv_mem ((hg _).mp ((mem_packetElements _ _).mp hy))))

theorem ShortAxisWitness.pairCheck {G : Subgroup Element} {gm : Mask} {r : ShortAxisWitness}
    (hg : Matches gm G) (hr : r.check gm = true) :
    shortCosetPairCheck gm r.axis r.first r.second = true := by
  simp only [ShortAxisWitness.check,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨hS,hT⟩,hSG⟩,hTG⟩,hTest⟩,hShort⟩,hSize⟩ := hr
  have hSub (m : Mask) (h : (m == gm || maskSubgroupCheck m) = true) :
      maskSubgroupCheck m = true := by
    rcases Bool.or_eq_true_iff.mp h with he | he
    · rw [beq_iff_eq.mp he]
      exact maskSubgroupCheck_of_matches hg
    · exact he
  simp only [shortCosetPairCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hSub _ hS,hSub _ hT⟩,hSG⟩,hTG⟩,?_⟩,hSize⟩
  apply List.all_eq_true.mpr
  intro x hx
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hShort x hx) with hN | hCore
  · exact Bool.or_eq_true_iff.mpr (Or.inl hN)
  · apply Bool.or_eq_true_iff.mpr
    right
    obtain ⟨y,hy,hbad⟩ := List.any_eq_true.mp hCore
    exact List.any_eq_true.mpr ⟨y,(mem_packetElements gm y).mpr
      (List.all_eq_true.mp hTest y hy),hbad⟩

/-- Each block here is one ambient mask from the transitive census. -/
structure ShortAxisBlock where
  ambient : Mask
  tests : List Element
  short : List ShortAxisWitness
  remaining : List Mask

/-- A listed ambient element takes a member of the putative axis outside
that axis. -/
def shortAxisFailsNormal (tests : List Element) (nm : Mask) : Bool :=
  tests.any fun x => (packetElements nm).any fun y => !(maskHas nm (x*y*x⁻¹))

private theorem shortAxisFailsNormal_eq_false {G : Subgroup Element} {gm nm : Mask}
    (N : Subgroup G) [N.Normal] (hg : Matches gm G) (hn : Matches nm (N.map G.subtype))
    {tests : List Element} (ht : tests.all (maskHas gm) = true) :
    shortAxisFailsNormal tests nm = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp he
  obtain ⟨y,hy,he⟩ := List.any_eq_true.mp he
  let a : G := ⟨x,(hg _).mp (List.all_eq_true.mp ht x hx)⟩
  obtain ⟨b,hb,rfl⟩ := (hn y).mp ((mem_packetElements nm y).mp hy)
  have hc : x*b.val*x⁻¹ ∈ N.map G.subtype :=
    ⟨a*b*a⁻¹,Subgroup.Normal.conj_mem inferInstance b hb a,rfl⟩
  have hmem := (hn _).mpr hc
  simp [hmem] at he

/-- The ambient block is checked against every possible axis from the
existing subgroup census. Normality failures only use listed conjugators. -/
def ShortAxisBlock.check (b : ShortAxisBlock) : Bool :=
  b.tests.all (maskHas b.ambient) &&
    b.short.all (fun r => r.check b.ambient) &&
    fastMasks.all (fun nm =>
      !maskLe nm b.ambient || decide ((maskRow b.ambient).card / (maskRow nm).card ≤ 7) ||
      b.short.any (fun r => maskLe r.axis nm) || b.remaining.contains nm ||
      shortAxisFailsNormal b.tests nm)

theorem ShortAxisBlock.sound (b : ShortAxisBlock) (hb : b.check = true)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal] {nm : Mask}
    (hg : Matches b.ambient G) (hn : Matches nm (N.map G.subtype))
    (hnm : nm ∈ fastMasks) (hsub : maskLe nm b.ambient = true) :
    (∃ p : G →* Perm (Fin 7), p.ker ≤ N) ∨ nm ∈ b.remaining := by
  simp only [ShortAxisBlock.check,Bool.and_eq_true] at hb
  obtain ⟨⟨hTests,hRows⟩,hCover⟩ := hb
  have hCov := List.all_eq_true.mp hCover nm hnm
  rw [hsub,shortAxisFailsNormal_eq_false N hg hn hTests] at hCov
  simp only [Bool.not_true,Bool.false_or,Bool.or_false,Bool.or_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at hCov
  rcases hCov with (hSmall | hRow) | hRest
  · left
    have hCard : Nat.card (G ⧸ N) ≤ 7 := by
      rw [← Subgroup.index_eq_card,Subgroup.index_eq_card_div,← matches_card hg,
        ← N.card_map_of_injective G.subtype_injective,← matches_card hn]
      exact hSmall
    let Q := G ⧸ N
    let e := Finite.equivFin Q
    let j : Fin (Nat.card Q) ↪ Fin 7 := Fin.castLEEmb hCard
    let f := (Perm.viaEmbeddingHom j).comp (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q Q))
    have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective j).comp
      (e.permCongrHom.injective.comp MulAction.toPerm_injective)
    refine ⟨f.comp (QuotientGroup.mk' N),?_⟩
    rw [MonoidHom.ker_comp_of_injective _ _ hf,QuotientGroup.ker_mk']
  · left
    obtain ⟨r,hr,hrle⟩ := List.any_eq_true.mp hRow
    have hrCheck := ShortAxisWitness.pairCheck hg (List.all_eq_true.mp hRows r hr)
    have hc : shortCosetPairCheck b.ambient nm r.first r.second = true := by
      simp only [shortCosetPairCheck,Bool.and_eq_true,decide_eq_true_eq] at hrCheck ⊢
      obtain ⟨⟨⟨⟨⟨hS,hT⟩,hSG⟩,hTG⟩,hShort⟩,hSize⟩ := hrCheck
      refine ⟨⟨⟨⟨⟨hS,hT⟩,hSG⟩,hTG⟩,?_⟩,hSize⟩
      apply List.all_eq_true.mpr
      intro x hx
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp
        (List.all_eq_true.mp hShort x hx)).imp (maskLe_sound hrle) id)
    exact shortCosetPairCheck_sound N hg hn hc
  · exact Or.inr hRest

end Erdos1162.TreeSylowEight

/-- info: 'Erdos1162.TreeSylowEight.ShortAxisBlock.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TreeSylowEight.ShortAxisBlock.sound
