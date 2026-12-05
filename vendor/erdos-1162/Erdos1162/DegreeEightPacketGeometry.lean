module

public import Erdos1162.ClassificationTransport
public import Erdos1162.SectionCoverageFast
public import Erdos1162.FastMaskComplete
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Mask geometry for the binary-tree group of degree eight

Tools for 128-bit masks over the binary-tree Sylow `2`-subgroup of `S₈`: `Matches m H` says that the
mask `m` lists exactly the elements of `H`, with `matches_card` and the subgroup builder
`maskSubgroup`. Finite checks certify normality (`packetNormalCheck_sound`), generation by ordered
subproducts of listed generators (`packetGenerationCheck_sound`), and a bound of the mixed
commutator `[F, G]` by a defect subgroup from commutators of generators (`packet_mixed_le`).
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

def packetElements (m : Mask) : List Element :=
  ((List.finRange 128).map Element.mk).filter (maskHas m)

@[simp] theorem mem_packetElements (m : Mask) (x : Element) : x ∈ packetElements m ↔ maskHas m x := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨?_,h⟩
    exact List.mem_map.mpr ⟨x.val,List.mem_finRange _,rfl⟩

abbrev Matches (m : Mask) (H : Subgroup Element) := ∀ x, maskHas m x ↔ x ∈ H

theorem matches_members {m : Mask} {G : Subgroup Element} (h : IndexTwoCensus.members G = maskRow m) :
    Matches m G := by
  intro x
  rw [← mem_maskRow,← h,IndexTwoCensus.mem_members]

theorem matches_card {m : Mask} {G : Subgroup Element} (h : Matches m G) :
    (maskRow m).card = Nat.card G := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (maskRow m) (fun x => mem_maskRow.trans (h x))).symm

def maskSubgroupCheck (m : Mask) : Bool :=
  maskHas m 1 && (packetElements m).all fun a =>
    (packetElements m).all fun b => maskHas m (a*b⁻¹)

def maskSubgroup (m : Mask) (h : maskSubgroupCheck m = true) : Subgroup Element := by
  simp only [maskSubgroupCheck,Bool.and_eq_true] at h
  exact Subgroup.ofDiv {x | maskHas m x} ⟨1,h.1⟩ (by
    intro a ha b hb
    exact List.all_eq_true.mp (List.all_eq_true.mp h.2 a
      ((mem_packetElements m a).mpr ha)) b ((mem_packetElements m b).mpr hb))

theorem maskSubgroup_matches (m : Mask) (h : maskSubgroupCheck m = true) :
    Matches m (maskSubgroup m h) := fun _ => Iff.rfl

def packetNormalCheck (g h : Mask) : Bool :=
  (packetElements g).all fun x => (packetElements h).all fun y => maskHas h (x*y*x⁻¹)

theorem packetNormalCheck_sound {g h : Mask} {G H : Subgroup Element}
    (hg : Matches g G) (hh : Matches h H) (hc : packetNormalCheck g h = true) :
    (H.comap G.subtype).Normal := by
  constructor
  intro a ha b
  exact (hh _).mp (List.all_eq_true.mp (List.all_eq_true.mp hc (b : Element)
    ((mem_packetElements _ _).mpr ((hg _).mpr b.property))) (a : Element)
    ((mem_packetElements _ _).mpr ((hh _).mpr ha)))

/-- Enumerate ordered subproducts of the supplied generators. -/
def packetSubproducts : List Element → List Element
  | [] => [1]
  | g :: gs => packetSubproducts gs ++ (packetSubproducts gs).map (g * ·)

private theorem subproducts_mem {H : Subgroup Element} {gs : List Element}
    (h : ∀ g ∈ gs, g ∈ H) : ∀ x ∈ packetSubproducts gs, x ∈ H := by
  induction gs with
  | nil => simp [packetSubproducts]
  | cons g gs ih =>
    have hs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    intro x hx
    simp only [packetSubproducts,List.mem_append,List.mem_map] at hx
    rcases hx with hx | ⟨y,hy,rfl⟩
    · exact hs x hx
    · exact H.mul_mem (h g (by simp)) (hs y hy)

def packetGenerationCheck (m : Mask) (gs : List Element) : Bool :=
  gs.all (maskHas m) && (packetElements m).all fun a => (packetSubproducts gs).contains a

theorem packetGenerator_mem {m : Mask} {gs : List Element}
    (h : packetGenerationCheck m gs = true) {g : Element} (hg : g ∈ gs) : maskHas m g := by
  simp only [packetGenerationCheck,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 g hg

theorem packetGenerationCheck_sound {m : Mask} {gs : List Element} {G H : Subgroup Element}
    (hm : Matches m H) (hHG : H ≤ G) (hcheck : packetGenerationCheck m gs = true) (K : Subgroup G)
    (hgen : ∀ x : G, (x : Element) ∈ gs → x ∈ K) : H.comap G.subtype ≤ K := by
  intro x hx
  have hm' := (hm _).mpr hx
  have hxword : (x : Element) ∈ packetSubproducts gs := by
    have hc := hcheck
    simp only [packetGenerationCheck,Bool.and_eq_true] at hc
    have h := List.all_eq_true.mp hc.2 (x : Element)
      ((mem_packetElements m (x : Element)).mpr hm')
    simpa using h
  have hK : (x : Element) ∈ K.map G.subtype := subproducts_mem (fun y hy => by
    have hyH := (hm y).mp (packetGenerator_mem hcheck hy)
    exact ⟨⟨y,hHG hyH⟩,hgen _ hy,rfl⟩) _ hxword
  exact (Subgroup.mem_map_iff_mem G.subtype_injective).mp hK

def packetGenComms (fs gs : List Element) (d : Mask) : Bool :=
  fs.all fun f => gs.all fun g => maskHas d ⁅f,g⁆

/-- Generator checks bound the entire mixed commutator in an actual ambient group. -/
theorem packet_mixed_le {gm fm dm : Mask} {gs fs : List Element} {G F D : Subgroup Element}
    (hg : Matches gm G) (hf : Matches fm F) (hd : Matches dm D) (hFG : F ≤ G)
    (hggen : packetGenerationCheck gm gs = true) (hfgen : packetGenerationCheck fm fs = true)
    (hn : packetNormalCheck gm dm = true) (hcheck : packetGenComms fs gs dm = true) :
    ⁅F.comap G.subtype, (⊤ : Subgroup G)⁆ ≤ D.comap G.subtype := by
  let B := D.comap G.subtype
  let : B.Normal := packetNormalCheck_sound hg hd hn
  let q := QuotientGroup.mk' B
  have onGenerators (a b : G) (ha : (a : Element) ∈ fs) (hb : (b : Element) ∈ gs) :
      Commute (q a) (q b) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    change ((⁅a,b⁆ : G) : G ⧸ B) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact (hd _).mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck _ ha) _ hb)
  have generatedTop (a : G) (ha : (a : Element) ∈ fs) (b : G) : Commute (q b) (q a) := by
    let K := (Subgroup.centralizer ({q a} : Set (G ⧸ B))).comap q
    have htop := packetGenerationCheck_sound hg (le_refl G) hggen K (fun x hx =>
      Subgroup.mem_centralizer_singleton_iff.mpr (onGenerators a x ha hx).symm.eq)
    exact Subgroup.mem_centralizer_singleton_iff.mp
      (htop (show b ∈ G.comap G.subtype from b.property))
  apply Subgroup.commutator_le.mpr
  intro a ha b _
  let K := (Subgroup.centralizer ({q b} : Set (G ⧸ B))).comap q
  have hall := packetGenerationCheck_sound hf hFG hfgen K (fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.mpr (generatedTop x hx b).symm.eq)
  change ⁅a,b⁆ ∈ B
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅a,b⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp (hall ha))

/-- info: 'Erdos1162.TreeSylowEight.packet_mixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packet_mixed_le

end Erdos1162.TreeSylowEight
