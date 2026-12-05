module

public import Erdos1162.DegreeEightPacketGeometry
public import Erdos1162.QuotientLogarithms

/-!
# Mask bounds for degree-eight quotient packets

For a subgroup `F` of a finite group `Q`, the bounds `|C_Q(F)| ≤ 4` and `|[F,Q]| |C_Q(F)| ≤ 16`
imply `centralizerLog F ≤ 2` and `commutatorLog F + centralizerLog F ≤ 4`
(`packet_logs_of_card_bounds`). For a normal subgroup `N` of a matching ambient group `G`,
`quotient_packet_of_masks` uses mask inclusion, intersection, generator and centralizer checks
together with a mixed commutator bound to produce a normal subgroup of `G ⧸ N` satisfying both
logarithmic bounds.
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

def maskLe (m n : Mask) : Bool := (m &&& n) == m

theorem maskLe_sound {m n : Mask} (h : maskLe m n = true) {x : Element}
    (hm : maskHas m x) : maskHas n x := by
  have he : m &&& n = m := beq_iff_eq.mp h
  have hx := congrArg (fun t => maskHas t x) he
  change (m &&& n).getLsbD x.val.val = m.getLsbD x.val.val at hx
  have hm' : m.getLsbD x.val.val = true := hm
  change n.getLsbD x.val.val = true
  simpa [hm',BitVec.getLsbD_and] using hx

theorem maskLe_matches {m n : Mask} {M N : Subgroup Element}
    (hm : Matches m M) (hn : Matches n N) (h : maskLe m n = true) : M ≤ N :=
  fun _ hx => (hn _).mp (maskLe_sound h ((hm _).mpr hx))

theorem matches_inf {m n : Mask} {M N : Subgroup Element} (hm : Matches m M) (hn : Matches n N) :
    Matches (m &&& n) (M ⊓ N) := by
  intro x
  change (m &&& n).getLsbD x.val.val = true ↔ x ∈ M ∧ x ∈ N
  rw [BitVec.getLsbD_and,Bool.and_eq_true]
  exact and_congr (hm x) (hn x)

/-- A small list of actual elements in the chosen subgroup excludes every element
outside the proposed upper bound for its centralizer in the quotient. -/
def centralUpperCheck (gm nm cm : Mask) (fs : List Element) : Bool :=
  (packetElements gm).all fun x => maskHas cm x || fs.any fun y => !(maskHas nm ⁅x,y⁆)

def quotientBoundsCheck (dm nm cm : Mask) : Bool :=
  let z := (maskRow cm).card / (maskRow nm).card
  let d := (maskRow dm).card / (maskRow (nm &&& dm)).card
  decide (z ≤ 4) && decide (d*z ≤ 16)

/-- Base-two logarithms preserve the finite centralizer and mixed commutator budget. -/
theorem packet_logs_of_card_bounds {Q : Type*} [Group Q] (F : Subgroup Q)
    (hz : Nat.card (Subgroup.centralizer (F : Set Q)) ≤ 4)
    (hc : Nat.card (⁅F,(⊤ : Subgroup Q)⁆ : Subgroup Q) *
      Nat.card (Subgroup.centralizer (F : Set Q)) ≤ 16)
    [Finite Q] : commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2 := by
  have hzp : (0 : ℝ) < Nat.card (Subgroup.centralizer (F : Set Q)) := by
    exact_mod_cast Nat.card_pos (α := Subgroup.centralizer (F : Set Q))
  have hcp : (0 : ℝ) < Nat.card (⁅F,(⊤ : Subgroup Q)⁆ : Subgroup Q) := by
    exact_mod_cast Nat.card_pos (α := (⁅F,(⊤ : Subgroup Q)⁆ : Subgroup Q))
  constructor
  · unfold commutatorLog centralizerLog
    rw [← Real.logb_mul hcp.ne' hzp.ne']
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (mul_pos hcp hzp)).mpr
    norm_num
    exact_mod_cast hc
  · unfold centralizerLog
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hzp).mpr
    norm_num
    exact_mod_cast hz

/-- Lift the checked cardinal bounds from literal preimages to the original quotient. -/
theorem quotient_packet_of_masks {gm fm dm nm cm : Mask} {fs : List Element}
    {G F D : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hg : Matches gm G) (hf : Matches fm F) (hd : Matches dm D)
    (hn : Matches nm (N.map G.subtype)) (hFG : F ≤ G) (hDG : D ≤ G)
    (hFn : (F.comap G.subtype).Normal)
    (hcomm : ⁅F.comap G.subtype,(⊤ : Subgroup G)⁆ ≤ D.comap G.subtype)
    (hfgen : packetGenerationCheck fm fs = true) (hcu : centralUpperCheck gm nm cm fs = true)
    (hnum : quotientBoundsCheck dm nm cm = true) :
    ∃ P : Subgroup (G ⧸ N), P.Normal ∧ commutatorLog P + centralizerLog P ≤ 4 ∧ centralizerLog P ≤ 2 := by
  let q := QuotientGroup.mk' N
  let F₀ := F.comap G.subtype
  let D₀ := D.comap G.subtype
  let P := F₀.map q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let : F₀.Normal := hFn
  let C := Subgroup.centralizer (P : Set (G ⧸ N))
  let C₀ := C.comap q
  have hC : ∀ x : C₀, maskHas cm x.val.val := by
    intro x
    have h := List.all_eq_true.mp hcu x.val.val
      ((mem_packetElements _ _).mpr ((hg _).mpr x.val.property))
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    obtain ⟨y,hy,hyN⟩ := List.any_eq_true.mp h
    have hyF := (hf y).mp (packetGenerator_mem hfgen hy)
    let a : G := ⟨y,hFG hyF⟩
    have ha : a ∈ F₀ := hyF
    have hac : ⁅q x.val,q a⁆ = 1 :=
      Subgroup.mem_centralizer_iff_commutator_eq_one'.mp x.property _ ⟨a,ha,rfl⟩
    have han : ⁅x.val,a⁆ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change q ⁅x.val,a⁆ = 1
      rwa [map_commutatorElement])
    have hay : maskHas nm ⁅x.val.val,y⁆ := (hn _).mpr ⟨_,han,rfl⟩
    simp [hay] at hyN
  let cEmb : C₀ → ↥(maskRow cm) := fun x => ⟨x.val.val,mem_maskRow.mpr (hC x)⟩
  have hcardC : Nat.card C₀ ≤ (maskRow cm).card := by
    have h := Nat.card_le_card_of_injective cEmb (fun a b eq =>
      Subtype.ext (Subtype.ext (congrArg (fun x : ↥(maskRow cm) => x.val) eq)))
    have hm : Nat.card ↥(maskRow cm) = (maskRow cm).card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact h.trans_eq hm
  have hNC : N ≤ C₀ := by
    intro x hx
    change q x ∈ C
    have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hqx]
    exact C.one_mem
  have hker : q.ker = N := QuotientGroup.ker_mk' N
  have hCq : C₀.map q = C := Subgroup.map_comap_eq_self_of_surjective hq C
  have hzN : Nat.card C * Nat.card N = Nat.card C₀ := by
    have h := q.ker.relIndex_mul_card (K := C₀)
    rw [Subgroup.relIndex_ker,hCq,hker,inf_eq_left.mpr hNC] at h
    exact h
  have hNcard : Nat.card N = (maskRow nm).card := by
    rw [matches_card hn,N.card_map_of_injective G.subtype_injective]
  have hDmap : D₀.map G.subtype = D := by
    apply Subgroup.map_comap_eq_self
    simpa only [G.range_subtype] using hDG
  have hDcard : Nat.card D₀ = (maskRow dm).card := by
    rw [matches_card hd,← hDmap,D₀.card_map_of_injective G.subtype_injective]
  have hNDcard : Nat.card (N ⊓ D₀ : Subgroup G) = (maskRow (nm &&& dm)).card := by
    rw [matches_card (matches_inf hn hd),← hDmap,← Subgroup.map_inf _ _ _ G.subtype_injective,
      (N ⊓ D₀ : Subgroup G).card_map_of_injective G.subtype_injective]
  have hcommRel : Nat.card (D₀.map q) * Nat.card (N ⊓ D₀ : Subgroup G) = Nat.card D₀ := by
    have h := q.ker.relIndex_mul_card (K := D₀)
    rwa [Subgroup.relIndex_ker,hker] at h
  have hcq : ⁅P,(⊤ : Subgroup (G ⧸ N))⁆ ≤ D₀.map q := by
    have h := Subgroup.map_mono (f := q) hcomm
    rwa [Subgroup.map_commutator,Subgroup.map_top_of_surjective _ hq] at h
  have hZle : Nat.card C ≤ (maskRow cm).card / (maskRow nm).card := by
    rw [← hNcard]
    apply (Nat.le_div_iff_mul_le Nat.card_pos).mpr
    exact hzN.le.trans hcardC
  have hDle : Nat.card (⁅P,(⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N)) ≤
      (maskRow dm).card / (maskRow (nm &&& dm)).card := by
    apply (Subgroup.card_le_of_le hcq).trans
    rw [← hDcard,← hNDcard]
    exact (Nat.le_div_iff_mul_le Nat.card_pos).mpr hcommRel.le
  simp only [quotientBoundsCheck,Bool.and_eq_true,decide_eq_true_eq] at hnum
  obtain ⟨hc,hz⟩ := packet_logs_of_card_bounds P (hZle.trans hnum.1)
    ((Nat.mul_le_mul hDle hZle).trans hnum.2)
  exact ⟨P,Subgroup.Normal.map inferInstance _ hq,hc,hz⟩

/-- info: 'Erdos1162.TreeSylowEight.quotient_packet_of_masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotient_packet_of_masks

end Erdos1162.TreeSylowEight
