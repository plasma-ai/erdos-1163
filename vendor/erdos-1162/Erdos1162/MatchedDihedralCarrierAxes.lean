module

public import Erdos1162.DegreeEightPacketGeometry
public import Erdos1162.MatchedDihedral
import Erdos1162.MatchedDihedralCodes
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Certified carrier axes for matched dihedral quotients

Lists six source and normal-axis mask pairs `matchedDihedralCarrierAxes`, each with a row of codes
checked by computation. For a subgroup `G` of the binary-tree group and `N ≤ G` matching a listed
pair, `exists_matchedDihedral_epi_of_carrier_axis` gives a surjection `G → matchedDihedral` with
kernel exactly `N`, so `G ⧸ N` is isomorphic to `matchedDihedral`
(`nonempty_matchedDihedral_quotient_of_carrier_axis`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.TreeSylowEight

private structure MatchedDihedralRow where
  source : Mask
  axis : Mask
  codes : Array (Fin 32)
  generators : List Element
  representatives : Array (Fin 128)

private def MatchedDihedralRow.code (r : MatchedDihedralRow) (x : Element) : Fin 32 :=
  r.codes[x.val.val]?.getD 0

private def MatchedDihedralRow.representative (r : MatchedDihedralRow) (c : Fin 32) : Element :=
  Element.mk (r.representatives[c.val]?.getD 0)

private def MatchedDihedralRow.check (r : MatchedDihedralRow) : Bool :=
  let members := packetElements r.source
  packetGenerationCheck r.source r.generators &&
  decide (r.code 1 = 0) &&
  members.all (fun x => decide (r.code x = 0 ↔ maskHas r.axis x)) &&
  r.generators.all (fun x => members.all (fun y =>
    decide (r.code (x * y) = matchedDihedralCodeMul (r.code x) (r.code y)))) &&
  (List.finRange 32).all (fun c =>
    maskHas r.source (r.representative c) && decide (r.code (r.representative c) = c))

private theorem MatchedDihedralRow.sound (r : MatchedDihedralRow) (hc : r.check = true)
    {G : Subgroup Element} (N : Subgroup G)
    (hg : Matches r.source G) (hn : Matches r.axis (N.map G.subtype)) :
    ∃ p : G →* matchedDihedral, Function.Surjective p ∧ p.ker = N := by
  simp only [MatchedDihedralRow.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hgens, hone⟩, hkernel⟩, hsteps⟩, hsurj⟩ := hc
  let f : G → matchedDihedral := fun x => matchedDihedralCode (r.code x.val)
  have hf1 : f 1 = 1 := by
    change matchedDihedralCode (r.code 1) = 1
    rw [hone, matchedDihedralCode_zero]
  let Good : Subgroup G := {
    carrier := {x | ∀ y, f (x * y) = f x * f y}
    one_mem' := by
      change ∀ y : G, f (1 * y) = f 1 * f y
      intro y
      rw [one_mul, hf1, one_mul]
    mul_mem' {a b} ha hb := by
      change ∀ y : G, f (a * y) = f a * f y at ha
      change ∀ y : G, f (b * y) = f b * f y at hb
      change ∀ y : G, f ((a * b) * y) = f (a * b) * f y
      intro y
      rw [mul_assoc a b y, ha (b * y), hb y, ha b, mul_assoc]
    inv_mem' {a} ha := by
      change ∀ y : G, f (a * y) = f a * f y at ha
      change ∀ y : G, f (a⁻¹ * y) = f a⁻¹ * f y
      have h1 := ha a⁻¹
      rw [mul_inv_cancel, hf1] at h1
      have hi : f a⁻¹ = (f a)⁻¹ := eq_inv_of_mul_eq_one_right h1.symm
      intro y
      have hy := ha (a⁻¹ * y)
      rw [← mul_assoc, mul_inv_cancel, one_mul] at hy
      rw [hi, hy, inv_mul_cancel_left] }
  have hgood : G.comap G.subtype ≤ Good := by
    apply packetGenerationCheck_sound hg le_rfl hgens Good
    intro x hx
    change ∀ y : G, f (x * y) = f x * f y
    intro y
    have hy : y.val ∈ packetElements r.source := (mem_packetElements _ _).mpr
      ((hg _).mpr y.property)
    have h := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp hsteps x.val hx) y.val hy)
    change matchedDihedralCode (r.code (x.val * y.val)) =
      matchedDihedralCode (r.code x.val) * matchedDihedralCode (r.code y.val)
    rw [h, matchedDihedralCode_mul]
  let p : G →* matchedDihedral := {
    toFun := f
    map_one' := hf1
    map_mul' x y := hgood (show x ∈ G.comap G.subtype from x.property) y }
  refine ⟨p, ?_, ?_⟩
  · intro z
    obtain ⟨c, rfl⟩ := matchedDihedralCode_surjective z
    have h := List.all_eq_true.mp hsurj c (List.mem_finRange c)
    obtain ⟨hmem, hcode⟩ := Bool.and_eq_true_iff.mp h
    let x : G := ⟨r.representative c, (hg _).mp hmem⟩
    refine ⟨x, ?_⟩
    change matchedDihedralCode (r.code (r.representative c)) = matchedDihedralCode c
    rw [of_decide_eq_true hcode]
  · ext x
    have hx : x.val ∈ packetElements r.source := (mem_packetElements _ _).mpr
      ((hg _).mpr x.property)
    have hk := of_decide_eq_true (List.all_eq_true.mp hkernel x.val hx)
    change matchedDihedralCode (r.code x.val) = 1 ↔ x ∈ N
    rw [← matchedDihedralCode_zero]
    exact matchedDihedralCode_injective.eq_iff.trans
      (hk.trans ((hn _).trans (Subgroup.mem_map_iff_mem G.subtype_injective)))

private def carrier0 : MatchedDihedralRow where
  source := 112984386376317983100976908038895042645
  axis := 1
  codes := #[0, 0, 1, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8, 0, 13, 0, 12, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 24, 0, 18, 0, 26,
    0, 25, 0, 17, 0, 27, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 30, 0, 20, 0, 28,
    0, 31, 0, 23, 0, 29, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0,
    6, 0, 7, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 14, 0, 11, 0, 10, 0]
  generators := [⟨41⟩, ⟨96⟩, ⟨24⟩, ⟨4⟩, ⟨2⟩]
  representatives := #[0, 2, 100, 102, 4, 6, 96, 98, 26, 24, 126, 124, 30, 28, 122, 120,
    41, 51, 45, 55, 77, 87, 73, 83, 43, 49, 47, 53, 79, 85, 75, 81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier0_checked : carrier0.check = true := by decide +kernel

private def carrier1 : MatchedDihedralRow where
  source := 259512229402444357352478392854987422915
  axis := 1329227995784915872903807060280344577
  codes := #[0, 1, 0, 0, 0, 0, 4, 5, 0, 0, 24, 26, 16, 18, 0, 0,
    0, 0, 20, 22, 28, 30, 0, 0, 12, 13, 0, 0, 0, 0, 8, 9,
    0, 0, 19, 17, 27, 25, 0, 0, 11, 10, 0, 0, 0, 0, 15, 14,
    7, 6, 0, 0, 0, 0, 3, 2, 0, 0, 31, 29, 23, 21, 0, 0,
    0, 0, 31, 29, 23, 21, 0, 0, 7, 6, 0, 0, 0, 0, 3, 2,
    11, 10, 0, 0, 0, 0, 15, 14, 0, 0, 19, 17, 27, 25, 0, 0,
    12, 13, 0, 0, 0, 0, 8, 9, 0, 0, 20, 22, 28, 30, 0, 0,
    0, 0, 24, 26, 16, 18, 0, 0, 0, 1, 0, 0, 0, 0, 4, 5]
  generators := [⟨10⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 1, 55, 54, 6, 7, 49, 48, 30, 31, 41, 40, 24, 25, 47, 46,
    12, 35, 13, 34, 18, 61, 19, 60, 10, 37, 11, 36, 20, 59, 21, 58]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier1_checked : carrier1.check = true := by decide +kernel

private def carrier2 : MatchedDihedralRow where
  source := 260215927645423530883757052741940396995
  axis := 1329227995784915872903807060280344577
  codes := #[0, 1, 0, 0, 0, 0, 4, 5, 16, 18, 0, 0, 0, 0, 24, 26,
    28, 30, 0, 0, 0, 0, 20, 22, 12, 13, 0, 0, 0, 0, 8, 9,
    19, 17, 0, 0, 0, 0, 27, 25, 3, 2, 0, 0, 0, 0, 7, 6,
    15, 14, 0, 0, 0, 0, 11, 10, 31, 29, 0, 0, 0, 0, 23, 21,
    31, 29, 0, 0, 0, 0, 23, 21, 15, 14, 0, 0, 0, 0, 11, 10,
    3, 2, 0, 0, 0, 0, 7, 6, 19, 17, 0, 0, 0, 0, 27, 25,
    12, 13, 0, 0, 0, 0, 8, 9, 28, 30, 0, 0, 0, 0, 20, 22,
    16, 18, 0, 0, 0, 0, 24, 26, 0, 1, 0, 0, 0, 0, 4, 5]
  generators := [⟨8⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 1, 41, 40, 6, 7, 47, 46, 30, 31, 55, 54, 24, 25, 49, 48,
    8, 33, 9, 32, 22, 63, 23, 62, 14, 39, 15, 38, 16, 57, 17, 56]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier2_checked : carrier2.check = true := by decide +kernel

private def carrier3 : MatchedDihedralRow where
  source := 338953159128334988727876886729473392895
  axis := 1
  codes := #[0, 16, 1, 17, 2, 18, 3, 19, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 20, 5, 21, 6, 22, 7, 23,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    8, 24, 9, 25, 10, 26, 11, 27, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 12, 28, 13, 29, 14, 30, 15, 31]
  generators := [⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 2, 4, 6, 24, 26, 28, 30, 96, 98, 100, 102, 120, 122, 124, 126,
    1, 3, 5, 7, 25, 27, 29, 31, 97, 99, 101, 103, 121, 123, 125, 127]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier3_checked : carrier3.check = true := by decide +kernel

private def carrier4 : MatchedDihedralRow where
  source := 338953159128644469015403805423079260415
  axis := 1329227995784915872903807060280344577
  codes := #[0, 1, 16, 18, 19, 17, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 28, 30, 31, 29, 15, 14,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 20, 22, 23, 21, 7, 6,
    8, 9, 24, 26, 27, 25, 11, 10, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 24, 26, 27, 25, 11, 10,
    4, 5, 20, 22, 23, 21, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0,
    12, 13, 28, 30, 31, 29, 15, 14, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 18, 19, 17, 3, 2]
  generators := [⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 1, 7, 6, 40, 41, 47, 46, 48, 49, 55, 54, 24, 25, 31, 30,
    2, 5, 3, 4, 42, 45, 43, 44, 50, 53, 51, 52, 26, 29, 27, 28]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier4_checked : carrier4.check = true := by decide +kernel

private def carrier5 : MatchedDihedralRow where
  source := 340282366920938463463374607431768211455
  axis := 1329228075013078387168144653841072129
  codes := #[0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23,
    4, 20, 5, 21, 6, 22, 7, 23, 0, 16, 1, 17, 2, 18, 3, 19,
    8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31,
    12, 28, 13, 29, 14, 30, 15, 31, 8, 24, 9, 25, 10, 26, 11, 27,
    8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31,
    12, 28, 13, 29, 14, 30, 15, 31, 8, 24, 9, 25, 10, 26, 11, 27,
    0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23,
    4, 20, 5, 21, 6, 22, 7, 23, 0, 16, 1, 17, 2, 18, 3, 19]
  generators := [⟨8⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩]
  representatives := #[0, 2, 4, 6, 8, 10, 12, 14, 32, 34, 36, 38, 40, 42, 44, 46,
    1, 3, 5, 7, 9, 11, 13, 15, 33, 35, 37, 39, 41, 43, 45, 47]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem carrier5_checked : carrier5.check = true := by decide +kernel

/-- The six original source and normal-axis masks with a matched-dihedral quotient. -/
def matchedDihedralCarrierAxes : List (Mask × Mask) :=
  [(112984386376317983100976908038895042645, 1),
   (259512229402444357352478392854987422915, 1329227995784915872903807060280344577),
   (260215927645423530883757052741940396995, 1329227995784915872903807060280344577),
   (338953159128334988727876886729473392895, 1),
   (338953159128644469015403805423079260415, 1329227995784915872903807060280344577),
   (340282366920938463463374607431768211455, 1329228075013078387168144653841072129)]

private def carriers : List MatchedDihedralRow := [carrier0, carrier1, carrier2, carrier3, carrier4, carrier5]

private theorem carriers_matches :
    carriers.map (fun r => (r.source, r.axis)) = matchedDihedralCarrierAxes := rfl

private theorem carriers_checked : carriers.all MatchedDihedralRow.check = true := by
  simp only [carriers, List.all_cons, List.all_nil, Bool.and_true, carrier0_checked, carrier1_checked, carrier2_checked, carrier3_checked, carrier4_checked, carrier5_checked]

/-- Each recorded axis is the exact kernel of a surjection to the common
matched-dihedral action. -/
theorem exists_matchedDihedral_epi_of_carrier_axis {G : Subgroup Element} (N : Subgroup G)
    {gm nm : Mask} (hrow : (gm, nm) ∈ matchedDihedralCarrierAxes)
    (hg : Matches gm G) (hn : Matches nm (N.map G.subtype)) :
    ∃ p : G →* matchedDihedral, Function.Surjective p ∧ p.ker = N := by
  rw [← carriers_matches] at hrow
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hrow
  have hsource : r.source = gm := congrArg Prod.fst he
  have haxis : r.axis = nm := congrArg Prod.snd he
  exact r.sound (List.all_eq_true.mp carriers_checked r hr) N
    (hsource.symm ▸ hg) (haxis.symm ▸ hn)

theorem nonempty_matchedDihedral_quotient_of_carrier_axis {G : Subgroup Element}
    (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hrow : (gm, nm) ∈ matchedDihedralCarrierAxes)
    (hg : Matches gm G) (hn : Matches nm (N.map G.subtype)) :
    Nonempty (G ⧸ N ≃* matchedDihedral) := by
  obtain ⟨p, hp, hker⟩ := exists_matchedDihedral_epi_of_carrier_axis N hrow hg hn
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp)⟩

/-- info: 'Erdos1162.TreeSylowEight.nonempty_matchedDihedral_quotient_of_carrier_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_matchedDihedral_quotient_of_carrier_axis

end Erdos1162.TreeSylowEight
