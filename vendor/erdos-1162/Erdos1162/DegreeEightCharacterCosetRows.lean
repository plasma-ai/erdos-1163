module

public import Erdos1162.BinaryCharacterAxisEvenRow
public import Erdos1162.DegreeEightPacketGeometry

/-!
# Character coset rows for degree-eight axes

`characterCosetRows` lists source masks, axis masks and central involution representatives for
residual eight-point quotients, verified by kernel computation. For a `2`-group matching a row, the
center of the quotient by the axis has exactly one nonidentity involution
(`characterCosetRows_sound`), so a marked binary eight-point orbit matching a row has a binary
character axis (`characterCosetRows_hasBinaryCharacterAxisEight`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv
open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

private def centralModuloCheck (gm nm : Mask) (a : Element) : Bool :=
  (packetElements gm).all (fun b => maskHas nm ⁅b,a⁆)

/-- The chosen word represents a nonidentity central involution. Every word
with the same properties belongs to its coset. -/
private def characterCosetCheck (gm nm : Mask) (z : Element) : Bool :=
  maskHas gm z && !(maskHas nm z) && maskHas nm (z^2) &&
    centralModuloCheck gm nm z && (packetElements gm).all (fun a =>
      maskHas nm a || !(maskHas nm (a^2)) || !(centralModuloCheck gm nm a) ||
        maskHas nm (a*z⁻¹))

private theorem characterCosetCheck_sound {U : Type} [Group U] {G : Subgroup Element}
    (e : U ≃* G) (N : Subgroup U) [N.Normal] (hU : IsPGroup 2 U) {gm nm : Mask}
    {z : Element} (hg : Matches gm G) (hn : Matches nm ((N.map e.toMonoidHom).map G.subtype))
    (hc : characterCosetCheck gm nm z = true) : HasUniqueCentralBinaryInvolution (U ⧸ N) := by
  simp only [characterCosetCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hzG, hzN⟩, hz₂⟩, hzC⟩, hall⟩ := hc
  let q := (QuotientGroup.mk' N).comp e.symm.toMonoidHom
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective N).comp e.symm.surjective
  have hqker : q.ker = N.map e.toMonoidHom := by
    have h := MonoidHom.ker_comp_mulEquiv (QuotientGroup.mk' N) e.symm
    change q.ker = (QuotientGroup.mk' N).ker.map e.toMonoidHom at h
    rwa [QuotientGroup.ker_mk'] at h
  have htest (a : G) : maskHas nm a.val ↔ q a = 1 := by
    rw [hn a.val, ← MonoidHom.mem_ker, hqker]
    exact Subgroup.mem_map_iff_mem G.subtype_injective
  have hG (a : G) : a.val ∈ packetElements gm :=
    (mem_packetElements gm a.val).mpr ((hg _).mpr a.property)
  have hcent (a : G) : centralModuloCheck gm nm a.val = true ↔
      q a ∈ Subgroup.center (U ⧸ N) := by
    unfold centralModuloCheck
    constructor
    · intro ha
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨b, rfl⟩ := hq y
      have h : q ⁅b,a⁆ = 1 := (htest ⁅b,a⁆).mp (List.all_eq_true.mp ha b.val (hG b))
      rw [map_commutatorElement] at h
      exact (commutatorElement_eq_one_iff_commute.mp h).eq
    · intro ha
      apply List.all_eq_true.mpr
      intro y hy
      let b : G := ⟨y, (hg _).mp ((mem_packetElements gm y).mp hy)⟩
      apply (htest ⁅b,a⁆).mpr
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp ha (q b))
  let z₀ : G := ⟨z, (hg _).mp hzG⟩
  refine ⟨hU.to_quotient N, q z₀, (hcent z₀).mp hzC, ?_, ?_, ?_⟩
  · rw [← map_pow]
    exact (htest (z₀^2)).mp hz₂
  · intro h
    have hz := (htest z₀).mpr h
    change maskHas nm z = true at hz
    simp [hz] at hzN
  · intro x hxC hx₂ hx₁
    obtain ⟨a, rfl⟩ := hq x
    have haN : maskHas nm a.val = false :=
      Bool.eq_false_of_not_eq_true (fun ha => hx₁ ((htest a).mp ha))
    have ha₂ : maskHas nm (a.val^2) = true :=
      (htest (a^2)).mpr (by rwa [map_pow])
    have haC := (hcent a).mpr hxC
    have haz : maskHas nm (a.val*z⁻¹) := by
      simpa [haN, ha₂, haC] using List.all_eq_true.mp hall a.val (hG a)
    have h := (htest (a*z₀⁻¹)).mp haz
    rw [map_mul, map_inv] at h
    exact mul_inv_eq_one.mp h

/-- Source masks, axis masks, and involution representatives for the residual
eight-point quotients with a unique nonidentity central involution. -/
def characterCosetRows : List (Mask × Mask × Fin 128) :=
[
  (1370928719139380612372800598765471745, 1, 120),
  (1496030614147063435384185466285727745, 1, 120),
  (3987684225272255613289408036708810755, 1, 120),
  (3987699199394078281930752086142615555, 1, 120),
  (4050235191345198725203904916502612995, 1, 120),
  (4237888033856722959720982217782996995, 1, 120),
  (4988499503946589572771001576225554435, 1, 120),
  (86399830025759852679065733246578851905, 1, 120),
  (86399830025838125903501073210765475905, 1, 120),
  (86608328059033922603608154638618470465, 1, 120),
  (87077460221020038291127261229920453185, 1, 120),
  (113870524904410819303781803146819054165, 1, 120),
  (113870524904410819303781803146819054165, 1329227995784915872903807060280344577, 24),
  (139568947876500663712225096350679695465, 1, 120),
  (139568947876555277880612199649551319145, 1, 120),
  (140116268732151132014330720707198675305, 1, 120),
  (140116268732151132014330720707198675305, 1329227995784915872903807060280344577, 24),
  (140350834813144189858090274002849666665, 1, 120),
  (140350834813144189858090274002849666665, 1329227995784915872903807060280344577, 24),
  (171470416685469136652974267696756555905, 1, 120),
  (171470421676767212724991745183843352705, 1, 120),
  (171595523590343997248411934497397282945, 1, 120),
  (171658074537847838659917626931157410945, 1, 120),
  (171814451928966824064914367969218413185, 1, 120),
  (259199474627623104388971011897504563395, 1, 120),
  (259199474627786946894132321794119434435, 1, 120),
  (259512229402444357352478392854987422915, 1, 120),
  (260215927645423530883757052741940396995, 1, 120),
  (338953159128644469015403805423079260415, 1, 120),
  (340282366920938463463374607431768211455, 1, 120),
  (340282366920938463463374607431768211455, 1329227995784915872903807060280344577, 24)
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem characterCosetRows_checked :
    characterCosetRows.all (fun row => characterCosetCheck row.1 row.2.1
      (Element.mk row.2.2)) = true := by
  decide +kernel

/-- In each recorded axis quotient, the center has one nonidentity involution. -/
theorem characterCosetRows_sound {U : Type} [Group U] {G : Subgroup Element}
    (e : U ≃* G) (N : Subgroup U) [N.Normal] (hU : IsPGroup 2 U)
    {row : Mask × Mask × Fin 128} (hr : row ∈ characterCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) :
    HasUniqueCentralBinaryInvolution (U ⧸ N) :=
  characterCosetCheck_sound e N hU hg hn (List.all_eq_true.mp characterCosetRows_checked row hr)

/-- Transport a checked axis to the actual eight-point orbit of the original
permutation subgroup. -/
theorem characterCosetRows_hasBinaryCharacterAxisEight {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : localKernel H u U = N) (hU : IsPGroup 2 U)
    {G : Subgroup Element} (e : U ≃* G) {row : Mask × Mask × Fin 128}
    (hr : row ∈ characterCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) : HasBinaryCharacterAxisEight H :=
  ⟨U, u, hu, ⟨N, inferInstance⟩, hN, characterCosetRows_sound e N hU hr hg hn⟩

/-- info: 'Erdos1162.TreeSylowEight.characterCosetRows_hasBinaryCharacterAxisEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms characterCosetRows_hasBinaryCharacterAxisEight

end Erdos1162.TreeSylowEight
