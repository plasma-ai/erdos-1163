module

public import Erdos1162.DegreeEightPacketGeometry
public import Erdos1162.CyclicAxisOrbitDeletion

/-!
# Cyclic source masks of order eight

`cyclicEightSourceRows` lists four order-eight source masks with a generator for each matching group
(`cyclicEightSourceRows_sound`). A marked eight-point orbit whose local group is isomorphic to a
group matching one of these rows has cyclic quotient by its local kernel
(`cyclicEightSourceRows_hasCyclicLocalAxis`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.TreeSylowEight

/-- The order-eight cyclic source masks that remain after short
coset comparison, with a generator in each actual source. -/
def cyclicEightSourceRows : List (Mask × Element) :=
  [(1329390265042636653005647610848477185, ⟨19⟩),
   (1329877032892535105980704770106589185, ⟨21⟩),
   (1370766370730566338989111034758825985, ⟨11⟩),
   (1495381497734212667060461582776541185, ⟨13⟩)]

private def cyclicEightSourceCheck (r : Mask × Element) : Bool :=
  maskHas r.1 r.2 && decide ((maskRow r.1).card = 8) &&
    decide (r.2^4 ≠ 1)

private theorem cyclicEightSourceRows_checked :
    cyclicEightSourceRows.all cyclicEightSourceCheck = true := by decide +kernel

/-- A checked generator makes the literal subgroup cyclic. -/
theorem cyclicEightSourceRows_sound {G : Subgroup Element} {r : Mask × Element}
    (hr : r ∈ cyclicEightSourceRows) (hg : Matches r.1 G) : IsCyclic G := by
  have hc := List.all_eq_true.mp cyclicEightSourceRows_checked r hr
  simp only [cyclicEightSourceCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hmem,hsize⟩,hpow⟩ := hc
  let x : G := ⟨r.2,(hg _).mp hmem⟩
  have hcard : Nat.card G = 8 := (matches_card hg).symm.trans hsize
  have hd : orderOf x ∣ 8 := hcard ▸ orderOf_dvd_natCard x
  have hbound := Nat.le_of_dvd (by decide : 0 < 8) hd
  apply isCyclic_of_orderOf_eq_card x
  rw [hcard]
  by_contra h
  have small : ∀ d : Fin 9, d.val ∣ 8 → d.val ≠ 8 → d.val ∣ 4 := by decide
  have h4 := (orderOf_dvd_iff_pow_eq_one).mp (small ⟨orderOf x,by omega⟩ hd h)
  exact hpow (congrArg Subtype.val h4)

/-- Any actual local quotient of one of the cyclic source masks is cyclic. -/
theorem cyclicEightSourceRows_hasCyclicLocalAxis {n : ℕ}
    {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin 8))} {u : Fin 8 ↪ Fin n}
    (hn : (localKernel H u U).Normal) {G : Subgroup Element} (e : U ≃* G)
    {r : Mask × Element} (hr : r ∈ cyclicEightSourceRows) (hg : Matches r.1 G) :
    HasCyclicLocalAxis H u U := by
  let : IsCyclic G := cyclicEightSourceRows_sound hr hg
  let : IsCyclic U := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  let := hn
  exact ⟨hn, isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)⟩

end Erdos1162.TreeSylowEight

/-- info: 'Erdos1162.TreeSylowEight.cyclicEightSourceRows_hasCyclicLocalAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.TreeSylowEight.cyclicEightSourceRows_hasCyclicLocalAxis
