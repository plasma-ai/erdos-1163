module

public import Erdos1162.MatchedDihedralCarrierAxes
public import Erdos1162.MatchedDihedralEvenRow

/-!
# Recognition of matched dihedral axes on eight points

If a subgroup `H` induces an eight-point action `U` with local kernel `N`, and an isomorphism
`e : U ≃* G` onto a subgroup `G` of the binary-tree group makes `G` and `e(N)` match a pair of masks
in `matchedDihedralCarrierAxes`, then `H` lies in the counted family `HasMatchedDihedralAxisEight`
(`hasMatchedDihedralAxisEight_of_carrier_axis`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv

namespace Erdos1162.TreeSylowEight

/-- The actual local subgroup and its normal axis lie in the counted
matched-dihedral family when their transported masks match a certificate. -/
theorem hasMatchedDihedralAxisEight_of_carrier_axis {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : localKernel H u U = N) {G : Subgroup Element} (e : U ≃* G)
    {gm nm : Mask} (hrow : (gm,nm) ∈ matchedDihedralCarrierAxes)
    (hg : Matches gm G) (hn : Matches nm ((N.map e.toMonoidHom).map G.subtype)) :
    HasMatchedDihedralAxisEight H := by
  let M := N.map e.toMonoidHom
  let : M.Normal := Subgroup.Normal.map (inferInstance : N.Normal) e.toMonoidHom e.surjective
  obtain ⟨a⟩ := nonempty_matchedDihedral_quotient_of_carrier_axis M hrow hg hn
  let transport := QuotientGroup.congr N M e rfl
  exact ⟨U,u,hu,⟨N,inferInstance⟩,hN,⟨transport.trans a⟩⟩

/-- info: 'Erdos1162.TreeSylowEight.hasMatchedDihedralAxisEight_of_carrier_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasMatchedDihedralAxisEight_of_carrier_axis

end Erdos1162.TreeSylowEight
