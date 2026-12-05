module

public import Erdos1162.SubdirectSocle
public import Erdos1162.TransitiveConstituent

/-!
# Socle length of orbit-bounded soluble groups

`bounded_orbit_socle_height` shows that a soluble subgroup of `S_b` with orbit cutoff `C` has socle
length at most `C!`. The group is a subdirect product of its transitive constituents, each of order
at most `C!`.
-/

public section

namespace Erdos1162.BoundedOrbitCount

theorem bounded_orbit_socle_height {C b : ℕ} (G : Subgroup (Equiv.Perm (Fin b)))
    [Group.IsSolvable G] (hG : HasOrbitCutoff C G) : HasSocleLengthAtMost G C.factorial := by
  classical
  let (i : MulAction.orbitRel.Quotient G (Fin b)) : Group.IsSolvable (transitiveConstituent G i) :=
    Group.isSolvable_of_surjective (toTransitiveConstituent_surjective i)
  exact HasSocleLengthAtMost.of_subdirect (simultaneousRestriction G (Fin b))
    (simultaneousRestriction_injective (G := G)) toTransitiveConstituent_surjective
    (fun i => HasSocleLengthAtMost.of_finite.mono (card_transitiveConstituent_le_factorial hG i))

end Erdos1162.BoundedOrbitCount
