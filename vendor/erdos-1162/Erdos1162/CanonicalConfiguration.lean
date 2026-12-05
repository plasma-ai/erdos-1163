module

public import Erdos1162.ProfilePointLabel
public import Erdos1162.ConfigurationOrder
public import Erdos1162.CanonicalRecovery

/-!
# Realization of labelled critical configurations

Given binary orbit blocks `M i` for the six orbit types, `realizeProfileConfiguration` realizes a
labelled critical configuration as a subgroup of `Perm (Fin (2R + ε))`. Its order is the model
order, including every kernel factor (`card_realizeProfileConfiguration`). For a full configuration
its orbits are exactly the labelled orbits of the layout
(`mem_orbit_realizeProfileConfiguration_iff`), and it induces the specified group on each orbit
(`blockProjection_realizeProfileConfiguration`).
-/

@[expose] public section

namespace Erdos1162

variable (M : (i : Fin 6) → BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i)) {R : ℕ} {ε : Bool}

/-- Realize a labelled critical configuration as an actual permutation subgroup. -/
noncomputable def realizeProfileConfiguration (c : LabelledConfiguration R ε) :
    Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))) :=
  realizeBlockLift (fun i : ProfileBlock ε c.1.val => (M i.1).group)
    (profilePointLabel c.1 c.2.1) (fun i => (M i.1).quotient)
    (configurationQuotientSubgroup c.1 c.2.2)

/-- The model order, including every kernel factor, is the order of the realized subgroup. -/
theorem card_realizeProfileConfiguration (c : LabelledConfiguration R ε) :
    Nat.card (realizeProfileConfiguration M c) =
      2 ^ (Module.finrank (ZMod 2) c.2.2 + c.1.val.1.1.1.1 + c.1.val.1.2) *
        3 ^ c.1.val.2.toNat :=
  card_configurationBlockLift M c.1 (profilePointLabel c.1 c.2.1) c.2.2

/-- A full configuration has exactly the labelled orbits specified in its layout. -/
theorem mem_orbit_realizeProfileConfiguration_iff (c : LabelledConfiguration R ε)
    (hc : ConfigurationFull c) (x y : Fin (2 * R + ε.toNat)) :
    y ∈ MulAction.orbit (realizeProfileConfiguration M c) x ↔
      ((profilePointLabel c.1 c.2.1).symm x).1 = ((profilePointLabel c.1 c.2.1).symm y).1 :=
  mem_orbit_realizeBlockLift_iff _ _ _ (fun i => (M i.1).quotient_surjective) _
    (fun i => (configurationQuotientSubgroup_full_iff c.1 c.2.2 i).mpr (hc i))
    (fun i => (M i.1).transitive) x y

/-- On each actual orbit the full configuration induces its entire specified permutation group. -/
theorem blockProjection_realizeProfileConfiguration (c : LabelledConfiguration R ε)
    (hc : ConfigurationFull c) (i : ProfileBlock ε c.1.val) :
    blockProjection (profilePointLabel c.1 c.2.1) (realizeProfileConfiguration M c) i = (M i.1).group :=
  blockProjection_realizeBlockLift _ _ _ (fun j => (M j.1).quotient_surjective) _ i
    ((configurationQuotientSubgroup_full_iff c.1 c.2.2 i).mpr (hc i))

end Erdos1162
