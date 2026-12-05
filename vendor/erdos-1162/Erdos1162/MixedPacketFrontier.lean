module

public import Erdos1162.MixedPacketPlacement

/-!
# Subgroups with a native mixed packet

Defines `HasNativeMixedPacketOrbits`: for some splitting `n = b+3c+4t` with `0 < 3c+4t`, the
subgroup of `S_n` has a nonempty packet of cyclic triple and alternating quadruple orbits whose
exterior on the remaining `b` labels has a faithful representation by binary actions and full
symmetric triples (`HasMixedPacket`).
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- The actual subgroup has a nonempty packet of cyclic triples and
alternating quadruples, with a binary and symmetric-triple exterior. -/
def HasNativeMixedPacketOrbits {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (b c t : ℕ) (e : b+(3*c+4*t)=n), 0<3*c+4*t ∧ (e ▸ HasMixedPacket b c t) H

end Erdos1162
