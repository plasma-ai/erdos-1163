module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.GroupTheory.Index

/-!
# Simple quotients surviving restriction to a kernel

If `f : H →* A` is surjective onto a simple group `A`, `g : H →* T` is another homomorphism, and
`|A|` does not divide `|T|`, then `f` restricted to the kernel of `g` is still surjective
(`surjective_comp_ker_subtype_of_not_dvd_card`).
-/

@[expose] public section

namespace Erdos1163

/-- A simple quotient whose order does not divide the order of a second
target is already reached by restricting to the kernel of the second map. -/
theorem surjective_comp_ker_subtype_of_not_dvd_card {H A T : Type*}
    [Group H] [Group A] [Group T] [IsSimpleGroup A] (f : H →* A) (g : H →* T)
    (hf : Function.Surjective f) (hnd : ¬ Nat.card A ∣ Nat.card T) :
    Function.Surjective (f.comp g.ker.subtype) := by
  let _ : (g.ker.map f).Normal := Subgroup.Normal.map inferInstance f hf
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (g.ker.map f) with hbot | htop
  · have hker : g.ker ≤ f.ker := (Subgroup.map_eq_bot_iff _).mp hbot
    have hlift := QuotientGroup.lift_surjective_of_surjective g.ker f hf hker
    have hdvd := Subgroup.card_dvd_of_surjective hlift
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv] at hdvd
    exact (hnd (hdvd.trans g.range.card_subgroup_dvd_card)).elim
  · apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype, htop]

end Erdos1163
