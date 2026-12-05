module

public import Erdos1162.PrimeDegreeCyclicNormalizer
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotients by a normal five-cycle

For a subgroup `U` of `S_p` with a normal subgroup `P` of prime order `p`, conjugation embeds
`U ⧸ P` into `(ZMod p)ˣ` (`normal_prime_cycle_quotient_units_embedding`). For `p = 5`, the quotient
`U ⧸ P` is cyclic of order one, two or four (`five_cycle_normal_quotient_cyclic_and_card`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- Conjugation identifies the quotient by a normal full cycle with a
subgroup of the unit group at the prime degree. -/
theorem normal_prime_cycle_quotient_units_embedding {p : ℕ} (hp : p.Prime)
    (U : Subgroup (Perm (Fin p))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = p) :
    ∃ j : (U ⧸ P) →* (ZMod p)ˣ, Function.Injective j := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  let N := Subgroup.normalizer (P : Set U)
  have hN : N = ⊤ := Subgroup.normalizer_eq_top_iff.mpr inferInstance
  let i : U →* N := {
    toFun := fun u => ⟨u,hN.symm ▸ Subgroup.mem_top u⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  let ρ := P.normalizerMonoidHom.comp i
  have hker : ρ.ker = P := by
    change (P.normalizerMonoidHom.comp i).ker = P
    rw [← MonoidHom.comap_ker,Subgroup.normalizerMonoidHom_ker,centralizer_eq_self_of_card_eq_prime hp P hP]
    rfl
  let equiv : MulAut P ≃* (ZMod p)ˣ :=
    (IsCyclic.mulAutMulEquiv P).trans (Units.mapEquiv (ZMod.ringEquivCongr hP).toMulEquiv)
  let f := QuotientGroup.lift P ρ hker.ge
  have hf := (QuotientGroup.injective_lift_iff P ρ hker.ge).mpr hker.symm
  exact ⟨equiv.toMonoidHom.comp f,equiv.injective.comp hf⟩

local instance fiveCyclePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_units_card : Nat.card (ZMod 5)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units]

/-- The quotient of the literal five-point group by the normal five-cycle
is cyclic of order one, two, or four. -/
theorem five_cycle_normal_quotient_cyclic_and_card (U : Subgroup (Perm (Fin 5)))
    (P : Subgroup U) [P.Normal] (hP : Nat.card P = 5) :
    IsCyclic (U ⧸ P) ∧ (Nat.card (U ⧸ P) = 1 ∨ Nat.card (U ⧸ P) = 2 ∨ Nat.card (U ⧸ P) = 4) := by
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding (by decide : Nat.Prime 5) U P hP
  let : IsCyclic (ZMod 5)ˣ := ZMod.isCyclic_units_prime (by decide)
  have hd := Subgroup.card_dvd_of_injective j hj
  rw [five_units_card] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hpos : 0 < Nat.card (U ⧸ P) := Nat.card_pos
  have hne : Nat.card (U ⧸ P) ≠ 3 := by
    intro h
    rw [h] at hd
    exact (by decide : ¬ 3 ∣ 4) hd
  exact ⟨isCyclic_of_injective j hj,by omega⟩

/-- info: 'Erdos1162.normal_prime_cycle_quotient_units_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_prime_cycle_quotient_units_embedding

/-- info: 'Erdos1162.five_cycle_normal_quotient_cyclic_and_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_cycle_normal_quotient_cyclic_and_card

end Erdos1162
