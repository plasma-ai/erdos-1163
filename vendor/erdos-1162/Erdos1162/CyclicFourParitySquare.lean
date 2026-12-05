module

public import Erdos1162.CyclicFourPowerSubgroups

/-!
# Parity map of cyclic-four packets

`cyclicFourPacketParity` reduces each coordinate of `(ℤ/4)^a` modulo two and is surjective
(`cyclicFourPacketParity_surjective`). `cyclicFourPacketParityKernel` identifies its kernel with
`(ℤ/2)^a` through the doubled coordinates, and `cyclicFourPacketParityKernel_parity` shows that the
kernel element attached to the parity of `x` is `x^2`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

local notation "cyclicFourParity" => ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

local notation "evenLift" => (fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))

private theorem parity_evenLift (b : ZMod 2) : cyclicFourParity (evenLift b) = 0 := by
  revert b
  decide

private theorem evenLift_add (b c : ZMod 2) : evenLift (b + c) = evenLift b + evenLift c := by
  revert b c
  decide

private theorem evenLift_div_two (z : ZMod 4) :
    cyclicFourParity z = 0 → evenLift ((z.val / 2 : ℕ) : ZMod 2) = z := by
  revert z
  decide

private theorem div_two_evenLift (b : ZMod 2) : (((evenLift b).val / 2 : ℕ) : ZMod 2) = b := by
  revert b
  decide

private theorem evenLift_parity (z : ZMod 4) : evenLift (cyclicFourParity z) = z + z := by
  revert z
  decide

/-- Reduce each cyclic-four coordinate modulo two. -/
def cyclicFourPacketParity (a : ℕ) : CyclicFourPower a →* Multiplicative (Fin a → ZMod 2) where
  toFun x := Multiplicative.ofAdd (fun i => cyclicFourParity (x.toAdd i))
  map_one' := funext fun _ => (cyclicFourParity).map_zero
  map_mul' x y := funext fun i => (cyclicFourParity).map_add (x.toAdd i) (y.toAdd i)

@[simp] theorem cyclicFourPacketParity_apply {a : ℕ} (x : CyclicFourPower a) (i : Fin a) :
    (cyclicFourPacketParity a x).toAdd i = ZMod.cast (x.toAdd i) := rfl

theorem cyclicFourPacketParity_surjective (a : ℕ) : Function.Surjective (cyclicFourPacketParity a) := by
  intro b
  choose x hx using fun i => ZMod.castHom_surjective (by decide : 2 ∣ 4) (b.toAdd i)
  exact ⟨Multiplicative.ofAdd x, funext hx⟩

/-- The doubled binary coordinates are exactly the elements of the parity kernel. -/
def cyclicFourPacketParityKernel (a : ℕ) :
    Multiplicative (Fin a → ZMod 2) ≃* (cyclicFourPacketParity a).ker where
  toFun b :=
    ⟨Multiplicative.ofAdd (fun i => evenLift (b.toAdd i)),
      by exact funext fun i => parity_evenLift (b.toAdd i)⟩
  invFun x := Multiplicative.ofAdd (fun i => ((x.val.toAdd i).val / 2 : ℕ))
  left_inv b := by exact funext fun i => div_two_evenLift (b.toAdd i)
  right_inv x := by
    apply Subtype.ext
    funext i
    exact evenLift_div_two (x.val.toAdd i) (congrFun x.property i)
  map_mul' b c := by
    exact Subtype.ext (funext fun i => evenLift_add (b.toAdd i) (c.toAdd i))

theorem cyclicFourPacketParityKernel_parity (a : ℕ) (x : CyclicFourPower a) :
    (cyclicFourPacketParityKernel a (cyclicFourPacketParity a x)).val = x ^ 2 := by
  rw [pow_two]
  funext i
  exact evenLift_parity (x.toAdd i)

end Erdos1162
