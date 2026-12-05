module

public import Erdos1162.RepeatedTriplePacket
public import Erdos1162.QuartetTernaryChart

/-!
# The ternary kernel of the triple sign map

`tripleSignScalar` sends a binary sign to `±1` in `ℤ/3` injectively, matching `quartetTernaryScalar`
on the signs `ℤˣ`. The kernel of the triple sign map on `S_b × S_3^t` is isomorphic to `(ℤ/3)^t`
(`ternaryTripleKernelEquiv`), and conjugation acts on each coordinate as multiplication by the sign
scalar of that triple (`ternaryTripleKernelEquiv_conj`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- A binary sign acts on a ternary coordinate by multiplication by one or minus one. -/
def tripleSignScalar (v : Multiplicative (Fin 1 → ZMod 2)) : ZMod 3 :=
  if v = 1 then 1 else -1

theorem tripleSignScalar_eq_one_or_neg_one (v : Multiplicative (Fin 1 → ZMod 2)) :
    tripleSignScalar v = 1 ∨ tripleSignScalar v = -1 := by
  by_cases h : v = 1 <;> simp [tripleSignScalar, h]

private theorem signBit_eq_one (u : ℤˣ) : signBit u = 1 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem tripleSignScalar_signBit (u : ℤˣ) :
    tripleSignScalar (signBit u) = (quartetTernaryScalar u).val := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem tripleSignScalar_injective : Function.Injective tripleSignScalar := by
  intro v w h
  obtain ⟨g, rfl⟩ := symmetricBlockSign_surjective 3 v
  obtain ⟨k, rfl⟩ := symmetricBlockSign_surjective 3 w
  change tripleSignScalar (signBit (Perm.sign g.val)) =
    tripleSignScalar (signBit (Perm.sign k.val)) at h
  change signBit (Perm.sign g.val) = signBit (Perm.sign k.val)
  rcases Int.units_eq_one_or (Perm.sign g.val) with hg | hg <;>
    rcases Int.units_eq_one_or (Perm.sign k.val) with hk | hk <;> rw [hg, hk] at h ⊢
  · exact False.elim ((by decide : tripleSignScalar (signBit 1) ≠ tripleSignScalar (signBit (-1))) h)
  · exact False.elim ((by decide : tripleSignScalar (signBit (-1)) ≠ tripleSignScalar (signBit 1)) h)

private theorem tripleKernel_eq_signKernel :
    (symmetricBlockSign 3).ker = (Perm.sign.comp (symmetricBlock 3).subtype).ker := by
  ext g
  exact signBit_eq_one (Perm.sign g.val)

private theorem three_dvd_card_symmetricBlock_three : 3 ∣ Nat.card (symmetricBlock 3) := by
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]
  decide

private noncomputable def localTripleKernel :
    (symmetricBlockSign 3).ker ≃* Multiplicative (ZMod 3) :=
  (MulEquiv.subgroupCongr tripleKernel_eq_signKernel).trans
    (quartetTernaryKernelEquiv (symmetricBlock 3) three_dvd_card_symmetricBlock_three)

private theorem localTripleKernel_conj (g : symmetricBlock 3)
    (k : (symmetricBlockSign 3).ker) :
    (localTripleKernel (MulAut.conjNormal g k)).toAdd =
      tripleSignScalar (symmetricBlockSign 3 g) * (localTripleKernel k).toAdd := by
  let e := MulEquiv.subgroupCongr tripleKernel_eq_signKernel
  have he : e (MulAut.conjNormal g k) = MulAut.conjNormal g (e k) := Subtype.ext rfl
  simp only [localTripleKernel, MulEquiv.trans_apply]
  change (quartetTernaryKernelEquiv _ _ (e (MulAut.conjNormal g k))).toAdd =
    tripleSignScalar (signBit (Perm.sign g.val)) * (quartetTernaryKernelEquiv _ _ (e k)).toAdd
  rw [he, quartetTernaryKernelEquiv_conj, quartetTernaryRepresentation_apply,
    tripleSignScalar_signBit]

private def tripleKernelCoord {b t : ℕ} (g : (tripleSignMap b t).ker) (i : Fin t) :
    (symmetricBlockSign 3).ker :=
  ⟨g.val.2 i, congrFun (congrArg Prod.snd (MonoidHom.mem_ker.mp g.property)) i⟩

/-- The kernel of the actual triple sign map is a product of ternary lines. -/
noncomputable def ternaryTripleKernelEquiv (b t : ℕ) :
    (tripleSignMap b t).ker ≃* Multiplicative (Fin t → ZMod 3) where
  toFun g := Multiplicative.ofAdd (fun i => (localTripleKernel (tripleKernelCoord g i)).toAdd)
  invFun v :=
    let x (i : Fin t) := localTripleKernel.symm (Multiplicative.ofAdd (v.toAdd i))
    ⟨(1, fun i => (x i).val), Prod.ext rfl (funext fun i => (x i).property)⟩
  left_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg Prod.fst (MonoidHom.mem_ker.mp g.property)).symm
    · funext i
      change (localTripleKernel.symm (localTripleKernel (tripleKernelCoord g i))).val = _
      rw [MulEquiv.symm_apply_apply]
      rfl
  right_inv v := by
    apply Multiplicative.toAdd.injective
    funext i
    change (localTripleKernel (localTripleKernel.symm (Multiplicative.ofAdd (v.toAdd i)))).toAdd = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  map_mul' g k := by
    apply Multiplicative.toAdd.injective
    funext i
    change (localTripleKernel (tripleKernelCoord g i * tripleKernelCoord k i)).toAdd = _
    rw [map_mul]
    rfl

/-- Conjugation on the literal triple kernel is coordinatewise sign multiplication. -/
theorem ternaryTripleKernelEquiv_conj {b t : ℕ} (g : SymmetricTripleProduct b t)
    (k : (tripleSignMap b t).ker) (i : Fin t) :
    (ternaryTripleKernelEquiv b t (MulAut.conjNormal g k)).toAdd i =
      tripleSignScalar ((tripleSignMap b t g).2 i) * (ternaryTripleKernelEquiv b t k).toAdd i :=
  localTripleKernel_conj (g.2 i) (tripleKernelCoord k i)

end Erdos1162
