module

public import Erdos1162.QuartetPairing
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RepresentationTheory.Basic

/-!
# Pairing representation on the quartet translation plane

`QuartetBinaryPlane` is `F₂²`, the binary translation coordinates of a quartet. Conjugation by `S₄`
on the Klein block has kernel the Klein block (`quartetKleinConjugation_ker`), so it factors through
`S₃` as the faithful representation `quartetPairingRepresentation`. For a primitive group on four
points, `quartetPairingKernelBinaryEquiv_conj` shows that the binary chart of the pairing kernel
intertwines conjugation with this representation.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- The two binary translation coordinates of a quartet. -/
abbrev QuartetBinaryPlane := Fin 2 → ZMod 2

instance kleinBlock_normal : kleinBlock.Normal :=
  Subgroup.normalizer_eq_top_iff.mp normalizer_kleinBlock

/-- Conjugation on the actual Klein block, transported to its binary plane. -/
noncomputable def quartetKleinConjugation :
    Perm (Fin 4) →* (QuartetBinaryPlane ≃ₗ[ZMod 2] QuartetBinaryPlane) where
  toFun g :=
    let e : QuartetBinaryPlane ≃+ QuartetBinaryPlane := AddEquiv.toMultiplicative.symm
      (MulAut.congr kleinBlockBinaryEquiv (MulAut.conjNormal g))
    e.toLinearEquiv (ZMod.map_smul e)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change (kleinBlockBinaryEquiv (MulAut.conjNormal 1 (kleinBlockBinaryEquiv.symm
      (Multiplicative.ofAdd v)))).toAdd = v
    rw [map_one]
    exact congrArg Multiplicative.toAdd (kleinBlockBinaryEquiv.apply_symm_apply _)
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    change (kleinBlockBinaryEquiv (MulAut.conjNormal (g*h) (kleinBlockBinaryEquiv.symm
      (Multiplicative.ofAdd v)))).toAdd =
        (kleinBlockBinaryEquiv (MulAut.conjNormal g (kleinBlockBinaryEquiv.symm
          (kleinBlockBinaryEquiv (MulAut.conjNormal h (kleinBlockBinaryEquiv.symm
            (Multiplicative.ofAdd v))))))).toAdd
    rw [map_mul, MulEquiv.symm_apply_apply]
    rfl

@[simp] theorem quartetKleinConjugation_apply (g : Perm (Fin 4)) (k : kleinBlock) :
    quartetKleinConjugation g (kleinBlockBinaryEquiv k).toAdd =
      (kleinBlockBinaryEquiv (MulAut.conjNormal g k)).toAdd := by
  change (kleinBlockBinaryEquiv (MulAut.conjNormal g
    (kleinBlockBinaryEquiv.symm (kleinBlockBinaryEquiv k)))).toAdd = _
  rw [MulEquiv.symm_apply_apply]

private theorem quartetKleinBlock_mul_comm (a b : kleinBlock) : a*b=b*a := by
  apply kleinBlockBinaryEquiv.injective
  rw [map_mul, map_mul, mul_comm]

/-- On the original quartet the only permutations centralizing the translations
are the translations themselves. -/
theorem quartetKleinConjugation_ker : quartetKleinConjugation.ker = kleinBlock := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hcomm (k : kleinBlock) : g*k.val = k.val*g := by
      have hh : MulAut.conjNormal g k = k := by
        apply kleinBlockBinaryEquiv.injective
        apply Multiplicative.toAdd.injective
        rw [← quartetKleinConjugation_apply, hg]
        rfl
      have hs := congrArg Subtype.val hh
      change g*k.val*g⁻¹ = k.val at hs
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (·*g) hs
    obtain ⟨a,ha⟩ := kleinBlock_transitive 0 (g 0)
    suffices g = a.val by exact this.symm ▸ a.property
    apply Equiv.ext
    intro x
    obtain ⟨k,hk⟩ := kleinBlock_transitive 0 x
    have hab := congrArg Subtype.val (quartetKleinBlock_mul_comm k a)
    calc
      g x = g (k.val 0) := congrArg g hk.symm
      _ = k.val (g 0) := congrArg (fun p : Perm (Fin 4) => p 0) (hcomm k)
      _ = k.val (a.val 0) := congrArg k.val ha.symm
      _ = a.val (k.val 0) := congrArg (fun p : Perm (Fin 4) => p 0) hab
      _ = a.val x := congrArg a.val hk
  · intro hg
    apply LinearEquiv.ext
    intro v
    obtain ⟨k,hk⟩ := kleinBlockBinaryEquiv.surjective (Multiplicative.ofAdd v)
    have hv : (kleinBlockBinaryEquiv k).toAdd = v := congrArg Multiplicative.toAdd hk
    rw [← hv, quartetKleinConjugation_apply]
    have hc : MulAut.conjNormal g k = k := by
      apply Subtype.ext
      change g*k.val*g⁻¹ = k.val
      have hh := congrArg Subtype.val (quartetKleinBlock_mul_comm (⟨g,hg⟩ : kleinBlock) k)
      change g*k.val = k.val*g at hh
      rw [hh, mul_assoc, mul_inv_cancel, mul_one]
    rw [hc]
    rfl

theorem quartetPairingOnFour_ker_conjugation : quartetPairingOnFour.ker = quartetKleinConjugation.ker :=
  quartetPairingOnFour_ker.trans quartetKleinConjugation_ker.symm

/-- The faithful linear action of the pairing quotient on the translation plane. -/
noncomputable def quartetPairingLinearAction :
    Perm (Fin 3) →* (QuartetBinaryPlane ≃ₗ[ZMod 2] QuartetBinaryPlane) :=
  (QuotientGroup.lift quartetPairingOnFour.ker quartetKleinConjugation
    (le_of_eq quartetPairingOnFour_ker_conjugation)).comp
      (QuotientGroup.quotientKerEquivOfSurjective quartetPairingOnFour
        quartetPairingOnFour_surjective).symm.toMonoidHom

@[simp] theorem quartetPairingLinearAction_pairing (g : Perm (Fin 4)) :
    quartetPairingLinearAction (quartetPairingOnFour g) = quartetKleinConjugation g := by
  let e := QuotientGroup.quotientKerEquivOfSurjective quartetPairingOnFour
    quartetPairingOnFour_surjective
  have h : e.symm (quartetPairingOnFour g) = (g : (Perm (Fin 4)) ⧸ quartetPairingOnFour.ker) := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  change (QuotientGroup.lift _ quartetKleinConjugation (le_of_eq quartetPairingOnFour_ker_conjugation))
      (e.symm (quartetPairingOnFour g)) = _
  rw [h]
  rfl

theorem quartetPairingLinearAction_injective : Function.Injective quartetPairingLinearAction := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨r,rfl⟩ := quartetPairingOnFour_surjective g
  rw [quartetPairingLinearAction_pairing] at hg
  have hr : r ∈ quartetKleinConjugation.ker := MonoidHom.mem_ker.mpr hg
  rwa [quartetKleinConjugation_ker, ← quartetPairingOnFour_ker] at hr

/-- The pairing quotient acts on the binary plane by its literal conjugation. -/
noncomputable def quartetPairingRepresentation :
    Representation (ZMod 2) (Perm (Fin 3)) QuartetBinaryPlane :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp quartetPairingLinearAction

theorem quartetPairingRepresentation_injective : Function.Injective quartetPairingRepresentation :=
  LinearEquiv.toLinearMap_injective.comp quartetPairingLinearAction_injective

@[simp] theorem quartetPairingRepresentation_pairing (g : Perm (Fin 4)) (v : QuartetBinaryPlane) :
    quartetPairingRepresentation (quartetPairingOnFour g) v = quartetKleinConjugation g v :=
  congrArg (fun e : QuartetBinaryPlane ≃ₗ[ZMod 2] QuartetBinaryPlane => e v)
    (quartetPairingLinearAction_pairing g)

/-- The binary chart for the actual primitive component intertwines its conjugation
with the pairing quotient, on the original kernel. -/
theorem quartetPairingKernelBinaryEquiv_conj {X : Type} [Finite X] (D : Subgroup (Perm X))
    [MulAction.IsPreprimitive D X] (hsize : Nat.card X = 4) (g : D)
    (k : (quartetPairing D hsize).rangeRestrict.ker) :
    (quartetPairingKernelBinaryEquiv D hsize (MulAut.conjNormal g k)).toAdd =
      quartetPairingRepresentation (quartetPairing D hsize g)
        (quartetPairingKernelBinaryEquiv D hsize k).toAdd := by
  have hk : quartetKernelToKlein D hsize (MulAut.conjNormal g k) =
      MulAut.conjNormal (quartetRelabel D hsize g) (quartetKernelToKlein D hsize k) := by
    apply Subtype.ext
    change quartetRelabel D hsize (g*k.val*g⁻¹) =
      quartetRelabel D hsize g * quartetRelabel D hsize k.val * (quartetRelabel D hsize g)⁻¹
    rw [map_mul, map_mul, map_inv]
  change (kleinBlockBinaryEquiv (quartetKernelToKlein D hsize (MulAut.conjNormal g k))).toAdd =
    quartetPairingRepresentation (quartetPairingOnFour (quartetRelabel D hsize g))
      (kleinBlockBinaryEquiv (quartetKernelToKlein D hsize k)).toAdd
  rw [quartetPairingRepresentation_pairing, quartetKleinConjugation_apply, hk]

/-- info: 'Erdos1162.quartetPairingKernelBinaryEquiv_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartetPairingKernelBinaryEquiv_conj

end Erdos1162
