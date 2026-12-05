module

public import Erdos1162.EvenCriticalQuotientChart
public import Erdos1162.ProfileQuadraticFactors
public import Erdos1162.QuadraticRelationIncidence

/-!
# Kernel chart of even critical profile products

For an even profile `p` of rank `R`, `evenCriticalBinaryQuotient p` maps the action product onto
`(ℤ/2)^R` with the same kernel as the profile product quotient. This kernel has one binary
coordinate per dihedral or eight-point block, and the square of each element has coordinates given
by the local quadratic forms evaluated on its quotient image (`evenCriticalKernelEquiv_square`). The
binary image of a subgroup with full local projections surjects onto every quadratic quotient block,
and the forms have pullback multiplicity at most `2^16` (`evenCriticalQuadratics_fibre_bound`).
-/

@[expose] public section

namespace Erdos1162

variable {R : ℕ}

/-- The original block quotient in the native binary configuration coordinates. -/
noncomputable def evenCriticalBinaryQuotient (p : ↥(profileFiber R false)) :
    ProfileActionProduct p →* Multiplicative (Fin R → ZMod 2) :=
  (configurationQuotientEquiv p).symm.toMonoidHom.comp (profileProductQuotient p)

theorem evenCriticalBinaryQuotient_coordinate (p : ↥(profileFiber R false))
    (g : ProfileActionProduct p) (i : ProfileBlock false p.val) :
    configurationProjection p i ((evenCriticalBinaryQuotient p) g).toAdd =
      (((profileBlock i.1).quotient) (g i)).toAdd :=
  congrArg (fun x => (x i).toAdd)
    ((configurationQuotientEquiv p).apply_symm_apply (profileProductQuotient p g))

theorem evenCriticalBinaryQuotient_mem_ker (p : ↥(profileFiber R false))
    (g : ProfileActionProduct p) : g ∈ (evenCriticalBinaryQuotient p).ker ↔
      ∀ i, g i ∈ (profileBlock i.1).quotient.ker := by
  change (configurationQuotientEquiv p).symm (profileProductQuotient p g) = 1 ↔
    ∀ i, (profileBlock i.1).quotient (g i) = 1
  rw [← (configurationQuotientEquiv p).symm.map_one, (configurationQuotientEquiv p).symm.injective.eq_iff]
  exact funext_iff

theorem evenCriticalBinaryQuotient_ker (p : ↥(profileFiber R false)) :
    (evenCriticalBinaryQuotient p).ker = (profileProductQuotient p).ker :=
  Subgroup.ext fun g => (evenCriticalBinaryQuotient_mem_ker p g).trans funext_iff.symm

theorem evenCriticalBinaryQuotient_square_mem (p : ↥(profileFiber R false))
    (g : ProfileActionProduct p) : g^2 ∈ (evenCriticalBinaryQuotient p).ker := by
  rw [MonoidHom.mem_ker, map_pow, pow_two]
  apply Multiplicative.toAdd.injective
  change (((evenCriticalBinaryQuotient p) g).toAdd + ((evenCriticalBinaryQuotient p) g).toAdd) = 0
  exact ZModModule.add_self _

/-- An element of the action product determined by the independent flips. -/
noncomputable def evenCriticalKernelElement (p : ↥(profileFiber R false))
    (b : EvenQuadraticBlock p → ZMod 2) : ProfileActionProduct p :=
  fun i => if h : i.1 = 0 ∨ i.1 = 3 then
    ((profileQuadraticFactor i.1 h).kernelEquiv (Multiplicative.ofAdd (b ⟨i,h⟩))).val else 1

theorem evenCriticalKernelElement_mem (p : ↥(profileFiber R false))
    (b : EvenQuadraticBlock p → ZMod 2) :
    evenCriticalKernelElement p b ∈ (evenCriticalBinaryQuotient p).ker := by
  rw [evenCriticalBinaryQuotient_mem_ker]
  intro i
  by_cases hi : i.1 = 0 ∨ i.1 = 3
  · rw [evenCriticalKernelElement, dite_eq_left hi]
    exact Subtype.property _
  · rw [evenCriticalKernelElement, dite_eq_right hi]
    exact Subgroup.one_mem _

/-- The product kernel has one binary coordinate for each nontrivial local flip. -/
noncomputable def evenCriticalKernelEquiv (p : ↥(profileFiber R false)) :
    Multiplicative (EvenQuadraticBlock p → ZMod 2) ≃* (evenCriticalBinaryQuotient p).ker := by
  let f : Multiplicative (EvenQuadraticBlock p → ZMod 2) →* (evenCriticalBinaryQuotient p).ker :=
    { toFun := fun b => ⟨evenCriticalKernelElement p b.toAdd, evenCriticalKernelElement_mem p b.toAdd⟩
      map_one' := by
        apply Subtype.ext
        funext i
        change evenCriticalKernelElement p 0 i = 1
        by_cases hi : i.1 = 0 ∨ i.1 = 3
        · rw [evenCriticalKernelElement, dite_eq_left hi]
          exact congrArg Subtype.val ((profileQuadraticFactor i.1 hi).kernelEquiv.map_one)
        · rw [evenCriticalKernelElement, dite_eq_right hi]
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext i
        change evenCriticalKernelElement p (x.toAdd+y.toAdd) i =
          evenCriticalKernelElement p x.toAdd i * evenCriticalKernelElement p y.toAdd i
        by_cases hi : i.1 = 0 ∨ i.1 = 3
        · simp only [evenCriticalKernelElement, dite_eq_left hi]
          exact congrArg Subtype.val ((profileQuadraticFactor i.1 hi).kernelEquiv.map_mul
            (Multiplicative.ofAdd (x.toAdd ⟨i,hi⟩)) (Multiplicative.ofAdd (y.toAdd ⟨i,hi⟩)))
        · simp [evenCriticalKernelElement, hi] }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    apply Multiplicative.toAdd.injective
    funext i
    have he := congrFun (congrArg Subtype.val h) i.val
    change evenCriticalKernelElement p x.toAdd i.val = evenCriticalKernelElement p y.toAdd i.val at he
    simp only [evenCriticalKernelElement, dite_eq_left i.property] at he
    apply Multiplicative.ofAdd.injective
    exact (profileQuadraticFactor i.val.1 i.property).kernelEquiv.injective (Subtype.ext he)
  · intro g
    let z (i : EvenQuadraticBlock p) : (profileBlock i.val.1).quotient.ker :=
      ⟨g.val i.val, (evenCriticalBinaryQuotient_mem_ker p g.val).mp g.property i.val⟩
    let x (i : EvenQuadraticBlock p) :=
      ((profileQuadraticFactor i.val.1 i.property).kernelEquiv.symm (z i)).toAdd
    refine ⟨Multiplicative.ofAdd x, Subtype.ext ?_⟩
    funext i
    change evenCriticalKernelElement p x i = g.val i
    by_cases hi : i.1 = 0 ∨ i.1 = 3
    · rw [evenCriticalKernelElement, dite_eq_left hi]
      exact congrArg Subtype.val ((profileQuadraticFactor i.1 hi).kernelEquiv.apply_symm_apply (z ⟨i,hi⟩))
    · rw [evenCriticalKernelElement, dite_eq_right hi]
      exact (even_profile_block_kernel_eq_one i.1 hi (evenProfileBlock_ne_four p i)
        (g.val i) ((evenCriticalBinaryQuotient_mem_ker p g.val).mp g.property i)).symm

@[simp] theorem evenCriticalKernelEquiv_val (p : ↥(profileFiber R false))
    (b : Multiplicative (EvenQuadraticBlock p → ZMod 2)) :
    (evenCriticalKernelEquiv p b).val = evenCriticalKernelElement p b.toAdd := rfl

/-- The joint forms on the original projections of the native quotient. -/
noncomputable def evenCriticalQuadratics (p : ↥(profileFiber R false))
    (i : EvenQuadraticBlock p) : QuadraticForm (ZMod 2) (Fin (profileOrbitRank i.val.1) → ZMod 2) :=
  (profileQuadraticFactor i.val.1 i.property).quadratic

/-- Squaring in the original action product is precisely the simultaneous
quadratic value followed by the literal product-kernel chart. -/
theorem evenCriticalKernelEquiv_square (p : ↥(profileFiber R false)) (g : ProfileActionProduct p) :
    (evenCriticalKernelEquiv p (Multiplicative.ofAdd (fun i => evenCriticalQuadratics p i
      ((evenCriticalQuotientChart p ((evenCriticalBinaryQuotient p) g).toAdd).2 i)))).val = g^2 := by
  rw [evenCriticalKernelEquiv_val]
  funext i
  by_cases hi : i.1 = 0 ∨ i.1 = 3
  · simp only [evenCriticalKernelElement, dite_eq_left hi, toAdd_ofAdd,
      ProfileQuadraticFactor.kernelEquiv_apply, evenCriticalQuotientChart_snd_apply]
    change (profileQuadraticFactor i.1 hi).flip.val ^
      ((profileQuadraticFactor i.1 hi).quadratic
        (configurationProjection p i ((evenCriticalBinaryQuotient p) g).toAdd)).val = (g i)^2
    rw [evenCriticalBinaryQuotient_coordinate]
    exact ((profileQuadraticFactor i.1 hi).square (g i)).symm
  · simp only [evenCriticalKernelElement, dite_eq_right hi]
    exact (even_profile_block_kernel_eq_one i.1 hi (evenProfileBlock_ne_four p i) ((g^2) i)
      ((evenCriticalBinaryQuotient_mem_ker p (g^2)).mp (evenCriticalBinaryQuotient_square_mem p g) i)).symm

/-- A full literal subgroup projects onto every quadratic quotient block. -/
theorem evenCriticalBinaryImage_full (p : ↥(profileFiber R false))
    (J : Subgroup (ProfileActionProduct p)) (hJ : HasFullProfileProductProjections p J)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2))
    (hU : J.map (evenCriticalBinaryQuotient p) = U.toAddSubgroup.toSubgroup)
    (i : EvenQuadraticBlock p) : Function.Surjective (fun u : U => (evenCriticalQuotientChart p u.val).2 i) := by
  intro v
  obtain ⟨g,hg⟩ := (profileBlock i.val.1).quotient_surjective (Multiplicative.ofAdd v)
  obtain ⟨x,hx⟩ := hJ i.val g
  have hm : ((evenCriticalBinaryQuotient p) x.val).toAdd ∈ U := by
    change (evenCriticalBinaryQuotient p) x.val ∈ U.toAddSubgroup.toSubgroup
    rw [← hU]
    exact Subgroup.mem_map_of_mem _ x.property
  refine ⟨⟨_,hm⟩, ?_⟩
  change (evenCriticalQuotientChart p ((evenCriticalBinaryQuotient p) x.val).toAdd).2 i = v
  rw [evenCriticalQuotientChart_snd_apply]
  change x.val i.val = g at hx
  change configurationProjection p i.val ((evenCriticalBinaryQuotient p) x.val).toAdd = v
  rw [evenCriticalBinaryQuotient_coordinate, hx, hg]
  rfl

/-- The local fibre budget is uniform over every actual quadratic block. -/
theorem evenCriticalQuadratics_fibre_bound (p : ↥(profileFiber R false)) (k : ℕ) :
    PullbackMultiplicityAtMost (evenCriticalQuadratics p) (2^16) (Fin k → ZMod 2) := by
  intro i q
  exact (profileQuadraticFactor i.val.1 i.property).card_surjective_pullback_le k q

end Erdos1162
