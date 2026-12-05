module

public import Erdos1162.BinaryQuadraticLifts
public import Erdos1162.CyclicFourParitySquare
public import Erdos1162.EvenCriticalKernelChart

/-!
# Binary quotient chart for mixed even critical profiles

For an even profile `p` and `a` cyclic-four blocks, defines `mixedEvenCriticalBinaryQuotient`, which
keeps the original quotient coordinates and the parity of every cyclic-four block, the chart
`mixedEvenCriticalQuotientChart` and the kernel equivalence `mixedEvenCriticalKernelEquiv`. The
quotient is surjective with central kernel, the cyclic-four squares are linear while the others are
the original quadratic forms (`mixedEvenCriticalSquareCoordinate`), and full local projections
(`HasFullMixedEvenCriticalProjections`) give full parity and quadratic projections of the binary
image (`mixedEvenCriticalBinaryImage_full`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {R : ℕ}

abbrev EvenCriticalFreeCoordinates (p : ↥(profileFiber R false)) :=
  ∀ i : EvenFreeBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2

abbrev EvenCriticalQuadraticCoordinates (p : ↥(profileFiber R false)) :=
  ∀ i : EvenQuadraticBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2

/-- Split a binary configuration into its original and cyclic-four coordinates. -/
def mixedEvenCriticalCoordinateSplit (R a : ℕ) :
    (Fin (R+a) → ZMod 2) ≃ₗ[ZMod 2] ((Fin R → ZMod 2) × (Fin a → ZMod 2)) where
  toEquiv := (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin R ⊕ Fin a => ZMod 2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Keep the original quotient coordinates and the parity of every cyclic-four block. -/
noncomputable def mixedEvenCriticalBinaryQuotient (p : ↥(profileFiber R false)) (a : ℕ) :
    ProfileActionProduct p × CyclicFourPower a →* Multiplicative (Fin (R+a) → ZMod 2) :=
  let pack : (Multiplicative (Fin R → ZMod 2) × Multiplicative (Fin a → ZMod 2)) →*
      Multiplicative ((Fin R → ZMod 2) × (Fin a → ZMod 2)) :=
    { toFun := fun z => Multiplicative.ofAdd (z.1.toAdd, z.2.toAdd)
      map_one' := rfl
      map_mul' _ _ := rfl }
  (AddMonoidHom.toMultiplicative (mixedEvenCriticalCoordinateSplit R a).symm.toLinearMap.toAddMonoidHom).comp
    (pack.comp ((evenCriticalBinaryQuotient p).prodMap (cyclicFourPacketParity a)))

theorem mixedEvenCriticalBinaryQuotient_mem_ker (p : ↥(profileFiber R false)) (a : ℕ)
    (g : ProfileActionProduct p × CyclicFourPower a) :
    g ∈ (mixedEvenCriticalBinaryQuotient p a).ker ↔
      g.1 ∈ (evenCriticalBinaryQuotient p).ker ∧ g.2 ∈ (cyclicFourPacketParity a).ker := by
  change (mixedEvenCriticalCoordinateSplit R a).symm
    ((evenCriticalBinaryQuotient p g.1).toAdd, (cyclicFourPacketParity a g.2).toAdd) = 0 ↔ _
  rw [← (mixedEvenCriticalCoordinateSplit R a).symm.map_zero,
    (mixedEvenCriticalCoordinateSplit R a).symm.injective.eq_iff]
  exact Prod.ext_iff

/-- Put cyclic-four parity beside the free coordinates of the original profile. -/
noncomputable def mixedEvenCriticalQuotientChart (p : ↥(profileFiber R false)) (a : ℕ) :
    (Fin (R+a) → ZMod 2) ≃ₗ[ZMod 2]
      ((EvenCriticalFreeCoordinates p × (Fin a → ZMod 2)) × EvenCriticalQuadraticCoordinates p) :=
  ((mixedEvenCriticalCoordinateSplit R a).trans
      ((evenCriticalQuotientChart p).prodCongr (LinearEquiv.refl (ZMod 2) _))).trans
    { toFun x := ((x.1.1, x.2), x.1.2)
      invFun x := ((x.1.1, x.2), x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

@[simp] theorem mixedEvenCriticalQuotientChart_apply_quotient
    (p : ↥(profileFiber R false)) (a : ℕ) (g : ProfileActionProduct p × CyclicFourPower a) :
    mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a g).toAdd =
      (((evenCriticalQuotientChart p (evenCriticalBinaryQuotient p g.1).toAdd).1,
        (cyclicFourPacketParity a g.2).toAdd),
        (evenCriticalQuotientChart p (evenCriticalBinaryQuotient p g.1).toAdd).2) := by
  let x := ((evenCriticalBinaryQuotient p g.1).toAdd, (cyclicFourPacketParity a g.2).toAdd)
  exact congrArg (fun z => (((evenCriticalQuotientChart p z.1).1, z.2),
    (evenCriticalQuotientChart p z.1).2))
    ((mixedEvenCriticalCoordinateSplit R a).apply_symm_apply x)

/-- The mixed kernel records the even lifts and the critical flips separately. -/
noncomputable def mixedEvenCriticalKernelEquiv (p : ↥(profileFiber R false)) (a : ℕ) :
    Multiplicative (Fin a ⊕ EvenQuadraticBlock p → ZMod 2) ≃*
      (mixedEvenCriticalBinaryQuotient p a).ker where
  toFun b :=
    let u := evenCriticalKernelEquiv p (Multiplicative.ofAdd (fun i => b.toAdd (.inr i)))
    let v := cyclicFourPacketParityKernel a (Multiplicative.ofAdd (fun i => b.toAdd (.inl i)))
    ⟨(u.val, v.val), (mixedEvenCriticalBinaryQuotient_mem_ker p a _).mpr ⟨u.property, v.property⟩⟩
  invFun z :=
    let h := (mixedEvenCriticalBinaryQuotient_mem_ker p a z.val).mp z.property
    Multiplicative.ofAdd (Sum.elim ((cyclicFourPacketParityKernel a).symm ⟨z.val.2, h.2⟩).toAdd
      ((evenCriticalKernelEquiv p).symm ⟨z.val.1, h.1⟩).toAdd)
  left_inv b := by
    apply Multiplicative.toAdd.injective
    funext i
    cases i with
    | inl i =>
      change ((cyclicFourPacketParityKernel a).symm
        (cyclicFourPacketParityKernel a (Multiplicative.ofAdd (fun j => b.toAdd (.inl j))))).toAdd i = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    | inr i =>
      change ((evenCriticalKernelEquiv p).symm
        (evenCriticalKernelEquiv p (Multiplicative.ofAdd (fun j => b.toAdd (.inr j))))).toAdd i = _
      rw [MulEquiv.symm_apply_apply]
      rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (evenCriticalKernelEquiv p ((evenCriticalKernelEquiv p).symm
        ⟨z.val.1, ((mixedEvenCriticalBinaryQuotient_mem_ker p a z.val).mp z.property).1⟩)).val = _
      rw [MulEquiv.apply_symm_apply]
    · change (cyclicFourPacketParityKernel a ((cyclicFourPacketParityKernel a).symm
        ⟨z.val.2, ((mixedEvenCriticalBinaryQuotient_mem_ker p a z.val).mp z.property).2⟩)).val = _
      rw [MulEquiv.apply_symm_apply]
  map_mul' b c := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((evenCriticalKernelEquiv p).map_mul
        (Multiplicative.ofAdd (fun i => b.toAdd (.inr i)))
        (Multiplicative.ofAdd (fun i => c.toAdd (.inr i))))
    · exact congrArg Subtype.val ((cyclicFourPacketParityKernel a).map_mul
        (Multiplicative.ofAdd (fun i => b.toAdd (.inl i)))
        (Multiplicative.ofAdd (fun i => c.toAdd (.inl i))))

/-- The cyclic-four squares are linear, and the other squares are the original quadratic forms. -/
theorem mixedEvenCriticalSquareCoordinate (p : ↥(profileFiber R false)) (a : ℕ)
    (g : ProfileActionProduct p × CyclicFourPower a) :
    binaryQuadraticSquareCoordinate (mixedEvenCriticalBinaryQuotient p a)
      (mixedEvenCriticalKernelEquiv p a) g =
      Sum.elim (fun i => (mixedEvenCriticalQuotientChart p a
        (mixedEvenCriticalBinaryQuotient p a g).toAdd).1.2 i)
        (fun i => evenCriticalQuadratics p i ((mixedEvenCriticalQuotientChart p a
          (mixedEvenCriticalBinaryQuotient p a g).toAdd).2 i)) := by
  apply Multiplicative.ofAdd.injective
  apply (mixedEvenCriticalKernelEquiv p a).injective
  change mixedEvenCriticalKernelEquiv p a ((mixedEvenCriticalKernelEquiv p a).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [mixedEvenCriticalQuotientChart_apply_quotient]
  apply Prod.ext
  · exact (evenCriticalKernelEquiv_square p g.1).symm
  · exact (cyclicFourPacketParityKernel_parity a g.2).symm

theorem mixedEvenCriticalBinaryQuotient_surjective (p : ↥(profileFiber R false)) (a : ℕ) :
    Function.Surjective (mixedEvenCriticalBinaryQuotient p a) := by
  have h : Function.Surjective (evenCriticalBinaryQuotient p) := by
    intro b
    choose g hg using fun i : ProfileBlock false p.val =>
      (profileBlock i.1).quotient_surjective ((configurationQuotientEquiv p b) i)
    refine ⟨g, ?_⟩
    have he : profileProductQuotient p g = configurationQuotientEquiv p b := funext hg
    change (configurationQuotientEquiv p).symm (profileProductQuotient p g) = b
    rw [he, MulEquiv.symm_apply_apply]
  intro b
  let u := mixedEvenCriticalCoordinateSplit R a b.toAdd
  obtain ⟨g, hg⟩ := h (Multiplicative.ofAdd u.1)
  obtain ⟨v, hv⟩ := cyclicFourPacketParity_surjective a (Multiplicative.ofAdd u.2)
  refine ⟨(g,v), ?_⟩
  change Multiplicative.ofAdd ((mixedEvenCriticalCoordinateSplit R a).symm
    ((evenCriticalBinaryQuotient p g).toAdd, (cyclicFourPacketParity a v).toAdd)) = b
  rw [hg, hv]
  exact congrArg Multiplicative.ofAdd
    ((mixedEvenCriticalCoordinateSplit R a).symm_apply_apply b.toAdd)

private theorem evenCriticalLocalKernel_central (j : Fin 6) (h4 : j ≠ 4) :
    (profileBlock j).quotient.ker ≤ Subgroup.center (profileBlock j).group := by
  intro g hg
  by_cases h : j = 0 ∨ j = 3
  · rcases h with h | h
    · subst j
      exact dihedralBlockQuotient_ker_central hg
    · subst j
      exact extraspecialBlockQuotient_ker_central hg
  · rw [even_profile_block_kernel_eq_one j h h4 g hg]
    exact Subgroup.one_mem _

theorem mixedEvenCriticalBinaryQuotient_ker_central (p : ↥(profileFiber R false)) (a : ℕ) :
    (mixedEvenCriticalBinaryQuotient p a).ker ≤ Subgroup.center
      (ProfileActionProduct p × CyclicFourPower a) := by
  intro g hg
  have h := (mixedEvenCriticalBinaryQuotient_mem_ker p a g).mp hg
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Prod.ext
  · funext i
    have hi := (evenCriticalBinaryQuotient_mem_ker p g.1).mp h.1 i
    exact Subgroup.mem_center_iff.mp (evenCriticalLocalKernel_central i.1
      (evenProfileBlock_ne_four p i) hi) (x.1 i)
  · exact mul_comm x.2 g.2

/-- Every actual local action group appears as a full projection. -/
def HasFullMixedEvenCriticalProjections (p : ↥(profileFiber R false)) (a : ℕ)
    (J : Subgroup (ProfileActionProduct p × CyclicFourPower a)) : Prop :=
  (∀ i : ProfileBlock false p.val, Function.Surjective (fun x : J => x.val.1 i)) ∧
  (∀ i : Fin a, Function.Surjective (fun x : J => x.val.2.toAdd i))

/-- Full local actions give full parity and quadratic projections of the same binary image. -/
theorem mixedEvenCriticalBinaryImage_full (p : ↥(profileFiber R false)) (a : ℕ)
    (J : Subgroup (ProfileActionProduct p × CyclicFourPower a))
    (hJ : HasFullMixedEvenCriticalProjections p a J)
    (U : Submodule (ZMod 2) (Fin (R+a) → ZMod 2))
    (hU : J.map (mixedEvenCriticalBinaryQuotient p a) = U.toAddSubgroup.toSubgroup) :
    (∀ i : Fin a, Function.Surjective (fun u : U => (mixedEvenCriticalQuotientChart p a u.val).1.2 i)) ∧
    (∀ i : EvenQuadraticBlock p,
      Function.Surjective (fun u : U => (mixedEvenCriticalQuotientChart p a u.val).2 i)) := by
  let code (x : J) : U := ⟨(mixedEvenCriticalBinaryQuotient p a x.val).toAdd, by
    change mixedEvenCriticalBinaryQuotient p a x.val ∈ U.toAddSubgroup.toSubgroup
    rw [← hU]
    exact Subgroup.mem_map_of_mem _ x.property⟩
  constructor
  · intro i v
    obtain ⟨g, hg⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) v
    obtain ⟨x, hx⟩ := hJ.2 i g
    refine ⟨code x, ?_⟩
    change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).1.2 i = v
    rw [mixedEvenCriticalQuotientChart_apply_quotient]
    change (cyclicFourPacketParity a x.val.2).toAdd i = v
    change x.val.2.toAdd i = g at hx
    rw [cyclicFourPacketParity_apply, hx]
    exact hg
  · intro i v
    obtain ⟨g, hg⟩ := (profileBlock i.val.1).quotient_surjective (Multiplicative.ofAdd v)
    obtain ⟨x, hx⟩ := hJ.1 i.val g
    refine ⟨code x, ?_⟩
    change (mixedEvenCriticalQuotientChart p a (mixedEvenCriticalBinaryQuotient p a x.val).toAdd).2 i = v
    rw [mixedEvenCriticalQuotientChart_apply_quotient, evenCriticalQuotientChart_snd_apply]
    change configurationProjection p i.val (evenCriticalBinaryQuotient p x.val.1).toAdd = v
    change x.val.1 i.val = g at hx
    rw [evenCriticalBinaryQuotient_coordinate, hx, hg]
    rfl

end Erdos1162
