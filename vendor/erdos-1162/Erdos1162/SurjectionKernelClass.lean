module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Surjections with a common kernel

For groups `J` and `Q`, the surjections `J → Q` are the elements of
`{f : J →* Q // Function.Surjective f}`. The kernel class `𝒞(φ)` of a surjection `φ` is the set
of surjections with the same kernel as `φ`.

* Composing `φ` with the automorphisms of `Q` is a bijection from `Aut(Q)` onto `𝒞(φ)`, so
  `|𝒞(φ)| = |Aut(Q)|`. Two surjections with kernel `N` both factor through isomorphisms
  `J ⧸ N ≃* Q`, and they differ by the automorphism of `Q` that these isomorphisms give.
* If `Q` is finite and every surjection `J → Q` carries a label in a finite set `Λ` such that
  equal labels force equal kernels, then there are finitely many surjections `J → Q`, and at most
  `|Λ| |Aut(Q)|` of them: a surjection is the composite of an automorphism of `Q` with one chosen
  surjection of its label.
-/

@[expose] public section

open Function

universe u v

namespace Erdos1162

variable {J : Type u} {Q : Type v} [Group J] [Group Q]

/-- The kernel class `𝒞(φ)` of a surjection `φ : J → Q`: the surjections `J → Q` with the same
kernel as `φ`. -/
def kernelClass (φ : {f : J →* Q // Surjective f}) : Set {f : J →* Q // Surjective f} :=
  {ψ | ψ.1.ker = φ.1.ker}

/-- A surjection lies in the kernel class of `φ` exactly when its kernel is the kernel of `φ`. -/
@[simp]
theorem mem_kernelClass {φ ψ : {f : J →* Q // Surjective f}} :
    ψ ∈ kernelClass φ ↔ ψ.1.ker = φ.1.ker :=
  Iff.rfl

/-- For a surjection `φ : J → Q`, the map `α ↦ α ∘ φ` is a bijection from the automorphisms of
`Q` onto the kernel class of `φ`. -/
noncomputable def mulAutEquivKernelClass (φ : {f : J →* Q // Surjective f}) :
    MulAut Q ≃ kernelClass φ := by
  refine Equiv.ofBijective
    (fun α => ⟨⟨α.toMonoidHom.comp φ.1, α.surjective.comp φ.2⟩, by
      ext j
      simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, comp_apply,
        MulEquiv.map_eq_one_iff]⟩)
    ⟨fun α β h => ?_, fun ψ => ?_⟩
  · -- Automorphisms that agree after `φ` agree, because `φ` is surjective.
    ext q
    obtain ⟨j, rfl⟩ := φ.2 q
    exact DFunLike.congr_fun (congrArg (fun ψ : kernelClass φ => ψ.1.1) h) j
  · -- `ψ = α ∘ φ` for the automorphism `J ⧸ ker φ ≃* Q ≃* J ⧸ ker ψ` of `Q`.
    obtain ⟨⟨ψ, hψ⟩, hker⟩ := ψ
    let α : MulAut Q :=
      ((QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2).symm.trans
        (QuotientGroup.quotientMulEquivOfEq hker.symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)
    refine ⟨α, Subtype.ext (Subtype.ext (MonoidHom.ext fun j => ?_))⟩
    have hj : (QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2).symm (φ.1 j) =
        (j : J ⧸ φ.1.ker) :=
      (MulEquiv.symm_apply_eq _).mpr rfl
    change QuotientGroup.quotientKerEquivOfSurjective ψ hψ
      (QuotientGroup.quotientMulEquivOfEq hker.symm
        ((QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2).symm (φ.1 j))) = ψ j
    rw [hj]
    rfl

/-- The surjection `mulAutEquivKernelClass φ α` is the composite `α ∘ φ`. -/
@[simp]
theorem mulAutEquivKernelClass_apply (φ : {f : J →* Q // Surjective f}) (α : MulAut Q) :
    (mulAutEquivKernelClass φ α).1.1 = α.toMonoidHom.comp φ.1 :=
  rfl

/-- The kernel class of a surjection `φ : J → Q` has as many elements as `Aut(Q)`, as an equality
of cardinal numbers, with that of `Aut(Q)` lifted to the universe of the kernel class. -/
theorem lift_mk_kernelClass (φ : {f : J →* Q // Surjective f}) :
    Cardinal.mk (kernelClass φ) = Cardinal.lift.{u} (Cardinal.mk (MulAut Q)) :=
  (Cardinal.mk_congr ((mulAutEquivKernelClass φ).symm.trans Equiv.ulift.symm)).trans
    (Cardinal.mk_uLift _)

/-- The kernel class of a surjection `φ : J → Q` has as many elements as `Aut(Q)`:
`|𝒞(φ)| = |Aut(Q)|`, with no finiteness assumption. -/
theorem card_kernelClass (φ : {f : J →* Q // Surjective f}) :
    Nat.card (kernelClass φ) = Nat.card (MulAut Q) :=
  (Nat.card_congr (mulAutEquivKernelClass φ)).symm

/-- If equal labels force equal kernels, then a surjection is determined by its label and by the
automorphism of `Q` that carries one chosen surjection of that label to it. -/
private theorem exists_injective_prod_mulAut {Λ : Type*}
    (label : {f : J →* Q // Surjective f} → Λ)
    (hlabel : ∀ φ ψ, label φ = label ψ → φ.1.ker = ψ.1.ker) :
    ∃ c : {f : J →* Q // Surjective f} → Λ × MulAut Q, Injective c := by
  -- One chosen surjection for each label that occurs.
  let rep (l : Set.range label) : {f : J →* Q // Surjective f} := l.2.choose
  have hmem (φ : {f : J →* Q // Surjective f}) : φ ∈ kernelClass (rep ⟨label φ, φ, rfl⟩) :=
    hlabel φ _ (Exists.choose_spec (⟨φ, rfl⟩ : ∃ ψ, label ψ = label φ)).symm
  let α (φ : {f : J →* Q // Surjective f}) : MulAut Q :=
    (mulAutEquivKernelClass (rep ⟨label φ, φ, rfl⟩)).symm ⟨φ, hmem φ⟩
  have hα (φ : {f : J →* Q // Surjective f}) :
      (α φ).toMonoidHom.comp (rep ⟨label φ, φ, rfl⟩).1 = φ.1 :=
    congrArg (fun ψ : kernelClass _ => ψ.1.1)
      ((mulAutEquivKernelClass (rep ⟨label φ, φ, rfl⟩)).apply_symm_apply ⟨φ, hmem φ⟩)
  refine ⟨fun φ => (label φ, α φ), fun φ ψ h => Subtype.ext ?_⟩
  have hrep : rep ⟨label φ, φ, rfl⟩ = rep ⟨label ψ, ψ, rfl⟩ :=
    congrArg rep (Subtype.ext (congrArg Prod.fst h))
  have hαψ : α φ = α ψ := congrArg Prod.snd h
  calc
    φ.1 = (α φ).toMonoidHom.comp (rep ⟨label φ, φ, rfl⟩).1 := (hα φ).symm
    _ = (α ψ).toMonoidHom.comp (rep ⟨label ψ, ψ, rfl⟩).1 := by rw [hαψ, hrep]
    _ = ψ.1 := hα ψ

/-- Let `Q` be finite, and let every surjection `J → Q` carry a label in a finite set `Λ` such
that surjections with equal labels have equal kernels. Then there are finitely many surjections
`J → Q`. -/
theorem finite_surjective_of_label [Finite Q] {Λ : Type*} [Finite Λ]
    (label : {f : J →* Q // Surjective f} → Λ)
    (hlabel : ∀ φ ψ, label φ = label ψ → φ.1.ker = ψ.1.ker) :
    Finite {f : J →* Q // Surjective f} := by
  obtain ⟨c, hc⟩ := exists_injective_prod_mulAut label hlabel
  exact Finite.of_injective c hc

/-- Let `Q` be finite, and let every surjection `J → Q` carry a label in a finite set `Λ` such
that surjections with equal labels have equal kernels. Then there are at most `|Λ| |Aut(Q)|`
surjections `J → Q`. -/
theorem card_surjective_le_card_mul_card_mulAut [Finite Q] {Λ : Type*} [Finite Λ]
    (label : {f : J →* Q // Surjective f} → Λ)
    (hlabel : ∀ φ ψ, label φ = label ψ → φ.1.ker = ψ.1.ker) :
    Nat.card {f : J →* Q // Surjective f} ≤ Nat.card Λ * Nat.card (MulAut Q) := by
  obtain ⟨c, hc⟩ := exists_injective_prod_mulAut label hlabel
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective c hc

end Erdos1162
