module

public import Erdos1162.BinaryFixedImageKernelLifts
public import Erdos1162.QuadraticRelationIncidence
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Counting full noncanonical subgroups by quadratic incidences

For a homomorphism `f` to a binary vector group with binary kernel coordinates, records squares as
vectors, subgroup intersections with the kernel as subspaces, and linear functionals in dot-product
coordinates. Identify the target with `W × ∏ i, V i` and assume the kernel coordinates of each
square are the values of quadratic forms on the corresponding `V i` components of the image. The
weighted incidence sum bounds the number of subgroups omitting part of the kernel whose images
project onto every `V i` (`card_fullNoncanonicalBinarySubgroup_le`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace Erdos1162

attribute [local instance] Fintype.ofFinite

variable {G : Type*} [Group G] {R : ℕ} {ι : Type*}

/-- The square of an element lies in the kernel of its binary image. -/
theorem binaryQuadraticSquare_mem_ker (f : G →* Multiplicative (Fin R → ZMod 2))
    (g : G) : g ^ 2 ∈ f.ker := by
  change f (g ^ 2) = 1
  rw [map_pow, pow_two]
  change (f g).toAdd + (f g).toAdd = 0
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- The coordinates of the actual ambient square in the supplied kernel chart. -/
def binaryQuadraticSquareCoordinate (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (g : G) : ι → ZMod 2 :=
  (κ.symm ⟨g ^ 2, binaryQuadraticSquare_mem_ker f g⟩).toAdd

@[simp] theorem binaryQuadraticSquareCoordinate_apply_chart
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (g : G) :
    (κ (Multiplicative.ofAdd (binaryQuadraticSquareCoordinate f κ g)) : G) = g ^ 2 := by
  exact congrArg Subtype.val (κ.apply_symm_apply _)

/-- The literal subspace consisting of the chart coordinates of the kernel intersection. -/
def binaryQuadraticKernelSubspace (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (H : Subgroup G) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  AddSubgroup.toZModSubmodule 2
    (AddSubgroup.toSubgroup.symm (H.comap (f.ker.subtype.comp κ.toMonoidHom)))

@[simp] theorem mem_binaryQuadraticKernelSubspace
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (H : Subgroup G) (v : ι → ZMod 2) :
    v ∈ binaryQuadraticKernelSubspace f κ H ↔
      (κ (Multiplicative.ofAdd v) : G) ∈ H := Iff.rfl

private theorem ker_le_of_binaryQuadraticKernelSubspace_eq_top
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) (H : Subgroup G)
    (h : binaryQuadraticKernelSubspace f κ H = ⊤) : f.ker ≤ H := by
  intro g hg
  have hk : (κ.symm ⟨g, hg⟩).toAdd ∈ binaryQuadraticKernelSubspace f κ H := by
    rw [h]
    exact Submodule.mem_top
  rw [mem_binaryQuadraticKernelSubspace] at hk
  change (κ (κ.symm ⟨g,hg⟩)).val ∈ H at hk
  rwa [κ.apply_symm_apply] at hk

private theorem inf_ker_eq_of_binaryQuadraticKernelSubspace_eq
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker) {H J : Subgroup G}
    (h : binaryQuadraticKernelSubspace f κ H = binaryQuadraticKernelSubspace f κ J) :
    H ⊓ f.ker = J ⊓ f.ker := by
  ext g
  change (g ∈ H ∧ g ∈ f.ker) ↔ (g ∈ J ∧ g ∈ f.ker)
  by_cases hg : g ∈ f.ker
  · have hv : ∀ L : Subgroup G,
        (κ.symm ⟨g, hg⟩).toAdd ∈ binaryQuadraticKernelSubspace f κ L ↔ g ∈ L := by
      intro L
      rw [mem_binaryQuadraticKernelSubspace]
      change (κ (κ.symm ⟨g, hg⟩) : G) ∈ L ↔ g ∈ L
      rw [κ.apply_symm_apply]
    simp only [hg, and_true]
    rw [← hv H, ← hv J, h]
  · simp [hg]

variable [Fintype ι]

/-- The dot-product coordinates `β(φ)_i = φ(1_i)` of a linear functional `φ` on `𝔽₂^ι`: the
inverse of Mathlib's dot-product equivalence. -/
def dualDotCoordinates : Module.Dual (ZMod 2) (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
  (dotProductEquiv (ZMod 2) ι).symm

/-- A linear functional on `𝔽₂^ι` is the dot product with its coordinates:
`φ(v) = ∑_i β(φ)_i v_i`. -/
theorem apply_eq_sum_dualDotCoordinates (φ : Module.Dual (ZMod 2) (ι → ZMod 2))
    (v : ι → ZMod 2) : φ v = ∑ i, dualDotCoordinates φ i * v i := by
  conv_lhs => rw [← (dotProductEquiv (ZMod 2) ι).apply_symm_apply φ]
  rfl

private def binaryQuadraticRelations (K : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  K.dualAnnihilator.map dualDotCoordinates.toLinearMap

private theorem binaryQuadraticRelations_injective :
    Function.Injective (binaryQuadraticRelations (ι := ι)) := by
  intro K L h
  apply Subspace.dualAnnihilator_inj.mp
  exact (Submodule.map_injective_of_injective
    (dualDotCoordinates (ι := ι)).injective) h

private theorem binaryQuadraticRelations_ne_bot
    (K : Submodule (ZMod 2) (ι → ZMod 2)) (hK : K ≠ ⊤) :
    binaryQuadraticRelations K ≠ ⊥ := by
  intro h
  apply hK
  apply binaryQuadraticRelations_injective
  simpa [binaryQuadraticRelations] using h

private theorem finrank_binaryQuadraticRelations
    (K : Submodule (ZMod 2) (ι → ZMod 2)) :
    Fintype.card ι - Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) (binaryQuadraticRelations K) := by
  rw [binaryQuadraticRelations, LinearEquiv.finrank_map_eq]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq K
  rw [Module.finrank_pi] at h
  omega

private theorem card_binaryQuadratic_fixed_image_le [Finite G]
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (H : Subgroup G) :
    Nat.card {J : Subgroup G // J.map f = U.toAddSubgroup.toSubgroup ∧
      J ⊓ f.ker = H ⊓ f.ker} ≤
    2 ^ (Module.finrank (ZMod 2) U *
      Module.finrank (ZMod 2) (binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H))) := by
  let t := Fintype.card ι
  let e : (Fin t → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin ι)
  let κ' : Multiplicative (Fin t → ZMod 2) ≃* f.ker :=
    (AddEquiv.toMultiplicative e.toAddEquiv).trans κ
  let K := binaryQuadraticKernelSubspace f κ H
  let L := K.map e.symm.toLinearMap
  let N := H ⊓ f.ker
  have hcomap : (N.comap f.ker.subtype).comap κ'.toMonoidHom =
      L.toAddSubgroup.toSubgroup := by
    ext v
    change ((κ (Multiplicative.ofAdd (e v.toAdd)) : G) ∈ H ∧
      (κ (Multiplicative.ofAdd (e v.toAdd)) : G) ∈ f.ker) ↔ v.toAdd ∈ L
    rw [show v.toAdd ∈ L ↔ e v.toAdd ∈ K by
      exact Submodule.mem_map_equiv K (e := e.symm)]
    rw [show e v.toAdd ∈ K ↔ (κ (Multiplicative.ofAdd (e v.toAdd)) : G) ∈ H from
      mem_binaryQuadraticKernelSubspace f κ H _]
    exact and_iff_left (κ (Multiplicative.ofAdd (e v.toAdd))).property
  have hN : N.comap f.ker.subtype = L.toAddSubgroup.toSubgroup.map κ'.toMonoidHom := by
    rw [← hcomap, Subgroup.map_comap_eq_self_of_surjective κ'.surjective]
  calc
    _ ≤ 2 ^ ((t - Module.finrank (ZMod 2) L) * Module.finrank (ZMod 2) U) :=
      card_binary_fixed_image_kernel_le f κ' U L N hN
    _ = _ := by
      rw [show Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) K from
        e.symm.finrank_map_eq K]
      rw [finrank_binaryQuadraticRelations K, Nat.mul_comm]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

/-- The subgroups `H ≤ G` with `ker f ⊄ H` whose image is a full subspace `U`: every factor map
`u ↦ e(u)_i` sends `U` onto `V_i`. -/
def fullNoncanonicalSubgroups (f : G →* Multiplicative (Fin R → ZMod 2))
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i)) : Set (Subgroup G) :=
  {H | ¬f.ker ≤ H ∧ ∃ U : Submodule (ZMod 2) (Fin R → ZMod 2),
    H.map f = U.toAddSubgroup.toSubgroup ∧ ∀ i, Function.Surjective fun u : U => (e u).2 i}

/-- If every square coordinate is the vector of the quadratic forms at the image, then the
relations of the kernel part of `H` vanish on the image `f(H) = U`. -/
private theorem binaryQuadraticRelations_vanish (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker)
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hsq : ∀ g : G,
      binaryQuadraticSquareCoordinate f κ g = fun i ↦ q i ((e (f g).toAdd).2 i))
    {H : Subgroup G} {U : Submodule (ZMod 2) (Fin R → ZMod 2)}
    (hU : H.map f = U.toAddSubgroup.toSubgroup) :
    ∀ r ∈ binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H), ∀ u ∈ U,
      ∑ i, r i * q i ((e u).2 i) = 0 := by
  let K := binaryQuadraticKernelSubspace f κ H
  let Q (u : Fin R → ZMod 2) (i : ι) := q i ((e u).2 i)
  have hUimage : (fun g : G ↦ (f g).toAdd) '' (H : Set G) = (U : Set _) := calc
    _ = Multiplicative.toAdd '' (H.map f : Set _) := by
      rw [Subgroup.coe_map]
      exact Set.image_comp _ _ _
    _ = _ := by
      rw [hU]
      exact Set.image_id _
  have hsqMap : Q ∘ (fun g : G ↦ (f g).toAdd) = binaryQuadraticSquareCoordinate f κ :=
    funext fun g ↦ (hsq g).symm
  have hQimage : Q '' (U : Set _) ⊆ (K : Set _) := by
    rw [← hUimage, ← Set.image_comp, hsqMap, Set.image_subset_iff]
    intro g hg
    change binaryQuadraticSquareCoordinate f κ g ∈ K
    rw [mem_binaryQuadraticKernelSubspace, binaryQuadraticSquareCoordinate_apply_chart]
    exact H.pow_mem hg 2
  have horth : K.dualAnnihilator ≤ (Submodule.span (ZMod 2) (Q '' (U : Set _))).dualAnnihilator :=
    Submodule.dualAnnihilator_anti (Submodule.span_le.mpr hQimage)
  intro r hr u hu
  have hr' : dotProductEquiv (ZMod 2) ι r ∈ K.dualAnnihilator :=
    (Submodule.mem_map_equiv _ (e := dualDotCoordinates)).mp hr
  exact (Submodule.mem_dualAnnihilator _).mp (horth hr') _
    (Submodule.subset_span (Set.mem_image_of_mem Q hu))

/-- The count of actual full noncanonical subgroups is bounded by the weighted quadratic incidences. -/
theorem card_fullNoncanonicalBinarySubgroup_le [Finite G]
    (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (ι → ZMod 2) ≃* f.ker)
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] (W × ∀ i, V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (hsq : ∀ g : G,
      binaryQuadraticSquareCoordinate f κ g = fun i ↦ q i ((e (f g).toAdd).2 i)) :
    (Nat.card (fullNoncanonicalSubgroups f e) : ℝ) ≤ weightedIncidenceSum e q := by
  classical
  let A := fullNoncanonicalSubgroups f e
  let P := {B : Submodule (ZMod 2) (ι → ZMod 2) // B ≠ ⊥}
  let Q := Submodule (ZMod 2) (Fin R → ZMod 2)
  have hsum : weightedIncidenceSum e q = ∑ b : P, ∑ u : Q,
      if IsIncident e q b.val u then
        (2 : ℝ) ^ (Module.finrank (ZMod 2) u * Module.finrank (ZMod 2) b.val)
      else 0 := by
    rw [weightedIncidenceSum_eq e q]
    exact Finset.sum_subtype _ (fun B => by simp) _
  rw [hsum]
  let B (H : A) : P := ⟨binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H.val),
    binaryQuadraticRelations_ne_bot _ (fun hK ↦
      H.property.1 (ker_le_of_binaryQuadraticKernelSubspace_eq_top f κ H.val hK))⟩
  let U (H : A) : Q := H.property.2.choose
  let F (b : P) (u : Q) := {H : A // B H = b ∧ U H = u}
  let encode : A → (Σ b : P, Σ u : Q, F b u) := fun H ↦ ⟨B H, U H, H, rfl, rfl⟩
  have hencode : Function.Injective encode := by
    intro H J h
    exact congrArg (fun x : Σ b : P, Σ u : Q, F b u ↦ x.2.2.val) h
  have hcard : Nat.card A ≤ ∑ b : P, ∑ u : Q, Nat.card (F b u) := by
    simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective encode hencode
  refine (by exact_mod_cast hcard : (Nat.card A : ℝ) ≤
    ((∑ b : P, ∑ u : Q, Nat.card (F b u) : ℕ) : ℝ)).trans ?_
  push_cast
  refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  by_cases h : Nonempty (F b u)
  · obtain ⟨H₀⟩ := h
    have hf (H : F b u) : H.val.val.map f = u.toAddSubgroup.toSubgroup := by
      have hmap : H.val.val.map f = (U H.val).toAddSubgroup.toSubgroup :=
        H.val.property.2.choose_spec.1
      simpa only [H.property.2] using hmap
    have hfull : ∀ i, Function.Surjective (fun x : u ↦ (e x.val).2 i) := by
      have hfull₀ : ∀ i, Function.Surjective (fun x : U H₀.val ↦ (e x.val).2 i) :=
        H₀.val.property.2.choose_spec.2
      exact Eq.mp (congrArg (fun S : Q => ∀ i, Function.Surjective (fun x : S => (e x.val).2 i))
        H₀.property.2) hfull₀
    have hb (H : F b u) : binaryQuadraticRelations
        (binaryQuadraticKernelSubspace f κ H.val.val) = b.val :=
      congrArg Subtype.val H.property.1
    have hi : ∀ r ∈ b.val, ∀ x ∈ u, ∑ i, r i * q i ((e x).2 i) = 0 := by
      rw [← hb H₀]
      exact binaryQuadraticRelations_vanish f κ e q hsq (hf H₀)
    rw [ite_eq_left (show IsIncident e q b.val u from ⟨hfull, hi⟩)]
    let countMap (H : F b u) : {J : Subgroup G // J.map f = u.toAddSubgroup.toSubgroup ∧
        J ⊓ f.ker = H₀.val.val ⊓ f.ker} :=
      ⟨H.val.val, hf H, inf_ker_eq_of_binaryQuadraticKernelSubspace_eq f κ
        (binaryQuadraticRelations_injective ((hb H).trans (hb H₀).symm))⟩
    have hc := (Nat.card_le_card_of_injective countMap (fun _ _ he ↦
      Subtype.ext (Subtype.ext (congrArg (fun v => v.val) he)))).trans
      (card_binaryQuadratic_fixed_image_le f κ u H₀.val.val)
    rw [hb H₀] at hc
    exact_mod_cast hc
  · have : IsEmpty (F b u) := ⟨fun x ↦ h ⟨x⟩⟩
    have hz : Nat.card (F b u) = 0 := Nat.card_of_isEmpty
    rw [hz, Nat.cast_zero]
    split <;> positivity

end Erdos1162
