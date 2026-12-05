module

public import Erdos1162.RepresentationGeneratorCapacity
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Two generators from cubic kernel projectors

Treats a representation over `𝔽₂` of a 3-group `O` on `I → V` acting on coordinate `i` through
`c i : O → D`, where each kernel `ker (c i)` fixes no nonzero vector on coordinates of a different
kernel class and each coordinate action reaches every nonzero vector. If two labels tell apart the
coordinates of each kernel class, `cubic_kernel_projectors_generatedBy_two` shows that two elements
generate the representation, and `cubic_kernel_projectors_uniform_two` extends this to every
subrepresentation, since `O` has odd order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped BigOperators MonoidAlgebra

namespace Erdos1162

variable {O D I V : Type*} [Group O] [Finite O] [Group D] [Fintype I]
  [AddCommGroup V] [Module (ZMod 2) V]

private theorem cast_card_three_group_eq_one (hO : IsPGroup 3 O) : (Nat.card O : ZMod 2) = 1 := by
  obtain ⟨n,⟨k,hk⟩⟩ := hO.exists_card_dvd_pow
  have hthree : ((3 : ℕ) : ZMod 2) = 1 := by decide +kernel
  have hprod : (Nat.card O : ZMod 2)*(k : ZMod 2) = 1 := by
    rw [← Nat.cast_mul,← hk,Nat.cast_pow,hthree,one_pow]
  have hnonzero : (Nat.card O : ZMod 2) ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at hprod
    exact zero_ne_one hprod
  exact (ZMod.natCast_ne_zero_iff_odd.mp hnonzero).natCast_zmod_two

/-- Kernel averages separate the coordinate classes of a diagonal cubic
action. Two positions within each class suffice for two global generators. -/
theorem cubic_kernel_projectors_generatedBy_two
    (R : Representation (ZMod 2) O (I → V)) (ℓ : Representation (ZMod 2) D V)
    (c : I → O →* D) (hcoord : ∀ g v i, R g v i = ℓ (c i g) (v i))
    (hO : IsPGroup 3 O)
    (hkill : ∀ i j : I, (c i).ker ≠ (c j).ker → ∀ v : V,
      (∀ a : (c i).ker, ℓ (c j a.val) v = v) → v = 0)
    (hvec : ∀ i : I, ∃ v : V, ∀ z : V, z ≠ 0 → ∃ a : O, ℓ (c i a) v = z)
    (color : I → Fin 2)
    (hcolor : ∀ i j, (c i).ker = (c j).ker → color i = color j → i = j) :
    GeneratedByAtMost R 2 := by
  classical
  let (i : I) : Fintype (c i).ker := Fintype.ofFinite _
  choose v hv using hvec
  let seed (l : Fin 2) (i : I) : V := if color i = l then v i else 0
  let code (l : Fin 2) : R.asModule := R.asModuleEquiv.symm (seed l)
  let S : Submodule (ZMod 2)[O] R.asModule := Submodule.span _ (Set.range code)
  let M : Subrepresentation R := Subrepresentation.ofSubmodule' S
  have hseed (l : Fin 2) : seed l ∈ M.toSubmodule := by
    change code l ∈ S
    exact Submodule.subset_span ⟨l,rfl⟩
  let avg (i : I) (w : I → V) : I → V := ∑ g : (c i).ker, R g.val w
  have hproj (i j : I) (w : I → V) :
      avg i w j = if (c i).ker = (c j).ker then w j else 0 := by
    let K := (c i).ker
    change (∑ g : K, R g.val w) j = _
    simp only [Finset.sum_apply,hcoord]
    by_cases h : (c i).ker = (c j).ker
    · have hK : ∀ a : K, c j a.val = 1 := fun a =>
        MonoidHom.mem_ker.mp (h ▸ a.property)
      have hcard : (Fintype.card K : ZMod 2) = 1 := by
        rw [← Nat.card_eq_fintype_card]
        exact cast_card_three_group_eq_one (hO.to_subgroup K)
      simp only [h,ite_true,hK,map_one,Module.End.one_apply,Finset.sum_const,
        Finset.card_univ,← Nat.cast_smul_eq_nsmul (ZMod 2),hcard,one_smul]
    · rw [ite_eq_right h]
      refine hkill i j h _ (fun a => ?_)
      rw [map_sum]
      calc
        (∑ b : K, ℓ (c j a.val) (ℓ (c j b.val) (w j))) =
            ∑ b : K, ℓ (c j ((a*b : K).val)) (w j) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Subgroup.coe_mul,map_mul,map_mul]
          rfl
        _ = ∑ b : K, ℓ (c j b.val) (w j) :=
          Equiv.sum_comp (Equiv.mulLeft a) (fun b : K => ℓ (c j b.val) (w j))
  have hsingle_seed (i : I) : Pi.single i (v i) ∈ M.toSubmodule := by
    have hm : avg i (seed (color i)) ∈ M.toSubmodule :=
      Submodule.sum_mem _ fun a _ => M.apply_mem_toSubmodule a.val (hseed (color i))
    have he : avg i (seed (color i)) = Pi.single i (v i) := by
      funext j
      rw [hproj]
      by_cases hij : j = i
      · subst j
        simp [seed]
      · rw [Pi.single_eq_of_ne hij]
        by_cases hk : (c i).ker = (c j).ker
        · have hc : color j ≠ color i := fun he => hij (hcolor j i hk.symm he)
          simp [hk,seed,hc]
        · simp [hk]
    rwa [he] at hm
  have hsingle (i : I) (z : V) : Pi.single i z ∈ M.toSubmodule := by
    by_cases hz : z = 0
    · rw [hz,Pi.single_zero]
      exact Submodule.zero_mem _
    · obtain ⟨g,hg⟩ := hv i z hz
      have he : R g (Pi.single i (v i)) = Pi.single i z := by
        funext j
        rw [hcoord]
        by_cases hj : j = i
        · subst j
          simpa only [Pi.single_eq_same] using hg
        · rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]
      exact he ▸ M.apply_mem_toSubmodule g (hsingle_seed i)
  refine ⟨code,top_unique ?_⟩
  intro z _
  change R.asModuleEquiv z ∈ M.toSubmodule
  rw [← Finset.univ_sum_single (R.asModuleEquiv z)]
  exact Submodule.sum_mem _ fun i _ => hsingle i (R.asModuleEquiv z i)

/-- The packed generators give the same bound on every invariant subspace
because the diagonal cubic group has odd order. -/
theorem cubic_kernel_projectors_uniform_two
    (R : Representation (ZMod 2) O (I → V)) (ℓ : Representation (ZMod 2) D V)
    (c : I → O →* D) (hcoord : ∀ g v i, R g v i = ℓ (c i g) (v i))
    (hO : IsPGroup 3 O)
    (hkill : ∀ i j : I, (c i).ker ≠ (c j).ker → ∀ v : V,
      (∀ a : (c i).ker, ℓ (c j a.val) v = v) → v = 0)
    (hvec : ∀ i : I, ∃ v : V, ∀ z : V, z ≠ 0 → ∃ a : O, ℓ (c i a) v = z)
    (color : I → Fin 2)
    (hcolor : ∀ i j, (c i).ker = (c j).ker → color i = color j → i = j) :
    SubrepresentationsGeneratedByAtMost R 2 := by
  let : NeZero (Nat.card O : ZMod 2) := ⟨by rw [cast_card_three_group_eq_one hO]; exact one_ne_zero⟩
  exact GeneratedByAtMost.subrepresentations_of_natCard_ne_zero R
    (cubic_kernel_projectors_generatedBy_two R ℓ c hcoord hO hkill hvec color hcolor)

end Erdos1162
