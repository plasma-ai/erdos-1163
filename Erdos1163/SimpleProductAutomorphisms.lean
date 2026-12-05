module

public import Erdos1163.PrimitiveSocleConjugation
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.NoncommProd
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Automorphisms of direct powers of simple groups

For a centerless finite simple group `T`, the automorphism group of `T ^ r` has order dividing
`r! |Aut T| ^ r` (`card_mulAut_simple_product_dvd`), and the index of its inner automorphisms
divides `r!` times the `r`-th power of the inner index of `T` (`index_inner_simple_product_dvd`).
Automorphisms permute the `r` coordinate factors, which are the minimal normal subgroups of `T ^ r`.
-/

@[expose] public section

open Erdos1162
open scoped Pointwise

namespace Erdos1163

private def simpleProductAxis {r : ℕ} (T : Type*) [Group T] (i : Fin r) :
    Subgroup (Fin r → T) :=
  (MonoidHom.mulSingle (fun _ : Fin r => T) i).range

private theorem mem_simpleProductAxis {r : ℕ} {T : Type*} [Group T]
    {i : Fin r} {x : Fin r → T} :
    x ∈ simpleProductAxis T i ↔ ∀ j, j ≠ i → x j = 1 := by
  constructor
  · rintro ⟨t, rfl⟩ j hj
    exact Pi.mulSingle_eq_of_ne (M := fun _ : Fin r => T) hj t
  · intro hx
    refine ⟨x i, funext fun j => ?_⟩
    by_cases hj : j = i
    · simp [hj]
    · simpa only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj] using (hx j hj).symm

private theorem simpleProductAxis_normal {r : ℕ} (T : Type*) [Group T] (i : Fin r) :
    (simpleProductAxis T i).Normal := by
  constructor
  intro x hx g
  exact mem_simpleProductAxis.mpr fun j hj => by
    simp [mem_simpleProductAxis.mp hx j hj]

private theorem simpleProductAxis_ne_bot {r : ℕ} (T : Type*) [Group T] [Nontrivial T]
    (i : Fin r) : simpleProductAxis T i ≠ ⊥ := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  intro h
  have hx : Pi.mulSingle (M := fun _ : Fin r => T) i t ∈ simpleProductAxis T i := ⟨t, rfl⟩
  rw [h, Subgroup.mem_bot] at hx
  exact ht (by simpa using congrFun hx i)

private theorem simpleProductAxis_le_of_coordinate {r : ℕ} {T : Type*} [Group T] [IsSimpleGroup T]
    (hT : IsCenterFree T) {N : Subgroup (Fin r → T)} (hN : N.Normal)
    {i : Fin r} {x : Fin r → T} (hx : x ∈ N) (hi : x i ≠ 1) :
    simpleProductAxis T i ≤ N := by
  let : IsCenterless T := isCenterless_iff.mpr hT
  let := hN
  intro y hy
  rw [mem_iff_of_normal_pi N y]
  intro j hj
  by_cases hji : j = i
  · subst j
    exact (hi (hj x hx)).elim
  · exact mem_simpleProductAxis.mp hy j hji

private def simpleProductMinimalNormals (r : ℕ) (T : Type*) [Group T] :
    Set (Subgroup (Fin r → T)) :=
  {N | N.Normal ∧ N ≠ ⊥ ∧
    ∀ K : Subgroup (Fin r → T), K.Normal → K ≠ ⊥ → K ≤ N → K = N}

private theorem simpleProductAxis_mem_minimalNormals {r : ℕ} {T : Type*} [Group T]
    [IsSimpleGroup T] (hT : IsCenterFree T) (i : Fin r) :
    simpleProductAxis T i ∈ simpleProductMinimalNormals r T := by
  refine ⟨simpleProductAxis_normal T i, simpleProductAxis_ne_bot T i, ?_⟩
  intro K hK hKne hle
  obtain ⟨x, hx, hxne⟩ := ((K.bot_or_exists_ne_one).resolve_left hKne)
  have hi : x i ≠ 1 := by
    intro hi
    apply hxne
    funext j
    change x j = 1
    by_cases hj : j = i
    · simpa only [hj] using hi
    · exact mem_simpleProductAxis.mp (hle hx) j hj
  exact le_antisymm hle (simpleProductAxis_le_of_coordinate hT hK hx hi)

private noncomputable def simpleProductMinimalNormalsEquiv {r : ℕ} {T : Type*} [Group T]
    [IsSimpleGroup T] (hT : IsCenterFree T) : Fin r ≃ simpleProductMinimalNormals r T := by
  classical
  let f (i : Fin r) : simpleProductMinimalNormals r T :=
    ⟨simpleProductAxis T i, simpleProductAxis_mem_minimalNormals hT i⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have haxis : simpleProductAxis T i = simpleProductAxis T j := congrArg Subtype.val hij
    have hx : Pi.mulSingle (M := fun _ : Fin r => T) i t ∈ simpleProductAxis T j := by
      rw [← haxis]
      exact ⟨t, rfl⟩
    exact ht (by simpa using mem_simpleProductAxis.mp hx i hne)
  · intro N
    obtain ⟨x, hx, hxne⟩ := (N.val.bot_or_exists_ne_one).resolve_left N.property.2.1
    have hxcoord : ∃ i, x i ≠ 1 := by
      by_contra! h
      exact hxne (funext h)
    obtain ⟨i, hi⟩ := hxcoord
    refine ⟨i, Subtype.ext ?_⟩
    exact N.property.2.2 _ (simpleProductAxis_normal T i) (simpleProductAxis_ne_bot T i)
      (simpleProductAxis_le_of_coordinate hT N.property.1 hx hi)

private theorem simpleProductMinimalNormals_map {r : ℕ} {T : Type*} [Group T]
    (σ : MulAut (Fin r → T)) {N : Subgroup (Fin r → T)}
    (hN : N ∈ simpleProductMinimalNormals r T) :
    N.map σ.toMonoidHom ∈ simpleProductMinimalNormals r T := by
  refine ⟨σ.normal_map_iff.mpr hN.1, ?_, ?_⟩
  · intro h
    exact hN.2.1 (Subgroup.map_injective σ.injective (by simpa using h))
  · intro K hK hKne hle
    let L := K.map σ.symm.toMonoidHom
    have hLmap : L.map σ.toMonoidHom = K := by simp [L, Subgroup.map_map]
    have hLne : L ≠ ⊥ := by
      intro h
      apply hKne
      simpa [h] using hLmap.symm
    have hLN : L ≤ N :=
      (Subgroup.map_le_map_iff_of_injective σ.injective).mp (hLmap ▸ hle)
    have hLN' : L = N := hN.2.2 L (σ.symm.normal_map_iff.mpr hK) hLne hLN
    rw [← hLmap, hLN']

/-- Automorphisms of a direct power of a centerless finite simple group have
order dividing the factorial of the number of factors times the product of
the individual automorphism group orders. -/
theorem card_mulAut_simple_product_dvd {r : ℕ} {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hT : IsCenterFree T) :
    Nat.card (MulAut (Fin r → T)) ∣ r.factorial * Nat.card (MulAut T) ^ r := by
  classical
  let M : SubMulAction (MulAut (Fin r → T)) (Subgroup (Fin r → T)) :=
    ⟨simpleProductMinimalNormals r T, fun σ _ hx => simpleProductMinimalNormals_map σ hx⟩
  let e : Fin r ≃ M := simpleProductMinimalNormalsEquiv hT
  let : Finite M := Finite.of_equiv (Fin r) e
  let ρ := MulAction.toPermHom (MulAut (Fin r → T)) M
  have hfix (σ : ρ.ker) (i : Fin r) :
      (simpleProductAxis T i).map σ.val.toMonoidHom = simpleProductAxis T i := by
    exact congrArg Subtype.val (DFunLike.congr_fun (show ρ σ.val = 1 from σ.property)
      (⟨simpleProductAxis T i, simpleProductAxis_mem_minimalNormals hT i⟩ : M))
  have haxis (σ : ρ.ker) (i : Fin r) (t : T) :
      Pi.mulSingle i ((σ.val (Pi.mulSingle i t)) i) = σ.val (Pi.mulSingle i t) := by
    have hmem : σ.val (Pi.mulSingle i t) ∈ simpleProductAxis T i := by
      rw [← hfix σ i]
      exact Subgroup.mem_map_of_mem _ ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := hmem
    change Pi.mulSingle (M := fun _ : Fin r => T) i t' = _ at ht'
    rw [← ht', Pi.mulSingle_eq_same]
  let τ (σ : ρ.ker) (i : Fin r) : MulAut T :=
    { toFun := fun t => σ.val (Pi.mulSingle i t) i
      invFun := fun t => (σ⁻¹).val (Pi.mulSingle i t) i
      left_inv := fun t => by
        change (σ⁻¹).val (Pi.mulSingle i (σ.val (Pi.mulSingle i t) i)) i = t
        rw [haxis σ]
        change σ.val.symm (σ.val (Pi.mulSingle i t)) i = t
        rw [MulEquiv.symm_apply_apply, Pi.mulSingle_eq_same]
      right_inv := fun t => by
        change σ.val (Pi.mulSingle i ((σ⁻¹).val (Pi.mulSingle i t) i)) i = t
        rw [haxis (σ⁻¹)]
        change σ.val (σ.val.symm (Pi.mulSingle i t)) i = t
        rw [MulEquiv.apply_symm_apply, Pi.mulSingle_eq_same]
      map_mul' := fun a b => by rw [Pi.mulSingle_mul, map_mul]; rfl }
  let φ : ρ.ker →* (Fin r → MulAut T) :=
    { toFun := τ
      map_one' := funext fun i => MulEquiv.ext fun t =>
        Pi.mulSingle_eq_same (M := fun _ : Fin r => T) i t
      map_mul' := fun a b => funext fun i => MulEquiv.ext fun t => by
        change a.val (b.val (Pi.mulSingle i t)) i =
          a.val (Pi.mulSingle i (b.val (Pi.mulSingle i t) i)) i
        rw [haxis b] }
  have hφ : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    apply (MulEquiv.toMonoidHom_injective : Function.Injective
      (MulEquiv.toMonoidHom : MulAut (Fin r → T) → _))
    apply MonoidHom.pi_ext
    intro i t
    change a.val (Pi.mulSingle i t) = b.val (Pi.mulSingle i t)
    rw [← haxis a i t, ← haxis b i t]
    exact congrArg (Pi.mulSingle i) (DFunLike.congr_fun (congrFun hab i) t)
  have hker : Nat.card ρ.ker ∣ Nat.card (MulAut T) ^ r := by
    simpa only [Nat.card_fun, Nat.card_fin] using Subgroup.card_dvd_of_injective φ hφ
  have hdeg : Nat.card M = r := (Nat.card_congr e.symm).trans (Nat.card_fin r)
  have hrange : Nat.card ρ.range ∣ r.factorial := by
    simpa only [Nat.card_perm, hdeg] using ρ.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range ρ, mul_comm r.factorial]
  exact Nat.mul_dvd_mul hker hrange

/-- The index of the inner automorphisms of a direct power divides the
factorial of the number of factors times the product of their inner indices. -/
theorem index_inner_simple_product_dvd {r : ℕ} {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hT : IsCenterFree T) :
    (MulAut.conj : (Fin r → T) →* MulAut (Fin r → T)).range.index ∣
      r.factorial * (MulAut.conj : T →* MulAut T).range.index ^ r := by
  let H := (MulAut.conj : (Fin r → T) →* MulAut (Fin r → T)).range
  let K := (MulAut.conj : T →* MulAut T).range
  have hP : IsCenterFree (Fin r → T) := by
    intro x hx
    funext i
    apply hT (x i)
    intro t
    exact congrFun (hx (fun _ => t)) i
  have hH : Nat.card H = Nat.card T ^ r := by
    rw [card_innerAutomorphisms hP, Nat.card_fun, Nat.card_fin]
  have hK : Nat.card K = Nat.card T := card_innerAutomorphisms hT
  have hd := card_mulAut_simple_product_dvd (r := r) hT
  rw [← H.index_mul_card, ← K.index_mul_card, hH, hK, mul_pow, ← mul_assoc] at hd
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ (Nat.card_pos (α := T)).ne')).mp hd

end Erdos1163
