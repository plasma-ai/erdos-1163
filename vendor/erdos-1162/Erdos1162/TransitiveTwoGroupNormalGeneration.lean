module

public import Erdos1162.BinaryFrameMiddleRank
public import Erdos1162.BinaryMiddleNormalBounds
public import Erdos1162.BlockKernelNormalGeneration
public import Erdos1162.CyclicBlockCoordinateExistence
public import Erdos1162.DegreeEightTwoGroupExcess
public import Erdos1162.NumberedGroup
import Mathlib.Tactic

/-!
# Quarter bounds for normal generation in transitive 2-groups

The kernel and image on the pairs of a central involution give the inductive bound.
An elementary abelian block group is regular, so its order bounds the image contribution.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

namespace CyclicBlockCoordinates

variable {X I : Type*} {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 I)

private noncomputable def numbered {n m : ℕ} (e : X ≃ Fin n) (b : I ≃ Fin m) :
    CyclicBlockCoordinates (numberedGroup U e) 2 (Fin m) where
  coordinateEquiv := (b.symm.prodCongr (Equiv.refl _)).trans (C.coordinateEquiv.trans e)
  exists_apply_coordinateEquiv g hg := by
    obtain ⟨u, hu⟩ := (numberedGroupEquiv U e).surjective ⟨g, hg⟩
    refine ⟨fun j => b (C.blockPerm u (b.symm j)), fun j => C.displacement u (b.symm j),
      fun j a => ?_⟩
    change g (e (C.coordinateEquiv (b.symm j, a))) =
      e (C.coordinateEquiv (b.symm (b (C.blockPerm u (b.symm j))), a + C.displacement u (b.symm j)))
    have hgu := congrArg (fun v : numberedGroup U e => (v : Perm (Fin n))) hu
    change (numberedGroupEquiv U e u : Perm (Fin n)) = g at hgu
    rw [← hgu, coe_numberedGroupEquiv_apply, numberedPermHom_apply, b.symm_apply_apply]
    exact congrArg e (C.apply_coordinateEquiv u (b.symm j) a)

private theorem numbered_blockPerm {n m : ℕ} (e : X ≃ Fin n) (b : I ≃ Fin m) (u : U) :
    (C.numbered e b).blockPerm (numberedGroupEquiv U e u) = b.permCongr (C.blockPerm u) := by
  apply Equiv.ext
  intro j
  refine (((C.numbered e b).apply_coordinateEquiv_eq_iff
    (u := numberedGroupEquiv U e u) (i := j) (j := b (C.blockPerm u (b.symm j))) (a := 0)
    (b := C.displacement u (b.symm j))).mp ?_).1
  change (numberedGroupEquiv U e u : Perm (Fin n)) (e (C.coordinateEquiv (b.symm j, 0))) =
    e (C.coordinateEquiv (b.symm (b (C.blockPerm u (b.symm j))), C.displacement u (b.symm j)))
  rw [coe_numberedGroupEquiv_apply, numberedPermHom_apply, b.symm_apply_apply]
  change e ((u : Perm X) (C.coordinateEquiv (b.symm j, 0))) = _
  rw [C.apply_coordinateEquiv, zero_add]

private theorem isPretransitive_numbered {n m : ℕ} (e : X ≃ Fin n) (b : I ≃ Fin m)
    (hI : IsPretransitive C.blockPerm.range I) :
    IsPretransitive (C.numbered e b).blockPerm.range (Fin m) := by
  apply (C.numbered e b).isPretransitive_range_blockPerm_iff.mpr
  intro i j
  obtain ⟨u, hu⟩ := C.isPretransitive_range_blockPerm_iff.mp hI (b.symm i) (b.symm j)
  refine ⟨numberedGroupEquiv U e u, ?_⟩
  rw [C.numbered_blockPerm, Equiv.permCongr_apply, hu, b.apply_symm_apply]

private theorem numbered_blockPerm_sq_eq_one_iff {n m : ℕ}
    (e : X ≃ Fin n) (b : I ≃ Fin m) (u : U) :
    (C.numbered e b).blockPerm (numberedGroupEquiv U e u) ^ 2 = 1 ↔ C.blockPerm u ^ 2 = 1 := by
  rw [C.numbered_blockPerm]
  change b.permCongrHom (C.blockPerm u) ^ 2 = 1 ↔ _
  rw [← map_pow, ← map_one b.permCongrHom]
  exact b.permCongrHom.injective.eq_iff

variable [Finite X]

/-- If some block permutation has nontrivial square, the normal generation number is at most
a quarter of the number of blocks plus the normal generation number of the image. -/
theorem normalGenerationNumber_le_card_div_four_add_map (hU : IsPGroup 2 U)
    (hI : IsPretransitive C.blockPerm.range I) (hsq : ∃ u : U, C.blockPerm u ^ 2 ≠ 1)
    (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card I / 4 +
      normalGenerationNumber (N.map C.blockPerm.rangeRestrict) := by
  have hker : normalGenerationNumber (N ⊓ C.blockPerm.rangeRestrict.ker) ≤ Nat.card I / 4 := by
    rw [MonoidHom.ker_rangeRestrict]
    let : Finite I := C.finite_index
    let e := Finite.equivFin X
    let b := Finite.equivFin I
    let φ := numberedGroupEquiv U e
    let D := C.numbered e b
    let L := N ⊓ C.blockKernel
    let M := L.map φ.toMonoidHom
    let : M.Normal := Subgroup.Normal.map (inferInstance : L.Normal) _ φ.surjective
    have hM : M ≤ D.blockKernel := by
      rintro _ ⟨u, hu, rfl⟩
      have huK : C.blockPerm u = 1 := (Subgroup.mem_inf.mp hu).2
      change D.blockPerm (φ u) = 1
      rw [C.numbered_blockPerm, huK]
      exact map_one b.permCongrHom
    obtain ⟨u, hu⟩ := hsq
    have hsq' : ¬∀ v, D.blockPerm v ^ 2 = 1 :=
      fun h => hu ((C.numbered_blockPerm_sq_eq_one_iff e b u).mp (h (φ u)))
    have h := D.normalGenerationNumber_le_card_div_four (hU.of_equiv φ)
      (C.isPretransitive_numbered e b hI) hsq' hM
    calc
      normalGenerationNumber L = normalGenerationNumber M := (normalGenerationNumber_map_equiv φ L).symm
      _ ≤ Nat.card I / 4 := by simpa only [Nat.card_fin] using h
  exact normalGenerationNumber_le_add_of_le _ C.blockPerm.rangeRestrict_surjective N hker le_rfl

/-- If the block group has exponent dividing two and there are `2 ^ k` blocks, every normal
subgroup needs at most `k.choose (k / 2) + k` ambient normal generators. -/
theorem normalGenerationNumber_le_choose_half_add (hU : IsPGroup 2 U)
    (hI : IsPretransitive C.blockPerm.range I) (hsq : ∀ u : U, C.blockPerm u ^ 2 = 1)
    (k : ℕ) (hcard : Nat.card I = 2 ^ k) (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ k.choose (k / 2) + k := by
  let : Finite I := C.finite_index
  let e := Finite.equivFin X
  let b := Finite.equivFin I
  let φ := numberedGroupEquiv U e
  let D := C.numbered e b
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  let : IsPretransitive D.blockPerm.range (Fin (Nat.card I)) := C.isPretransitive_numbered e b hI
  have hsq' (v : numberedGroup U e) : D.blockPerm v ^ 2 = 1 := by
    obtain ⟨u, rfl⟩ := φ.surjective v
    exact (C.numbered_blockPerm_sq_eq_one_iff e b u).mpr (hsq u)
  have hcard' : Nat.card (Fin (Nat.card I)) = 2 ^ k := (Nat.card_fin _).trans hcard
  obtain ⟨i⟩ : Nonempty (Fin (Nat.card I)) := Finite.card_pos_iff.mp (hcard' ▸ Nat.two_pow_pos k)
  have hker : normalGenerationNumber (M ⊓ D.blockPerm.rangeRestrict.ker) ≤ k.choose (k / 2) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact D.normalGen_le_choose_half_of_le_ker (hU.of_equiv φ) k hcard' _ inf_le_right
  rw [← normalGenerationNumber_map_equiv φ N]
  exact normalGenerationNumber_le_add_of_le _ D.blockPerm.rangeRestrict_surjective M hker
    (D.normalGen_image_le_log_of_elementary_top i hsq' M k hcard')

end CyclicBlockCoordinates

private theorem normalGenerationNumber_le_of_numbered {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    {n b : ℕ} (hcard : Nat.card X = n) (N : Subgroup U) [N.Normal]
    (hbound : ∀ (V : Subgroup (Perm (Fin n))), IsPGroup 2 V → IsPretransitive V (Fin n) →
      ∀ (M : Subgroup V) [M.Normal], normalGenerationNumber M ≤ b) :
    normalGenerationNumber N ≤ b := by
  let e : X ≃ Fin n := (Finite.equivFin X).trans (finCongr hcard)
  let V := numberedGroup U e
  let φ : U ≃* V := numberedGroupEquiv U e
  let M := N.comap φ.symm.toMonoidHom
  let : M.Normal := Subgroup.Normal.comap inferInstance _
  have hM := hbound V (hU.of_equiv φ) (isPretransitive_numberedGroup_iff.mpr htrans) M
  obtain ⟨S, _, hS, hcardS⟩ := exists_finset_card_eq_normalGenerationNumber M
  let T := S.map φ.symm.toEquiv.toEmbedding
  have hT : Subgroup.normalClosure (T : Set U) = N := by
    simp only [T, Finset.coe_map]
    change Subgroup.normalClosure (φ.toEquiv.symm '' (S : Set V)) = N
    rw [φ.toEquiv.image_symm_eq_preimage]
    change Subgroup.normalClosure (φ ⁻¹' (S : Set V)) = N
    rw [Subgroup.comap_normalClosure (S : Set V) φ, hS]
    ext u
    change φ.symm (φ u) ∈ N ↔ u ∈ N
    rw [φ.symm_apply_apply]
  calc
    normalGenerationNumber N ≤ T.card := normalGenerationNumber_le_card hT
    _ = normalGenerationNumber M := by simpa only [T, Finset.card_map] using hcardS
    _ ≤ b := hM

private theorem div_four_eq_two_pow_pred {n k : ℕ} (hk : 0 < k) (hcard : n = 2 * 2 ^ k) :
    n / 4 = 2 ^ (k - 1) := by
  calc
    n / 4 = 2 ^ (k + 1) / 2 ^ 2 := by rw [hcard, Nat.pow_add_one']
    _ = 2 ^ (k - 1) := Nat.pow_div (Nat.succ_le_succ hk) Nat.zero_lt_two

private theorem normalGenerationNumber_le_div_four_add_two_fin (n : ℕ) :
    ∀ (U : Subgroup (Perm (Fin n))), IsPGroup 2 U → IsPretransitive U (Fin n) →
      ∀ (N : Subgroup U) [N.Normal], normalGenerationNumber N ≤ n / 4 + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU htrans N hN
    let : IsPretransitive U (Fin n) := htrans
    have hn : n ≤ 2 ∨ n = 4 ∨ n = 8 ∨ 16 ≤ n := by
      by_cases hn : n = 0
      · omega
      let : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨k, hk⟩ := binary_transitive_card_eq_two_pow hU (X := Fin n)
      rw [Nat.card_fin] at hk
      by_cases h : 4 ≤ k
      · have hn' : 16 ≤ n := hk ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) h
        exact Or.inr (Or.inr (Or.inr hn'))
      interval_cases k <;> norm_num at hk <;> omega
    have hd := U.card_subgroup_dvd_card
    rw [Nat.card_perm, Nat.card_fin] at hd
    rcases hn with hn | rfl | rfl | hn
    · have hfac : n.factorial ≤ 2 := by interval_cases n <;> decide +kernel
      have hc := N.card_le_card_group.trans ((Nat.le_of_dvd (Nat.factorial_pos n) hd).trans hfac)
      have hlog : Nat.log 2 (Nat.card N) ≤ 1 :=
        (Nat.log_mono_right hc).trans (by decide +kernel)
      exact ((normalGen_le_subgroup_rank N).trans ((rank_le_natLog_card N).trans hlog)).trans
        (by omega)
    · obtain ⟨k, hk⟩ := hU.exists_card_eq
      -- A 2-subgroup of the four-point symmetric group has order at most eight.
      have hk' : k ≤ 3 := by
        by_contra! h
        have hd' : 2 ^ 4 ∣ 2 ^ k := pow_dvd_pow 2 h
        rw [← hk] at hd'
        exact (by decide +kernel : ¬ 2 ^ 4 ∣ (4 : ℕ).factorial) (hd'.trans hd)
      have hc := N.card_le_card_group
      rw [hk] at hc
      have hlog : Nat.log 2 (Nat.card N) ≤ k :=
        (Nat.log_mono_right hc).trans_eq (Nat.log_pow (by decide +kernel) _)
      exact (normalGen_le_subgroup_rank N).trans ((rank_le_natLog_card N).trans (hlog.trans hk'))
    · exact normalGenerationNumber_le_four_of_degree_eight hU
        (fun x y => by
          obtain ⟨g, hg⟩ := exists_smul_eq U x y
          exact ⟨g.val, g.property, hg⟩) N
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
        (by rw [Nat.card_fin]; omega) htrans hU (Fin (n / 2)) (by simp)
      let : IsPretransitive C.blockPerm.range (Fin (n / 2)) := hC
      by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
      · let : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
        obtain ⟨k, hk⟩ := binary_transitive_card_eq_two_pow hB (X := Fin (n / 2))
        have hk' : 3 ≤ k := (Nat.pow_le_pow_iff_right (by decide +kernel : 1 < (2 : ℕ))).mp
          (by rw [← hk, Nat.card_fin]; omega)
        have hcard : n = 2 * 2 ^ k := by simpa only [Nat.card_fin, hk] using C.card_eq
        rw [div_four_eq_two_pow_pred (by omega) hcard]
        exact (C.normalGenerationNumber_le_choose_half_add hU hC hsq k hk N).trans
          (choose_middle_add_le_two_pow_pred_add_two hk')
      · let M := N.map C.blockPerm.rangeRestrict
        let : M.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
        have himage := ih (n / 2) (by omega) C.blockPerm.range hB hC M
        have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC
          (not_forall.mp hsq) N
        rw [Nat.card_fin] at hbound
        change normalGenerationNumber N ≤ n / 2 / 4 + normalGenerationNumber M at hbound
        omega

/-- Every normal subgroup of a transitive 2-subgroup of the permutations of a finite set
has normal generation number at most a quarter of the degree, rounded down, plus two. -/
theorem normalGenerationNumber_le_card_div_four_add_two {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card X / 4 + 2 :=
  normalGenerationNumber_le_of_numbered hU htrans rfl N
    (normalGenerationNumber_le_div_four_add_two_fin (Nat.card X))

/-- If every normal subgroup of a transitive 2-group of degree 64 has at most 16 normal
generators, the quarter bound holds for all finite transitive 2-groups of degree at least 64. -/
theorem normalGenerationNumber_le_card_div_four_of_degree_sixtyFour {X : Type*} [Finite X]
    (h64 : ∀ (V : Subgroup (Perm (Fin 64))), IsPGroup 2 V → IsPretransitive V (Fin 64) →
      ∀ (M : Subgroup V) [M.Normal], normalGenerationNumber M ≤ 16)
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : 64 ≤ Nat.card X) (N : Subgroup U) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card X / 4 := by
  apply normalGenerationNumber_le_of_numbered hU htrans rfl N
  generalize Nat.card X = n at hX ⊢
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hV htrans M hM
    by_cases hn : n = 64
    · subst n
      exact h64 V hV htrans M
    let : IsPretransitive V (Fin n) := htrans
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨j, hj⟩ := binary_transitive_card_eq_two_pow hV (X := Fin n)
    rw [Nat.card_fin] at hj
    have hj' : 7 ≤ j := (Nat.pow_lt_pow_iff_right (by decide +kernel : 1 < (2 : ℕ))).mp
      (by rw [← hj]; omega)
    have hn' : 128 ≤ n := hj ▸ Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) hj'
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
      (by rw [Nat.card_fin]; omega) htrans hV (Fin (n / 2)) (by simp)
    let : IsPretransitive C.blockPerm.range (Fin (n / 2)) := hC
    by_cases hsq : ∀ u : V, C.blockPerm u ^ 2 = 1
    · let : Nonempty (Fin (n / 2)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨k, hk⟩ := binary_transitive_card_eq_two_pow hB (X := Fin (n / 2))
      have hk' : 5 ≤ k := (Nat.pow_le_pow_iff_right (by decide +kernel : 1 < (2 : ℕ))).mp
        (by rw [← hk, Nat.card_fin]; omega)
      have hcard : n = 2 * 2 ^ k := by simpa only [Nat.card_fin, hk] using C.card_eq
      rw [div_four_eq_two_pow_pred (by omega) hcard]
      exact (C.normalGenerationNumber_le_choose_half_add hV hC hsq k hk M).trans
        (choose_middle_add_le_two_pow_pred hk')
    · let P := M.map C.blockPerm.rangeRestrict
      let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
      have himage := ih (n / 2) (by omega) (by omega) C.blockPerm.range hB hC P
      have hbound := C.normalGenerationNumber_le_card_div_four_add_map hV hC
        (not_forall.mp hsq) M
      rw [Nat.card_fin] at hbound
      change normalGenerationNumber M ≤ n / 2 / 4 + normalGenerationNumber P at hbound
      omega

end Erdos1162
