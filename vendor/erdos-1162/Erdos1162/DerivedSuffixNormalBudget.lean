module

public import Erdos1162.BinaryPositiveEpimorphism
public import Erdos1162.AbelianQuotientWord
public import Erdos1162.SupportedSubgroup
public import Erdos1162.SupportFiltration
public import Erdos1162.CommutatorNormalGeneration
public import Erdos1162.NormalGenerationNumber
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quarter bound for normal subgroups of the derived tail

For a subdirect product `A ≤ ∏ V i` of finite groups, a normal subgroup `N` needs at most the sum
over `i` of the normal generation numbers of the `i`-th projections of its parts supported on the
coordinates up to `i` (`normalGen_le_sum_prefix_images`). If each `V i` is a quotient of a
transitive `2`-subgroup of `S_{n_i}` and `N ≤ [A, A]` is trivial on the coordinates in `T`, then `N`
needs at most `dependentWidth V n T / 4` normal generators, a quarter of the sum of `n_i` over the
nonabelian `V i` with `i ∉ T` (`derived_tail_normalGen_le_quarter`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators

namespace Erdos1162.BinaryPositiveEpimorphism


private theorem derived_normalGen_quotient_le_quarter {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive G (Fin n)]
    (hG : IsPGroup 2 G) {Q : Type} [Group Q] [Finite Q]
    (q : G →* Q) (hq : Function.Surjective q) (D : Subgroup Q) [D.Normal]
    (hD : D ≤ commutator Q) : normalGenerationNumber D ≤ n / 4 := by
  let K := D.comap q ⊓ commutator G
  let : (D.comap q).Normal := (inferInstance : D.Normal).comap q
  let : K.Normal := inferInstance
  have hK : K.map q = D := by
    apply le_antisymm
    · exact Subgroup.map_le_iff_le_comap.mpr inf_le_left
    · intro x hx
      have h : x ∈ (commutator G).map q :=
        (map_commutator_of_surjective hq).symm ▸ hD hx
      obtain ⟨y, hy, hxy⟩ := h
      have hy' : q y ∈ D := hxy.symm ▸ hx
      exact ⟨y, ⟨hy', hy⟩, hxy⟩
  rw [← hK]
  apply (normalGenerationNumber_map_le q hq K).trans
  simpa only [Nat.card_fin] using
    normalGenerationNumber_le_card_div_four_of_le_commutator
      (U := G) inferInstance hG (N := K) inf_le_right

variable {t : ℕ} (V : Fin t → Type) [∀ i, Group (V i)]

def dependentWeight (n : Fin t → ℕ) (T : Finset (Fin t)) (i : Fin t) : ℕ :=
  if i ∈ T ∨ AbelianQuotientWord.IsAbelian V i then 0 else n i

/-- The physical width used by nonabelian quotient columns outside the full projected tail. -/
def dependentWidth (n : Fin t → ℕ) (T : Finset (Fin t)) : ℕ := ∑ i, dependentWeight V n T i

theorem dependentWidth_le_total (n : Fin t → ℕ) (T : Finset (Fin t)) :
    dependentWidth V n T ≤ ∑ i, n i := by
  unfold dependentWidth
  apply Finset.sum_le_sum
  intro i _
  unfold dependentWeight
  split_ifs <;> omega

variable [∀ i, Finite (V i)]

/-- Normal generators of the images along the original prefixes bound the
ambient normal generator number. -/
theorem normalGen_le_sum_prefix_images (A : Subgroup (∀ i, V i))
    (hA : ∀ i, Function.Surjective (fun a : A => a.val i))
    (N : Subgroup A) [N.Normal] :
    normalGenerationNumber N ≤ ∑ i, normalGenerationNumber ((N ⊓ supportFiltration A (i.val + 1)).map (coordinateProjection A i)) := by
  let K (m : ℕ) := N ⊓ supportFiltration A m
  let (m : ℕ) : (K m).Normal := inferInstance
  let w (i : Fin t) := normalGenerationNumber ((K (i.val + 1)).map (coordinateProjection A i))
  have hstep (i : Fin t) : normalGenerationNumber (K (i.val + 1)) ≤ normalGenerationNumber (K i.val) + w i := by
    let f := coordinateProjection A i
    have hf : Function.Surjective f := hA i
    have hker : K (i.val + 1) ⊓ f.ker = K i.val := by
      change (N ⊓ supportFiltration A (i.val + 1)) ⊓ (coordinateProjection A i).ker =
        N ⊓ supportFiltration A i.val
      rw [inf_assoc, supportFiltration_succ_inf_ker]
    exact normalGenerationNumber_le_add_of_le f hf (K (i.val + 1))
      (hker ▸ le_rfl) le_rfl
  have hprefix (m : ℕ) (hm : m ≤ t) :
      normalGenerationNumber (K m) ≤ ∑ j ∈ Finset.range m, if hj : j < t then w ⟨j, hj⟩ else 0 := by
    induction m with
    | zero => simp [K, supportFiltration_zero, normalGenerationNumber_bot]
    | succ m ih =>
      have hmt : m < t := Nat.lt_of_succ_le hm
      rw [Finset.sum_range_succ, dite_eq_left hmt]
      exact (hstep ⟨m, hmt⟩).trans (Nat.add_le_add_right (ih hmt.le) _)
  have hcount := hprefix t le_rfl
  rw [show K t = N by simp [K, supportFiltration_eq_top_of_le A le_rfl], ← Finset.sum_fin_eq_sum_range] at hcount
  exact hcount

/-- Every normal subgroup of the actual derived projection kernel has a
quarter bound on the widths of the dependent nonabelian columns. -/
theorem derived_tail_normalGen_le_quarter (n : Fin t → ℕ)
    (G : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hG : ∀ i, IsPGroup 2 (G i))
    (htrans : ∀ i, MulAction.IsPretransitive (G i) (Fin (n i)))
    (q : ∀ i, G i →* V i) (hq : ∀ i, Function.Surjective (q i))
    (A : Subgroup (∀ i, V i)) (hA : ∀ i, Function.Surjective (fun a : A => a.val i))
    (T : Finset (Fin t)) (N : Subgroup A) [N.Normal]
    (hN : N ≤ commutator A ⊓ (finsetRestrictHom V A T).ker) :
    normalGenerationNumber N ≤ dependentWidth V n T / 4 := by
  let K (m : ℕ) := N ⊓ supportFiltration A m
  let (m : ℕ) : (K m).Normal := inferInstance
  let weight := dependentWeight V n T
  have hcost (i : Fin t) : normalGenerationNumber ((K (i.val + 1)).map (coordinateProjection A i)) ≤ weight i / 4 := by
    let f := coordinateProjection A i
    have hf : Function.Surjective f := hA i
    change normalGenerationNumber ((K (i.val + 1)).map f) ≤ _
    have hmap : (K (i.val + 1)).map f ≤ commutator (V i) := by
      have hle : K (i.val + 1) ≤ commutator A := inf_le_left.trans (hN.trans inf_le_left)
      exact (Subgroup.map_mono hle).trans_eq (map_commutator_of_surjective hf)
    have : ((K (i.val + 1)).map f).Normal := Subgroup.Normal.map inferInstance f hf
    by_cases hi : i ∈ T
    · have hbot : (K (i.val + 1)).map f = ⊥ := by
        apply (Subgroup.map_eq_bot_iff _).mpr
        intro x hx
        have ht : finsetRestrictHom V A T x = 1 := (hN hx.1).2
        exact congrFun ht ⟨i, hi⟩
      simp only [hbot, normalGenerationNumber_bot, Nat.zero_le]
    · by_cases hab : AbelianQuotientWord.IsAbelian V i
      · have hcomm : IsMulCommutative (V i) := IsMulCommutative.of_comm hab
        have hbot : (K (i.val + 1)).map f = ⊥ :=
          bot_unique (hmap.trans_eq ((commutator_eq_bot_iff _).mpr hcomm))
        simp only [hbot, normalGenerationNumber_bot, Nat.zero_le]
      · let : MulAction.IsPretransitive (G i) (Fin (n i)) := htrans i
        simpa only [weight, dependentWeight, hi, hab, or_self, ite_false] using
          derived_normalGen_quotient_le_quarter (G i) (hG i) (q i) (hq i) _ hmap
  apply (normalGen_le_sum_prefix_images V A hA N).trans
  apply (Finset.sum_le_sum fun i _ => hcost i).trans
  change (∑ i, weight i / 4) ≤ (∑ i, weight i) / 4
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _

end Erdos1162.BinaryPositiveEpimorphism
