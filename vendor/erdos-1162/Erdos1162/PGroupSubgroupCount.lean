module

public import Erdos1162.PGroupGeneratingTuples
public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.SetLike.Fintype

/-!
# Subgroup counts in p-groups

Generating tuples of distinct subgroups are disjoint (`card_subgroup_family_mul_le_tuples`), so a
group of order `p^a` has at most `p^⌊(a+1)²/4⌋` subgroups of each order `p^b`
(`card_subgroups_prime_power_order_le`), and a `p`-group of order at most `p^a` has at most
`(a+1)p^⌊(a+1)²/4⌋` subgroups (`card_subgroups_pGroup_le_of_card_le`). Choosing a Sylow overgroup
for each, `primeSubgroupCount_quadratic_le` bounds the `p`-subgroups of a finite group `G` whose
Sylow `p`-subgroups have order at most `p^a` by `|G|` times this quantity.
-/

public section

namespace Erdos1162

/-- The product of two complementary exponents is largest at the middle ranks. -/
private theorem rank_product_le_quarter_sq (a b : ℕ) (hb : b ≤ a + 1) :
    b * (a + 1 - b) ≤ (a + 1) ^ 2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  simpa only [Nat.add_sub_of_le hb, mul_assoc, mul_left_comm, mul_comm] using
    four_mul_le_sq_add b (a + 1 - b)

/-- Cancelling the generating-tuple multiplicity bounds each subgroup order class. -/
theorem rank_count_le_quarter_sq_pow {p a b N : ℕ} (hp : 0 < p) (hb : b ≤ a)
    (h : N * p ^ (b * (b - 1)) ≤ p ^ (a * b)) :
    N ≤ p ^ ((a + 1) ^ 2 / 4) := by
  have he : b * (a + 1 - b) + b * (b - 1) = a * b := by
    rcases b with _ | b
    · simp
    · rw [← Nat.mul_add, Nat.mul_comm a]
      congr 1
      omega
  rw [← he, pow_add] at h
  exact (Nat.le_of_mul_le_mul_right h (Nat.pow_pos hp)).trans
    (Nat.pow_le_pow_right hp (rank_product_le_quarter_sq a b (by omega)))

/-- Generating tuples for distinct subgroups are disjoint. A uniform lower bound on
the number of generating tuples per subgroup bounds any family of subgroups. -/
theorem card_subgroup_family_mul_le_tuples {G : Type*} [Group G] [Finite G]
    (P : Subgroup G → Prop) (b M : ℕ)
    (hlower : ∀ H, P H → M ≤ Nat.card {f : Fin b → H // Subgroup.closure (Set.range f) = ⊤}) :
    Nat.card {H // P H} * M ≤ (Nat.card G) ^ b := by
  classical
  let A := {H : Subgroup G // P H}
  let T (H : A) := {f : Fin b → H.val // Subgroup.closure (Set.range f) = ⊤}
  let encode (x : Σ H, T H) : Fin b → G := x.1.val.subtype ∘ x.2.val
  have he (x : Σ H, T H) : Subgroup.closure (Set.range (encode x)) = x.1.val := by
    change Subgroup.closure (Set.range (x.1.val.subtype ∘ x.2.val)) = _
    rw [Set.range_comp, ← MonoidHom.map_closure, x.2.2,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hinj : Function.Injective encode := by
    rintro ⟨H, f⟩ ⟨K, g⟩ h
    have hHK : H = K := Subtype.ext <| (he ⟨H, f⟩).symm.trans
      ((congrArg (fun v => Subgroup.closure (Set.range v)) h).trans (he ⟨K, g⟩))
    subst K
    have hfg : f = g := Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
    subst g
    rfl
  let := Fintype.ofFinite A
  calc
    _ = ∑ _ : A, M := by simp [← Nat.card_eq_fintype_card, A]
    _ ≤ ∑ H : A, Nat.card (T H) :=
      Finset.sum_le_sum fun H _ => hlower H.val H.property
    _ = Nat.card (Σ H, T H) := Nat.card_sigma.symm
    _ ≤ Nat.card (Fin b → G) := Nat.card_le_card_of_injective encode hinj
    _ = (Nat.card G) ^ b := by rw [Nat.card_fun, Nat.card_fin]

/-- A common bound for the number of subgroups of any specified order in a p-group. -/
theorem card_subgroups_prime_power_order_le {G : Type*} [Group G] [Finite G]
    (p a b : ℕ) (hp : p.Prime) (hG : Nat.card G = p ^ a) (hb : b ≤ a) :
    Nat.card {H : Subgroup G // Nat.card H = p ^ b} ≤ p ^ ((a + 1) ^ 2 / 4) := by
  apply rank_count_le_quarter_sq_pow hp.pos hb
  rw [pow_mul p a b, ← hG]
  exact card_subgroup_family_mul_le_tuples (fun H : Subgroup G => Nat.card H = p ^ b)
    b _ (fun _ h => generatingTuples_card_lower hp h)

/-- Count subgroups of a finite p-group by the possible powers of p occurring as their orders. -/
theorem card_subgroups_pGroup_le {P : Type*} [Group P] [Finite P]
    (p a : ℕ) [hp : Fact p.Prime] (hcard : Nat.card P = p ^ a) :
    Nat.card (Subgroup P) ≤ (a + 1) * p ^ ((a + 1) ^ 2 / 4) := by
  classical
  let A (b : Fin (a + 1)) := {H : Subgroup P // Nat.card H = p ^ b.val}
  let forget (x : Σ b, A b) := x.2.val
  have hs : Function.Surjective forget := by
    intro H
    obtain ⟨b, hb⟩ := ((IsPGroup.of_card hcard).to_subgroup H).exists_card_eq
    have hle : b ≤ a := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
      (hb ▸ hcard ▸ H.card_le_card_group)
    exact ⟨⟨⟨b, by omega⟩, H, hb⟩, rfl⟩
  calc
    _ ≤ Nat.card (Σ b, A b) := Nat.card_le_card_of_surjective forget hs
    _ = ∑ b, Nat.card (A b) := Nat.card_sigma
    _ ≤ ∑ _ : Fin (a + 1), p ^ ((a + 1) ^ 2 / 4) :=
      Finset.sum_le_sum fun b _ => card_subgroups_prime_power_order_le p a b hp.out hcard (by omega)
    _ = _ := by simp

/-- The same estimate applies when only an upper bound on the p-group order is available. -/
theorem card_subgroups_pGroup_le_of_card_le {P : Type*} [Group P] [Finite P]
    (p a : ℕ) [hp : Fact p.Prime] (hP : IsPGroup p P) (horder : Nat.card P ≤ p ^ a) :
    Nat.card (Subgroup P) ≤ (a + 1) * p ^ ((a + 1) ^ 2 / 4) := by
  obtain ⟨b, hb⟩ := hP.exists_card_eq
  have hba : b ≤ a := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hb ▸ horder)
  apply (card_subgroups_pGroup_le p b hb).trans
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp.out.pos
    (Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)))

/-- Count all p-subgroups by choosing one Sylow overgroup for each. -/
theorem primeSubgroupCount_quadratic_le {G : Type*} [Group G] [Finite G]
    (p a : ℕ) [hp : Fact p.Prime] (horder : ∀ P : Sylow p G, Nat.card P ≤ p ^ a) :
    Nat.card {H : Subgroup G // IsPGroup p H} ≤
      Nat.card G * ((a + 1) * p ^ ((a + 1) ^ 2 / 4)) := by
  classical
  let A := {H : Subgroup G // IsPGroup p H}
  let chooseSylow (H : A) := H.property.exists_le_sylow.choose
  have hle (H : A) : H.val ≤ chooseSylow H := H.property.exists_le_sylow.choose_spec
  let over (P : Sylow p G) := {H : Subgroup G // H ≤ (P : Subgroup G)}
  let encode (H : A) : Σ P, over P := ⟨chooseSylow H, H.val, hle H⟩
  have hinj : Function.Injective encode := fun _ _ he => Subtype.ext (congrArg (fun x => x.2.val) he)
  have hSylow : Nat.card (Sylow p G) ≤ Nat.card G := by
    let P : Sylow p G := Classical.choice inferInstance
    rw [P.card_eq_index_normalizer]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)
  let := Fintype.ofFinite (Sylow p G)
  calc
    _ ≤ Nat.card (Σ P, over P) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ P, Nat.card (over P) := Nat.card_sigma
    _ ≤ ∑ _ : Sylow p G, ((a + 1) * p ^ ((a + 1) ^ 2 / 4)) := by
      apply Finset.sum_le_sum
      intro P _
      rw [show Nat.card (over P) = Nat.card (Subgroup P) from
        Nat.card_congr (Subgroup.MapSubtype.orderIso (P : Subgroup G)).symm.toEquiv]
      exact card_subgroups_pGroup_le_of_card_le p a P.isPGroup' (horder P)
    _ ≤ _ := by
      simpa [← Nat.card_eq_fintype_card] using
        Nat.mul_le_mul_right ((a + 1) * p ^ ((a + 1) ^ 2 / 4)) hSylow

end Erdos1162
