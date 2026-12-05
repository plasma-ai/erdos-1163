module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Support families of 3-cycles

Five or more distinct triples whose pairwise intersections have at least two points share a common
pair (`exists_common_pair_of_card_three`). If `σ` is a 3-cycle and `(σ τ) ^ 2 = 1`, then `τ` moves
at least two points of the support of `σ` (`inter_support_card_ge_two_of_mul_sq_eq_one`). These
facts serve the description of automorphisms of alternating groups.
-/

public section

namespace Erdos1163

/-- Five or more distinct triples with pairwise intersections of size at least
two have a pair common to all the triples. -/
theorem exists_common_pair_of_card_three {ι α : Type*} [Finite ι] [DecidableEq α]
    (S : ι → Finset α) (hι : 5 ≤ Nat.card ι) (hcard : ∀ i, (S i).card = 3)
    (hinj : Function.Injective S) (hinter : ∀ ⦃i j⦄, i ≠ j → 2 ≤ (S i ∩ S j).card) :
    ∃ A : Finset α, A.card = 2 ∧ ∀ i, A ⊆ S i := by
  classical
  have hpair (i j : ι) : 2 ≤ (S i ∩ S j).card := by
    by_cases h : i = j
    · subst j
      simp [hcard]
    · exact hinter h
  have : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let A := S i ∩ S j
  let U := S i ∪ S j
  have hA : A.card = 2 := by
    have hi : A ⊆ S i := Finset.inter_subset_left
    have hj : A ⊆ S j := Finset.inter_subset_right
    have hlt : A.card < 3 := by
      by_contra! hle
      have hei := Finset.eq_of_subset_of_card_le hi ((hcard i).le.trans hle)
      have hej := Finset.eq_of_subset_of_card_le hj ((hcard j).le.trans hle)
      exact hij (hinj (hei.symm.trans hej))
    have hge := hpair i j
    change 2 ≤ A.card at hge
    omega
  have hU : U.card = 4 := by
    change (S i ∪ S j).card = 4
    rw [Finset.card_union, hcard, hcard, show (S i ∩ S j).card = 2 from hA]
  have hA_sub : A ⊆ U := Finset.inter_subset_left.trans Finset.subset_union_left
  have hmiss (k : ι) (hk : ¬ A ⊆ S k) : (S k ∩ A).card ≤ 1 := by
    by_contra! hlarge
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (show A.card ≤
      (S k ∩ A).card by omega)
    exact hk (he ▸ Finset.inter_subset_left)
  have hinside (k : ι) (hk : ¬ A ⊆ S k) : S k ⊆ U := by
    have hsum := Finset.card_union_add_card_inter (S k ∩ S i) (S k ∩ S j)
    have he : (S k ∩ S i) ∩ (S k ∩ S j) = S k ∩ A := by
      ext x
      simp [A, and_left_comm]
    rw [he, ← Finset.inter_union_distrib_left] at hsum
    change (S k ∩ U).card + (S k ∩ A).card = _ at hsum
    have hi := hpair k i
    have hj := hpair k j
    have hm := hmiss k hk
    have he' := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (show (S k).card ≤
      (S k ∩ U).card by specialize hcard k; omega)
    exact he' ▸ Finset.inter_subset_right
  refine ⟨A, hA, ?_⟩
  by_contra! h
  obtain ⟨k, hk⟩ := h
  have hall (l : ι) : S l ⊆ U := by
    by_cases hl : A ⊆ S l
    · by_contra hnot
      have hcap : S l ∩ U = A := by
        apply (Finset.eq_of_subset_of_card_le (Finset.subset_inter hl hA_sub) ?_).symm
        by_contra! hlarge
        have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (show (S l).card ≤
          (S l ∩ U).card by specialize hcard l; omega)
        exact hnot (he ▸ Finset.inter_subset_right)
      have hsub : S k ∩ S l ⊆ S k ∩ A := by
        rw [← hcap]
        intro x hx
        have hx' := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_inter.mpr ⟨hx'.2, hinside k hk hx'.1⟩⟩
      have hle := Finset.card_le_card hsub
      have hm := hmiss k hk
      have hge := hpair k l
      omega
    · exact hinside l hl
  let f (l : ι) : U.powersetCard 3 := ⟨S l, Finset.mem_powersetCard.mpr ⟨hall l, hcard l⟩⟩
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Subtype.val h)
  have hbound := Nat.card_le_card_of_injective f hf
  have hc : Nat.card (U.powersetCard 3) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, hU]
    decide
  omega

/-- If the product of a three-cycle and a permutation squares to the identity,
at least two points of the cycle are moved by the permutation. -/
theorem inter_support_card_ge_two_of_mul_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} (hσ : σ.IsThreeCycle) (h : (σ * τ) ^ 2 = 1) :
    2 ≤ (σ.support ∩ τ.support).card := by
  by_contra! hsmall
  have hdiff : 1 < (σ.support \ τ.support).card := by
    rw [Finset.card_sdiff, Finset.inter_comm, hσ.card_support]
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp hdiff
  obtain ⟨hxσ, hxτ⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyσ, hyτ⟩ := Finset.mem_sdiff.mp hy
  have hstep (z : α) (hzσ : z ∈ σ.support) (hzτ : z ∉ τ.support)
      (hσzτ : σ z ∉ τ.support) : False := by
    have hfix := congrArg (fun π : Equiv.Perm α => π z) h
    rw [pow_two] at hfix
    change σ (τ (σ (τ z))) = z at hfix
    rw [Equiv.Perm.notMem_support.mp hzτ, Equiv.Perm.notMem_support.mp hσzτ] at hfix
    have hn := hσ.nodup_iff_mem_support.mpr hzσ
    exact (List.nodup_cons.mp hn).1 (by simp [hfix])
  have hy' := hyσ
  rw [hσ.support_eq_iff_mem_support.mpr hxσ] at hy'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with he | he | he
  · exact hxy he.symm
  · exact hstep x hxσ hxτ (he ▸ hyτ)
  · have hcube : σ ^ 3 = 1 := hσ.orderOf ▸ pow_orderOf_eq_one σ
    have hfix := congrArg (fun π : Equiv.Perm α => π x) hcube
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hfix
    exact hstep y hyσ hyτ (by rwa [he, hfix])

end Erdos1163
