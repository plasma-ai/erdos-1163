module

public import Erdos1162.OrbitDeletion
public import Erdos1162.PermutationSylow
public import Erdos1162.TransitiveGeneration
public import Erdos1162.TransitiveSubgroupCount
public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent

/-!
# Counting subgroups with a small local action

`card_permutation_subgroup_hom_le` bounds the homomorphisms from `J ≤ S_b` to a finite group `Q` by
`|Q|^(ω(|Q|) + b)`, where `ω(|Q|)` is the number of distinct prime factors of `|Q|`, using one Sylow
subgroup per prime. Hence `|OrbitQuotientMap J L| ≤ 2^(k(b + 2k))` when `|L| ≤ 2^k`
(`small_orbit_quotient_maps_le`), and `card_small_local_actions_le` bounds the number of subgroups
of `S_{b+w}` inducing a group of order at most `M ≤ 2^k` on `w` labelled points.
-/

@[expose] public section

open Equiv

namespace Erdos1162

local instance {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q] : Finite (G →* Q) :=
  Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem rank_permutation_sylow_le {b p : ℕ} [Fact p.Prime]
    (J : Subgroup (Perm (Fin b))) (P : Sylow p J) : Group.rank P ≤ b := by
  obtain ⟨S, hS⟩ := (P.isPGroup'.map J.subtype).exists_le_sylow
  let incl (x : P) : S := ⟨x.val.val, hS ⟨x.val, x.property, rfl⟩⟩
  have hi : Function.Injective incl := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun s : S => s.val) h))
  have hc := (Nat.card_le_card_of_injective incl hi).trans (card_permutation_sylow_le_two_pow b p S)
  exact (rank_le_natLog_card P).trans ((Nat.log_mono_right hc).trans_eq (Nat.log_pow (by decide) _))

private theorem card_hom_le_rank {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] :
    Nat.card (G →* Q) ≤ (Nat.card Q) ^ Group.rank G := by
  classical
  obtain ⟨S, hcard, hgen⟩ := Group.rank_spec G
  let restrict (f : G →* Q) (x : S) := f x
  have hi : Function.Injective restrict := by
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hgen (fun x hx => congrFun h ⟨x,hx⟩)
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hcard]
    using Nat.card_le_card_of_injective restrict hi

private theorem card_sylow_hom_le {b p : ℕ} [Fact p.Prime] (J : Subgroup (Perm (Fin b)))
    (P : Sylow p J) (Q : Type*) [Group Q] [Finite Q] :
    Nat.card (↥P →* Q) ≤ Nat.card Q * (p^(Nat.card Q).factorization p)^b := by
  classical
  let : Fintype (Sylow p Q) := Fintype.ofFinite _
  have lift (f : ↥P →* Q) : ∃ S : Sylow p Q, f.range ≤ S.toSubgroup :=
    (P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  let enc (f : ↥P →* Q) : Σ S : Sylow p Q, (↥P →* ↥S) :=
    ⟨(lift f).choose, f.codRestrict _ (fun x => (lift f).choose_spec ⟨x,rfl⟩)⟩
  let forget (z : Σ S : Sylow p Q, (↥P →* ↥S)) := z.1.toSubgroup.subtype.comp z.2
  have hi : Function.Injective enc := fun _ _ h => congrArg forget h
  let S : Sylow p Q := Classical.choice inferInstance
  have hcount := (Subgroup.normalizer (S : Set Q)).card_quotient_dvd_card
  rw [← S.card_eq_card_quotient_normalizer] at hcount
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Sylow p Q, (p^(Nat.card Q).factorization p)^b := by
      apply Finset.sum_le_sum
      intro T _
      apply card_hom_le_rank.trans
      rw [show Nat.card ↥T = p^(Nat.card Q).factorization p from T.card_eq_multiplicity]
      exact Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos _) (rank_permutation_sylow_le J P)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos hcount)

/-- Every map into Q is determined by its restrictions to one Sylow subgroup
for each prime dividing the order of Q. Each such restriction needs at most
b generators and has image in a Sylow subgroup of Q. The product of the
orders of those target Sylow subgroups is exactly the order of Q. -/
theorem card_permutation_subgroup_hom_le {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (Q : Type*) [Group Q] [Finite Q] :
    Nat.card (J →* Q) ≤ (Nat.card Q) ^ ((Nat.card Q).primeFactors.card + b) := by
  classical
  let primes := (Nat.card Q).primeFactors
  let P (p : ℕ) : Sylow p J := Classical.choice inferInstance
  let restrict (f : J →* Q) (p : primes) := f.comp (P p.val).toSubgroup.subtype
  have hi : Function.Injective restrict := by
    intro f g h
    let E := f.eqLocus g
    have htop : E = ⊤ := by
      apply Subgroup.index_eq_one.mp
      by_contra hn
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
      let : Fact p.Prime := ⟨hp⟩
      apply (P p).not_dvd_index (hd.trans (Subgroup.index_dvd_of_le (K := E) (H := (P p).toSubgroup) ?_))
      intro x hx
      change f x = g x
      by_cases hq : p ∣ Nat.card Q
      · exact DFunLike.congr_fun (congrFun h ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hq,Nat.card_pos.ne'⟩⟩) ⟨x,hx⟩
      · have trivial (a : J →* Q) : a x = 1 := by
          let A := (P p).toSubgroup.map a
          let y : A := ⟨a x, ⟨x,hx,rfl⟩⟩
          have hy : y = 1 := by
            by_contra hne
            obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp ((P p).isPGroup'.map a) y
            cases k with
            | zero => exact hne (orderOf_eq_one_iff.mp (by simpa using hk))
            | succ k =>
              exact hq ((hk ▸ dvd_pow_self p (Nat.succ_ne_zero k)).trans
                ((orderOf_dvd_natCard y).trans A.card_subgroup_dvd_card))
          exact congrArg Subtype.val hy
        rw [trivial f, trivial g]
    exact MonoidHom.ext fun x => (show x ∈ E from htop ▸ Subgroup.mem_top x)
  apply (Nat.card_le_card_of_injective restrict hi).trans
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ p : primes, Nat.card Q * (p.val^(Nat.card Q).factorization p.val)^b := by
      apply Finset.prod_le_prod' fun p _ => ?_
      let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      exact card_sylow_hom_le J (P p.val) Q
    _ = _ := by
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := Q)).ne'
      rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
      have he : (∏ p : primes, p.val^(Nat.card Q).factorization p.val) = Nat.card Q :=
        (Finset.prod_coe_sort primes (fun p => p^(Nat.card Q).factorization p)).trans hprod
      rw [Finset.prod_mul_distrib, Finset.prod_pow, he, pow_add]
      simp [primes]

private theorem natLog_card_le {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hk : Nat.card G ≤ 2^k) : Nat.log 2 (Nat.card G) ≤ k :=
  (Nat.log_mono_right hk).trans_eq (Nat.log_pow (by decide) _)

/-- Count every possible normal kernel and every epimorphism onto its quotient. -/
theorem small_orbit_quotient_maps_le {b k : ℕ} (J : Subgroup (Perm (Fin b)))
    (L : Type*) [Group L] [Finite L] (hk : Nat.card L ≤ 2^k) :
    Nat.card (OrbitQuotientMap J L) ≤ 2 ^ (k*(b+2*k)) := by
  classical
  let : Fintype {N : Subgroup L // N.Normal} := Fintype.ofFinite _
  have hr (N : Subgroup L) : Group.rank N ≤ k :=
    (rank_le_natLog_card N).trans (natLog_card_le ((Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card).trans hk))
  let enc (N : {N : Subgroup L // N.Normal}) : {N : Subgroup L // Group.rank N ≤ k} := ⟨N.val, hr N.val⟩
  have hN := (Nat.card_le_card_of_injective enc (fun _ _ h => Subtype.ext (congrArg (fun s : {N : Subgroup L // Group.rank N ≤ k} => s.val) h))).trans
    ((card_subgroup_rank_le_le_pow _ k).trans (Nat.pow_le_pow_left hk k))
  rw [OrbitQuotientMap, Nat.card_sigma]
  calc
    _ ≤ ∑ _ : {N : Subgroup L // N.Normal}, 2 ^ (k*(k+b)) := by
      apply Finset.sum_le_sum
      intro N _
      let := N.property
      let Q := L ⧸ N.val
      have hQ : Nat.card Q ≤ 2^k := (Nat.le_of_dvd Nat.card_pos N.val.card_quotient_dvd_card).trans hk
      have hp : (Nat.card Q).primeFactors.card ≤ k :=
        (List.toFinset_card_le _).trans ((primeFactors_length_le_log Nat.card_pos.ne').trans (natLog_card_le hQ))
      apply (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (card_permutation_subgroup_hom_le J Q |>.trans ?_)
      calc
        _ ≤ (2^k)^(k+b) := (Nat.pow_le_pow_left hQ _).trans (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right hp b))
        _ = _ := (pow_mul ..).symm
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      apply (Nat.mul_le_mul_right _ hN).trans_eq
      rw [← pow_mul, ← pow_add]
      congr 1
      ring

/-- The subgroup induces a group of order at most M on some w labelled points. -/
def HasSmallLocalAction {n : ℕ} (w M : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ L : Subgroup (Perm (Fin w)), Nat.card L ≤ M ∧ ∃ u, InducesLocalAction H u L

/-- Count all choices of labels, local groups, quotient maps and exterior groups.
The bound applies also when the specified support is a union of orbits. -/
theorem card_small_local_actions_le (b w k M : ℕ) (hM : M ≤ 2^k) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // HasSmallLocalAction w M H} ≤
      (b+w).descFactorial w * (w.factorial^k * 2^(k*(b+2*k))) * Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let T := {L : Subgroup (Perm (Fin w)) // Nat.card L ≤ M}
  let A (t : T) := {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u t.val}
  let mark (H : {H : Subgroup (Perm (Fin (b+w))) // HasSmallLocalAction w M H}) : Σ t : T, A t :=
    ⟨⟨H.property.choose, H.property.choose_spec.1⟩, H.val, H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun _ _ h => Subtype.ext (congrArg (fun x : Σ t : T, A t => x.2.val) h)
  let enc (t : T) : {L : Subgroup (Perm (Fin w)) // Group.rank L ≤ k} :=
    ⟨t.val, (rank_le_natLog_card t.val).trans (natLog_card_le (t.property.trans hM))⟩
  have he : Function.Injective enc := fun _ _ h =>
    Subtype.ext (congrArg (fun t : {L : Subgroup (Perm (Fin w)) // Group.rank L ≤ k} => t.val) h)
  have hc : Nat.card T ≤ w.factorial ^ k := by
    simpa only [Nat.card_perm, Nat.card_fin] using (Nat.card_le_card_of_injective enc he).trans (card_subgroup_rank_le_le_pow _ k)
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  let D := (b+w).descFactorial w * (Nat.card (Subgroup (Perm (Fin b))) * 2^(k*(b+2*k)))
  calc
    _ ≤ ∑ _ : T, D := by
      apply Finset.sum_le_sum
      intro t _
      apply (card_subgroups_with_local_action_le_sum b w t.val).trans
      apply Nat.mul_le_mul_left
      apply (Finset.sum_le_sum (fun J _ => small_orbit_quotient_maps_le J t.val (t.property.trans hM))).trans_eq
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      apply (Nat.mul_le_mul_right D hc).trans_eq
      dsimp [D]
      ring

end Erdos1162
