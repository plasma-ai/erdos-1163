module

public import Erdos1162.BoundedSemisimpleWreathOrbit
public import Erdos1162.RelativeWreathCensus

/-!
# Bounded-order wreath orbit comparison

Assume `BoundedCommutativeWreathOrbitStep`. For positive integers `B` and `m`,
`bounded_wreath_orbit_comparison` gives an integer `M > 0` valid for all sufficiently large `s` and
embeddings of `A` into `D ≀ Q` that surject onto the transitive top `Q` of degree `s` and are
surjective on block stabilizers. If `|D| ≤ B` and `M · rank A ≤ s`, then
`|OrbitQuotientMap J A| ≤ 2^⌊s(s+b)/m⌋ · |OrbitQuotientMap J Q|` for every `J ≤ S_b`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv Filter MulAction WreathProduct

/-- An elementary local step counts lifts over the actual compressed range
when the compressed source has small rank relative to the block count. -/
def BoundedCommutativeWreathOrbitStep : Prop :=
  ∀ B m : ℕ, 0 < m → ∃ M : ℕ, 0 < M ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
        (∀ K : Subgroup D, K.Normal → K ≤ N → K = ⊥ ∨ K = N) → IsMulCommutative N →
        M*Group.rank ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range ≤ s →
        ∀ b (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J A) ≤ 2^(s*(s+b)/m) *
            Nat.card (OrbitQuotientMap J ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range)

private theorem exists_nontrivial_minimal_normal (D : Type) [Group D] [Finite D] [Nontrivial D] :
    ∃ N : Subgroup D, N.Normal ∧ N ≠ ⊥ ∧
      ∀ K : Subgroup D, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
  classical
  let S : Set (Subgroup D) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,hN,hmin⟩ := S.toFinite.exists_minimal (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  refine ⟨N,hN.1,hN.2,fun K hK hKN => ?_⟩
  by_cases h : K = ⊥
  · exact Or.inl h
  · exact Or.inr (le_antisymm hKN (hmin ⟨hK,h⟩ hKN))

/-- Iterating the elementary and semisimple steps on the actual compressed
ranges gives the bounded-order wreath comparison. -/
theorem bounded_wreath_orbit_comparison
    (hComm : BoundedCommutativeWreathOrbitStep) (B m : ℕ) (hB : 0 < B) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ s : ℕ in atTop,
      ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
        (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
        Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
        Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
        M*Group.rank A ≤ s → ∀ b (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J A) ≤ 2^(s*(s+b)/m) * Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨M,hM,hComm⟩ := hComm B (m*B) (Nat.mul_pos hm hB)
  refine ⟨M,hM,?_⟩
  filter_upwards [hComm,bounded_semisimple_wreath_budget B (m*B) (Nat.mul_pos hm hB)] with s hc hb
  have main (n : ℕ) :
      ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
        (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
        Nat.card D = n → n ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
        Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
        M*Group.rank A ≤ s → ∀ b (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J A) ≤ 2^(n*(s*(s+b)/(m*B))) *
            Nat.card (OrbitQuotientMap J Q) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A D _ _ _ _ Q htrans hD hn ρ hρ htop hfull hRank b J
      rcases subsingleton_or_nontrivial D with hsub | hnon
      · let := hsub
        let f := rightHom.comp ρ
        have hf : Function.Injective f := by
          intro a b h
          apply hρ
          exact SemidirectProduct.ext (Subsingleton.elim _ _) h
        rw [orbit_quotient_maps_congr J (MulEquiv.ofBijective f ⟨hf,htop⟩)]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      · let := hnon
        obtain ⟨N,hN,hNb,hmin⟩ := exists_nontrivial_minimal_normal D
        let := hN
        let φ := QuotientGroup.mk' N
        let f := (WreathProduct.map φ).comp ρ
        have hlt : Nat.card (D ⧸ N) < n := by
          rw [← hD,← N.index_eq_card,← N.index_mul_card]
          exact lt_mul_of_one_lt_right (by rw [N.index_eq_card]; exact Nat.card_pos)
            (N.one_lt_card_iff_ne_bot.mpr hNb)
        have hNextTop : Function.Surjective (rightHom.comp f.range.subtype) := by
          intro q
          obtain ⟨a,ha⟩ := htop q
          exact ⟨f.rangeRestrict a,ha⟩
        have hNextFull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype :=
          (hfull.map_comp (QuotientGroup.mk'_surjective N)).range_subtype
        have hRankNext : M*Group.rank f.range ≤ s :=
          (Nat.mul_le_mul_left M
            (Group.rank_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective)).trans hRank
        let z := s*(s+b)/(m*B)
        have hstep : Nat.card (OrbitQuotientMap J A) ≤
            2^z * Nat.card (OrbitQuotientMap J f.range) := by
          by_cases hab : IsMulCommutative N
          · exact hc A D Q htrans (hD.le.trans hn) ρ hρ htop hfull N hNb hmin hab hRankNext b J
          · obtain ⟨C⟩ := nonempty_directPowerDecomposition_of_minimal N hab hmin
            have he : φ.ker = N := QuotientGroup.ker_mk' N
            let C' : DirectPowerDecomposition φ.ker :=
              { n := C.n
                n_pos := C.n_pos
                T := C.T
                equiv := (MulEquiv.subgroupCongr he).trans C.equiv }
            have horder : Nat.card φ.ker ≤ B := φ.ker.card_le_card_group.trans (hD.le.trans hn)
            have h := bounded_wreath_semisimple_compression_maps_le ρ φ hρ hfull C' horder J
            rw [Nat.card_fin] at h
            exact h.trans (Nat.mul_le_mul_right _ (hb b))
        have hNext := ih (Nat.card (D ⧸ N)) hlt f.range (D ⧸ N) Q htrans rfl
          (hlt.le.trans hn) f.range.subtype Subtype.val_injective hNextTop hNextFull hRankNext b J
        calc
          _ ≤ 2^z * Nat.card (OrbitQuotientMap J f.range) := hstep
          _ ≤ 2^z * (2^(Nat.card (D ⧸ N)*z)*Nat.card (OrbitQuotientMap J Q)) :=
            Nat.mul_le_mul_left _ hNext
          _ ≤ _ := by
            rw [← mul_assoc,← pow_add]
            apply Nat.mul_le_mul_right
            apply Nat.pow_le_pow_right (by decide)
            rw [Nat.add_comm z,← Nat.succ_mul]
            exact Nat.mul_le_mul_right z hlt
  intro A D _ _ _ _ Q ht hD ρ hρ htop hfull hRank b J
  apply (main (Nat.card D) A D Q ht rfl hD ρ hρ htop hfull hRank b J).trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hm).mpr
  let z := s*(s+b)/(m*B)
  calc
    Nat.card D*z*m ≤ B*z*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD)
    _ = z*(m*B) := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _

end Erdos1162

/-- info: 'Erdos1162.bounded_wreath_orbit_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_wreath_orbit_comparison
