module

public import Erdos1163.AlternatingSectionLabels
import Erdos1163.AlternatingSecondIndex
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum

/-!
# Lifting prime cycles from large alternating images

There is a threshold `N` such that if `J ≤ Perm X` maps to `Perm Y` with range containing `Alt(Y)`,
`|Y| ≥ N` and `8*|X| < |Y|²`, then every integer `Q ≥ 2` with `⌊|X|/|Y|⌋ ≤ Q` and `2*Q ≤ |Y|` admits
a prime `Q < p ≤ 2*Q` and an element of `J` of order `p` moving exactly `p*b` points for some
`b ≤ Q` (`exists_threshold_small_prime_order_of_large_alternating_image`). The proof uses a prime
cycle in an alternating section on the labels.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

private theorem exists_small_prime_order_of_alternating_image {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {J : Subgroup (Perm X)}
    (f : J →* Perm Y) (hAlt : alternatingGroup Y ≤ f.range) (hY : 3 ≤ Nat.card Y)
    {Q : ℕ} (hQ : 2 ≤ Q) (hQlower : Nat.card X / Nat.card Y ≤ Q) (hQupper : 2 * Q ≤ Nat.card Y)
    (hindex : ∀ K : Subgroup (alternatingGroup Y), K ≠ ⊤ → K.index ≤ Nat.card X →
      ∃ y : Y, K = stabilizer (alternatingGroup Y) y) :
    ∃ p b : ℕ, p.Prime ∧ Q < p ∧ p ≤ 2 * Q ∧ b ≤ Q ∧
      ∃ a : J, orderOf a = p ∧ (a : Perm X).support.card = p * b := by
  classical
  let A := alternatingGroup Y
  let K := A.comap f
  let L := K.map J.subtype
  let e := K.equivMapOfInjective J.subtype J.subtype_injective
  let g : L →* A := ((f.comp K.subtype).codRestrict A fun a => a.property).comp e.symm.toMonoidHom
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a, ha⟩ := hAlt y.property
    let a' : K := ⟨a, by
      change f a ∈ A
      rw [ha]
      exact y.property⟩
    refine ⟨e a', Subtype.ext ?_⟩
    change f (e.symm (e a')).val = y.val
    rwa [e.symm_apply_apply]
  obtain ⟨M, hML, π, hπ, U, label, b, houtside, hlabel, hfibre, hb⟩ :=
    exists_alternating_section_label_map g hg hY hindex
  have hbQ : b ≤ Q := ((Nat.le_div_iff_mul_le (by omega : 0 < Nat.card Y)).mpr hb).trans hQlower
  obtain ⟨p, hp, hpQ, hpQ₂⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by omega)
  let i : Fin p ↪ Y := (Fin.castLEEmb (hpQ₂.trans hQupper)).trans (Finite.equivFin Y).symm.toEmbedding
  let c := finRotate p
  let σ := c.viaEmbedding i
  have hc : c.IsCycle := isCycle_finRotate_of_le hp.two_le
  have hσ : σ.IsCycle := by
    dsimp only [σ, Perm.viaEmbedding]
    let _ : DecidablePred (fun y : Y => y ∈ Set.range i) := fun _ => Classical.propDecidable _
    exact hc.extendDomain _
  have horder : orderOf σ = p := by
    change orderOf (Perm.viaEmbeddingHom i c) = p
    rw [orderOf_injective (Perm.viaEmbeddingHom i) (Perm.viaEmbeddingHom_injective i), hc.orderOf]
    simp only [c, support_finRotate_of_le hp.two_le, Finset.card_univ, Fintype.card_fin]
  have hσA : σ ∈ A := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have he : p - 1 = 2 * k := by omega
    simp only [A, Perm.mem_alternatingGroup, σ, Perm.viaEmbedding, Perm.sign_extendDomain,
      c, sign_finRotate, he, pow_mul]
    norm_num
  let ρ := A.subtype.comp π
  have hmem : σ ∈ ρ.range := by
    obtain ⟨a, ha⟩ := hπ ⟨σ, hσA⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨a, ha, hsupp⟩ := exists_prime_order_support_mul_of_label_map ρ U houtside label
    hlabel hfibre hp (hbQ.trans_lt hpQ) hσ horder hmem
  let hMJ : M ≤ J := hML.trans (Subgroup.map_subtype_le K)
  let a' : J := Subgroup.inclusion hMJ a
  exact ⟨p, b, hp, hpQ, hpQ₂, hbQ, a',
    (orderOf_injective (Subgroup.inclusion hMJ) (Subgroup.inclusion_injective hMJ) a).trans ha, hsupp⟩

/-- A large alternating image of a permutation group supplies a prime-order
element moving only a bounded number of its fibres. The image degree must
exceed a fixed threshold and its square must dominate the original degree. -/
theorem exists_threshold_small_prime_order_of_large_alternating_image :
    ∃ N : ℕ, ∀ {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {J : Subgroup (Perm X)}, N ≤ Nat.card Y → 8 * Nat.card X < (Nat.card Y) ^ 2 →
      ∀ (f : J →* Perm Y), alternatingGroup Y ≤ f.range →
      ∀ {Q : ℕ}, 2 ≤ Q → Nat.card X / Nat.card Y ≤ Q → 2 * Q ≤ Nat.card Y →
        ∃ p b : ℕ, p.Prime ∧ Q < p ∧ p ≤ 2 * Q ∧ b ≤ Q ∧
          ∃ a : J, orderOf a = p ∧ (a : Perm X).support.card = p * b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp eventually_alternating_small_index_stabilizer
  refine ⟨max 3 N, ?_⟩
  intro X Y _ _ _ _ J hY hdegree f hAlt Q hQ hQlower hQupper
  refine exists_small_prime_order_of_alternating_image f hAlt ((le_max_left _ _).trans hY)
    hQ hQlower hQupper ?_
  intro K hK hidx
  let e := Finite.equivFin Y
  let a := e.altCongrHom
  let K' := K.map a.toMonoidHom
  have hi : K'.index = K.index := K.index_map_eq a.surjective
    ((a.toMonoidHom.ker_eq_bot a.injective).symm ▸ bot_le)
  have hK' : K' ≠ ⊤ := by
    intro he
    rw [he, Subgroup.index_top] at hi
    exact hK (Subgroup.index_eq_one.mp hi.symm)
  have hidx' : 8 * K'.index < (Nat.card Y) ^ 2 := by
    rw [hi]
    exact (Nat.mul_le_mul_left _ hidx).trans_lt hdegree
  obtain ⟨y, hy⟩ := hN _ ((le_max_right _ _).trans hY) K' hK' hidx'
  refine ⟨e.symm y, ?_⟩
  ext u
  have hu : u ∈ K ↔ a u ∈ K' := by
    constructor
    · exact fun h => ⟨u, h, rfl⟩
    · rintro ⟨v, hv, huv⟩
      exact a.injective huv ▸ hv
  rw [hu, hy, mem_stabilizer_iff, mem_stabilizer_iff]
  change e ((u : Perm Y) (e.symm y)) = y ↔ (u : Perm Y) (e.symm y) = e.symm y
  exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply y).symm),
    fun h => (congrArg e h).trans (e.apply_symm_apply y)⟩

end Erdos1163
