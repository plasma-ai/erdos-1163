module

public import Erdos1162.NormalGenerationNumber
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Preorder.Finite

/-!
# Relative Burnside defects and normal generation

`relativeBurnsideDefects N` is the set of ambient commutators `[g, n]` and squares `n²` with
`n ∈ N`, contained in `N` when `N` is normal. In a finite `2`-group the image of a normal subgroup
modulo a maximal normal subgroup below it is central of order two
(`maximal_normal_quotient_central_card_two`), so a subset of `N` normally generates `N` exactly when
it does together with the defects (`normalClosure_eq_iff_union_relativeBurnsideDefects`), and a
tuple generating `N` modulo the defects bounds `normalGenerationNumber N`
(`normalGen_le_of_relativeBurnside_tuple`).
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162

variable {G : Type*} [Group G]

/-- The ambient commutators and squares used in relative normal generation. -/
def relativeBurnsideDefects (N : Subgroup G) : Set G :=
  Set.range (fun x : G × N => ⁅x.1, (x.2 : G)⁆) ∪ Set.range (fun x : N => (x : G) ^ 2)

theorem relativeBurnsideDefects_subset (N : Subgroup G) [N.Normal] :
    relativeBurnsideDefects N ⊆ N := by
  rintro _ (⟨⟨g, n⟩, rfl⟩ | ⟨n, rfl⟩)
  · exact Subgroup.commutator_le_right ⊤ N
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.property)
  · exact N.pow_mem n.property 2

private theorem minimal_normal_le_center_and_card_eq [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (H : Subgroup G) [H.Normal] (hne : H ≠ ⊥)
    (hmin : ∀ (A : Subgroup G) [A.Normal], A ≤ H → A ≠ ⊥ → A = H) :
    H ≤ Subgroup.center G ∧ Nat.card H = p := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let K := H ⊓ Subgroup.center G
  have hK : K ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp
    (K.one_lt_card_iff_ne_bot.mpr hK)
  have hdvd : p ∣ Nat.card K :=
    (hG.to_subgroup K).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have horder : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hx
  have hpowH : Subgroup.zpowers (x : G) ≤ H := Subgroup.zpowers_le.mpr x.property.1
  have hpowC : Subgroup.zpowers (x : G) ≤ Subgroup.center G :=
    Subgroup.zpowers_le.mpr x.property.2
  have : (Subgroup.zpowers (x : G)).Normal := Subgroup.normal_of_le_center hpowC
  have hpow : Subgroup.zpowers (x : G) = H := hmin _ hpowH
    (Subgroup.zpowers_ne_bot.mpr fun h => (Fact.out (p := p.Prime)).ne_one
      (horder.symm.trans (orderOf_eq_one_iff.mpr h)))
  rw [← hpow, Nat.card_zpowers, horder]
  exact ⟨hpowC, rfl⟩

/-- The image of a normal subgroup above a maximal proper ambient normal subgroup is central
and has order two. -/
theorem maximal_normal_quotient_central_card_two [Finite G] (hG : IsPGroup 2 G)
    (M N : Subgroup G) [M.Normal] [N.Normal] (hMN : M < N)
    (hmax : ∀ (A : Subgroup G) [A.Normal], M ≤ A → A < N → A ≤ M) :
    N.map (QuotientGroup.mk' M) ≤ Subgroup.center (G ⧸ M) ∧
      Nat.card (N.map (QuotientGroup.mk' M)) = 2 := by
  let f := QuotientGroup.mk' M
  let H := N.map f
  have hsur : Function.Surjective f := QuotientGroup.mk'_surjective M
  have hker : f.ker = M := QuotientGroup.ker_mk' M
  have : H.Normal := (inferInstance : N.Normal).map f hsur
  have hpre : H.comap f = N := Subgroup.comap_map_eq_self (hker.symm ▸ hMN.le)
  have hH : H ≠ ⊥ := by
    intro he
    apply hMN.ne
    rw [← hpre, he, MonoidHom.comap_bot, hker]
  have hmin (A : Subgroup (G ⧸ M)) [A.Normal] (hA : A ≤ H) (hne : A ≠ ⊥) :
      A = H := by
    have hmap : (A.comap f).map f = A := Subgroup.map_comap_eq_self_of_surjective hsur A
    have hMA : M ≤ A.comap f := hker.ge.trans (f.ker_le_comap A)
    have hAN : A.comap f ≤ N := hpre ▸ Subgroup.comap_mono hA
    by_contra hneH
    have hlt : A.comap f < N := lt_of_le_of_ne hAN fun heq =>
      hneH (hmap.symm.trans (congrArg (Subgroup.map f) heq))
    have hle : A.comap f ≤ M := hmax _ hMA hlt
    have hbot : M.map f = ⊥ := (Subgroup.map_eq_bot_iff M).mpr hker.ge
    apply hne
    rw [← hmap, ← hbot]
    exact le_antisymm (Subgroup.map_mono hle) (Subgroup.map_mono hMA)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact minimal_normal_le_center_and_card_eq (hG.to_quotient M) H hH hmin

/-- Normal generators modulo ambient commutators and squares normally generate the subgroup. -/
theorem normalClosure_eq_iff_union_relativeBurnsideDefects [Finite G] (hG : IsPGroup 2 G)
    {N : Subgroup G} [N.Normal] {s : Set G} (hs : s ⊆ N) :
    Subgroup.normalClosure s = N ↔
      Subgroup.normalClosure (s ∪ relativeBurnsideDefects N) = N := by
  constructor
  · intro h
    rw [Subgroup.normalClosure_union, h, sup_eq_left]
    exact Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  · intro h
    have hle : Subgroup.normalClosure s ≤ N := Subgroup.normalClosure_le_normal hs
    by_contra hne
    obtain ⟨M, hCM, hM⟩ := Finite.exists_le_maximal
      (p := fun A : Subgroup G => A.Normal ∧ A < N)
      ⟨inferInstance, lt_of_le_of_ne hle hne⟩
    let : M.Normal := hM.1.1
    obtain ⟨hcenter, hcard⟩ := maximal_normal_quotient_central_card_two hG M N hM.1.2
      (fun _ hA hMA hAN => hM.2 ⟨hA, hAN⟩ hMA)
    let f := QuotientGroup.mk' M
    have hdef : relativeBurnsideDefects N ⊆ M := by
      rintro _ (⟨⟨g, n⟩, rfl⟩ | ⟨n, rfl⟩)
      · refine (QuotientGroup.eq_one_iff _).mp ?_
        change f ⁅g, (n : G)⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact Subgroup.mem_center_iff.mp (hcenter (Subgroup.mem_map_of_mem f n.property)) (f g)
      · refine (QuotientGroup.eq_one_iff _).mp ?_
        change f ((n : G) ^ 2) = 1
        let x : N.map f := ⟨f n, Subgroup.mem_map_of_mem f n.property⟩
        have hx : x ^ 2 = 1 := hcard ▸ pow_card_eq_one' (x := x)
        rw [map_pow]
        exact congrArg Subtype.val hx
    have hNM : N ≤ M := h ▸ Subgroup.normalClosure_le_normal
      (Set.union_subset (Subgroup.subset_normalClosure.trans hCM) hdef)
    exact hM.1.2.not_ge hNM

/-- A tuple generating modulo ambient commutators and squares bounds the normal generator number. -/
theorem normalGen_le_of_relativeBurnside_tuple {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G)
    {N : Subgroup G} [N.Normal] {t : ℕ} (x : Fin t → N)
    (hx : Subgroup.normalClosure (Set.range (fun i => (x i : G)) ∪
      relativeBurnsideDefects N) = N) : normalGenerationNumber N ≤ t := by
  apply normalGenerationNumber_le (f := fun i => (x i : G))
  exact (normalClosure_eq_iff_union_relativeBurnsideDefects hG
    (Set.range_subset_iff.mpr fun i => (x i).property)).mpr hx

end Erdos1162
