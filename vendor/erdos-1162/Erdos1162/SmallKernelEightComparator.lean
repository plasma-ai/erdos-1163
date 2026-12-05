module

public import Erdos1162.QuotientMapComparison
public import Erdos1162.OddBlockComparator

/-!
# Two-label comparator for eight points with a small kernel

For `U ≤ S_8` mapping onto `P ≤ S_4` with kernel of order at most two,
`hasTwoLabelComparator_of_small_four_pair_kernel` gives `HasTwoLabelComparator U`, a quotient-map
comparison of polynomial cost with a group on six labels, including nonsplit central extensions. The
comparison uses the faithful action of `P × C₂` on six labels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Equiv

namespace Erdos1162

private abbrev C2 := Multiplicative (ZMod 2)

private def pairActionEquiv : Multiplicative (ZMod 2) ≃ Fin 2 :=
  Multiplicative.toAdd.trans (ZMod.finEquiv 2).symm.toEquiv

private def pairAction : Multiplicative (ZMod 2) →* Perm (Fin 2) :=
  pairActionEquiv.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

private def sixPointProductAction : Perm (Fin 4) × Multiplicative (ZMod 2) →* Perm (Fin 6) :=
  (finSumFinEquiv (m := 4) (n := 2)).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom (Fin 4) (Fin 2)).comp
      ((MonoidHom.fst _ _).prod (pairAction.comp (MonoidHom.snd _ _))))

private theorem sixPointProductAction_injective : Function.Injective sixPointProductAction := by
  intro x y h
  have hh := Perm.sumCongrHom_injective
    ((finSumFinEquiv (m := 4) (n := 2)).permCongrHom.injective h)
  apply Prod.ext
  · exact congrArg (fun z : Perm (Fin 4) × Perm (Fin 2) => z.1) hh
  · exact MulAction.toPerm_injective
      (pairActionEquiv.permCongrHom.injective (congrArg Prod.snd hh))

private theorem embeds_binary_of_card_le_two (G : Type) [Group G] [Finite G]
    (hG : Nat.card G ≤ 2) : ∃ f : G →* C2, Function.Injective f := by
  by_cases hs : Nat.card G ≤ 1
  · let : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hs
    exact ⟨1,fun _ _ _ => Subsingleton.elim _ _⟩
  · have h₂ : Nat.card G = 2 := by omega
    let : IsCyclic G := isCyclic_of_prime_card h₂
    let e : G ≃* C2 := mulEquivOfCyclicCardEq
      (by rw [h₂,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod])
    exact ⟨e.toMonoidHom,e.injective⟩

private theorem small_normal_subgroup_central {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K ≤ 2) :
    ∀ z ∈ K, ∀ x : G, z*x=x*z := by
  obtain ⟨χ,hχ⟩ := embeds_binary_of_card_le_two K hK
  have hbinary : ∀ a b : C2, a ≠ 1 → b ≠ 1 → a=b := by decide +kernel
  intro z hz x
  by_cases hz' : z=1
  · simp [hz']
  · let k : K := ⟨z,hz⟩
    let w := MulAut.conjNormal x k
    have hk : k ≠ 1 := fun h => hz' (congrArg Subtype.val h)
    have hw : w ≠ 1 := fun h => hk ((MulAut.conjNormal x).injective (h.trans (map_one _).symm))
    have he := hχ (hbinary (χ w) (χ k)
      (fun h => hw (hχ (h.trans (map_one _).symm)))
      (fun h => hk (hχ (h.trans (map_one _).symm))))
    have hv : x*z*x⁻¹=z := congrArg Subtype.val he
    calc
      z*x = (x*z*x⁻¹)*x := by rw [hv]
      _ = x*z := by group

private def productTopAction (P : Subgroup (Perm (Fin 4))) : P × C2 →* Perm (Fin 6) :=
  sixPointProductAction.comp ((P.subtype.comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _))

private theorem productTopAction_injective (P : Subgroup (Perm (Fin 4))) :
    Function.Injective (productTopAction P) := by
  apply sixPointProductAction_injective.comp
  intro x y h
  apply Prod.ext
  · exact Subtype.val_injective (congrArg (fun z : Perm (Fin 4) × C2 => z.1) h)
  · exact congrArg (fun z : Perm (Fin 4) × C2 => z.2) h

/-- A top on four labels and a binary kernel of order at most two have
polynomial comparison on six labels, including nonsplit central extensions. -/
theorem hasTwoLabelComparator_of_small_four_pair_kernel
    (U : Subgroup (Perm (Fin 8))) (P : Subgroup (Perm (Fin 4)))
    (π : U →* P) (hπ : Function.Surjective π) (hK : Nat.card π.ker ≤ 2) :
    HasTwoLabelComparator U := by
  classical
  let B := (productTopAction P).range
  let e := (MonoidHom.ofInjective (productTopAction_injective P)).symm
  let K := Nat.card {N : Subgroup U // N.Normal} * (1+2^Nat.card P)
  refine ⟨6,by decide,B,K,0,?_⟩
  intro b J
  rw [pow_zero,mul_one]
  have hc : π.ker ≤ Subgroup.center U := fun z hz =>
    Subgroup.mem_center_iff.mpr fun x => (small_normal_subgroup_central π.ker hK z hz x).symm
  apply (card_orbitQuotientMap_le_of_ker_le_center (π := π) hπ hc hK J).trans
  exact Nat.mul_le_mul_left K (orbitQuotientMap_card_le_of_surjective J e.toMonoidHom e.surjective)

end Erdos1162

/-- info: 'Erdos1162.hasTwoLabelComparator_of_small_four_pair_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasTwoLabelComparator_of_small_four_pair_kernel
