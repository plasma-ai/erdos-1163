module

public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.OrbitDeletion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# No regular cyclic four-point orbits in canonical subgroups

`even_regular_cyclic_four_not_canonical` shows that, in even degree, a subgroup inducing a regular
cyclic group of order four on four marked points is not in the range of `configurationEmbedding`.
The only profile orbit type of degree four and order four is the Klein block, which is not cyclic.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem kleinBlock_not_isCyclic : ¬ IsCyclic kleinBlock := by
  intro h
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  have ho := orderOf_eq_card_of_zpowers_eq_top hg
  rw [card_kleinBlock] at ho
  have hs : g^2 = 1 := by
    apply kleinBlockBinaryEquiv.injective
    rw [map_pow,map_one,pow_two]
    apply Multiplicative.toAdd.injective
    funext i
    change (kleinBlockBinaryEquiv g).toAdd i + (kleinBlockBinaryEquiv g).toAdd i = 0
    exact (by decide : ∀ a : ZMod 2, a+a=0) _
  have hh := orderOf_dvd_of_pow_eq_one hs
  rw [ho] at hh
  omega

private theorem degree_four_order_four_profile :
    ∀ i : Fin 6, profileOrbitDegree i = 4 →
      profileOrbitKernelCard i * 2^profileOrbitRank i = 4 → i = 1 := by
  decide

private theorem regular_cyclic_four_not_on_profile {R : ℕ} {ε : Bool}
    (c : LabelledConfiguration R ε) (hc : ConfigurationFull c)
    (L : Subgroup (Perm (Fin 4))) [IsPretransitive L (Fin 4)] [IsCyclic L]
    (hL : Nat.card L = 4) (u : Fin 4 ↪ Fin (2*R+ε.toNat))
    (hu : InducesLocalAction (realizeProfileConfiguration profileBlock c) u L) : False := by
  let label := profilePointLabel c.1 c.2.1
  let z := label.symm (u 0)
  have hchart : IsOrbitChart (realizeProfileConfiguration profileBlock c) L u :=
    ⟨u.injective,fun g => hu.1 g.val g.property,fun l => by
      obtain ⟨g,hg,he⟩ := hu.2 l
      exact ⟨⟨g,hg⟩,he⟩⟩
  have hblock := hasProfileCharts_realize profileBlock c hc z.1
  have ht : ∀ x y : Fin 4, ∃ g : L, g.val x = y := exists_smul_eq L
  obtain ⟨e,_,he⟩ := hchart.exists_equiv hblock ht (profileBlock z.1.1).transitive
    ⟨0,z.2,(label.apply_symm_apply (u 0)).symm⟩
  let E := (L.equivMapOfInjective e.permCongrHom.toMonoidHom e.permCongrHom.injective).trans
    (MulEquiv.subgroupCongr he)
  have hd : profileOrbitDegree z.1.1 = 4 := by
    simpa only [Nat.card_fin] using (Nat.card_congr e).symm
  have hcard := (Nat.card_congr E.toEquiv).symm.trans hL
  rw [(profileBlock z.1.1).card_group] at hcard
  have hi : z.1.1 = 1 := degree_four_order_four_profile z.1.1 hd hcard
  have hcyclic : IsCyclic (profileBlock z.1.1).group :=
    isCyclic_of_injective E.symm.toMonoidHom E.symm.injective
  rw [hi] at hcyclic
  exact kleinBlock_not_isCyclic hcyclic

private theorem induced_of_degree_equiv {m n w : ℕ} (e : m = n)
    (H : Subgroup (Perm (Fin m))) (L : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n)
    (hu : InducesLocalAction (subgroupDegreeEquiv e H) u L) :
    InducesLocalAction H (u.trans (finCongr e.symm).toEmbedding) L := by
  subst n
  exact hu

/-- A canonical subgroup cannot have a regular cyclic orbit of degree four. -/
theorem even_regular_cyclic_four_not_canonical {n : ℕ} (hn : Even n)
    (L : Subgroup (Perm (Fin 4))) [IsPretransitive L (Fin 4)] [IsCyclic L]
    (hL : Nat.card L = 4) (H : Subgroup (Perm (Fin n))) (u : Fin 4 ↪ Fin n)
    (hu : InducesLocalAction H u L) : H ∉ Set.range (configurationEmbedding n) := by
  obtain ⟨r,rfl⟩ := hn
  rintro ⟨c,rfl⟩
  exact regular_cyclic_four_not_on_profile c.val c.property L hL _
    (induced_of_degree_equiv (degree_from_rank_parity (r+r)) _ L u hu)

end Erdos1162

/-- info: 'Erdos1162.even_regular_cyclic_four_not_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_regular_cyclic_four_not_canonical
