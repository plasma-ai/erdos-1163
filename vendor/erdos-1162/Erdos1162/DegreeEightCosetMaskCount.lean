module

public import Erdos1162.DegreeEightPacketBounds
public import Erdos1162.DegreeEightShortQuotientActions

/-!
# Coset-pair checks for short degree-eight axes

`shortCosetPairCheck` verifies on masks that two stabilizers have indices summing to at most seven
and that their joint normal core lies in the recorded axis; a passing check gives a homomorphism to
`S₇` whose kernel lies in the axis (`shortCosetPairCheck_sound`). For one ambient mask of order
sixteen, an index-four and an index-two stabilizer give a faithful action on seven labels, so the
orbit has a short axis (`degree_eight_order_sixteen_coset_row`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv
open scoped BigOperators

namespace Erdos1162.TreeSylowEight

/-- Two literal coset actions have enough labels and their joint
normal core lies in the recorded axis. -/
def shortCosetPairCheck (gm nm sm tm : Mask) : Bool :=
  maskSubgroupCheck sm && maskSubgroupCheck tm &&
    maskLe sm gm && maskLe tm gm &&
    (packetElements gm).all (fun x =>
      maskHas nm x || (packetElements gm).any fun y =>
        !(maskHas sm (y*x*y⁻¹)) || !(maskHas tm (y*x*y⁻¹))) &&
    decide ((maskRow gm).card / (maskRow sm).card + (maskRow gm).card / (maskRow tm).card ≤ 7)

private theorem index_comap_eq_mask_div {G S : Subgroup Element} {gm sm : Mask}
    (hg : Matches gm G) (hs : Matches sm S) (hSG : S ≤ G) :
    (S.comap G.subtype).index = (maskRow gm).card / (maskRow sm).card := by
  have hmap : (S.comap G.subtype).map G.subtype = S := by
    apply Subgroup.map_comap_eq_self
    simpa only [G.range_subtype] using hSG
  rw [Subgroup.index_eq_card_div, ← matches_card hg,
    ← (S.comap G.subtype).card_map_of_injective G.subtype_injective, hmap, ← matches_card hs]

/-- Interpret a checked pair of finite masks as an original
permutation action whose kernel lies in the actual normal axis. -/
theorem shortCosetPairCheck_sound {G : Subgroup Element} (N : Subgroup G)
    {gm nm sm tm : Mask} (hg : Matches gm G) (hn : Matches nm (N.map G.subtype))
    (hc : shortCosetPairCheck gm nm sm tm = true) :
    ∃ p : G →* Perm (Fin 7), p.ker ≤ N := by
  simp only [shortCosetPairCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hS,hT⟩,hSG⟩,hTG⟩,hcheck⟩,hsize⟩ := hc
  let S := maskSubgroup sm hS
  let T := maskSubgroup tm hT
  let S₀ := S.comap G.subtype
  let T₀ := T.comap G.subtype
  let L : Fin 2 → Subgroup G := ![S₀, T₀]
  have hs : Matches sm S := maskSubgroup_matches sm hS
  have ht : Matches tm T := maskSubgroup_matches tm hT
  have hSle : S ≤ G := maskLe_matches hs hg hSG
  have hTle : T ≤ G := maskLe_matches ht hg hTG
  have hcore : (⨅ i, (L i).normalCore) ≤ N := by
    intro x hx
    have hreach := List.all_eq_true.mp hcheck x.val ((mem_packetElements _ _).mpr
      ((hg _).mpr x.property))
    rcases Bool.or_eq_true_iff.mp hreach with hxN | hbad
    · exact (Subgroup.mem_map_iff_mem G.subtype_injective).mp ((hn _).mp hxN)
    · obtain ⟨y, hy, hybad⟩ := List.any_eq_true.mp hbad
      let a : G := ⟨y, (hg _).mp ((mem_packetElements _ _).mp hy)⟩
      have hxS : x ∈ S₀.normalCore := (Subgroup.mem_iInf.mp hx) (0 : Fin 2)
      have hxT : x ∈ T₀.normalCore := (Subgroup.mem_iInf.mp hx) (1 : Fin 2)
      have hyS : maskHas sm (y*x.val*y⁻¹) := (hs _).mpr (hxS a)
      have hyT : maskHas tm (y*x.val*y⁻¹) := (ht _).mpr (hxT a)
      simp [hyS, hyT] at hybad
  have hL : (∑ i, (L i).index) ≤ 7 := by
    rw [Fin.sum_univ_two]
    change S₀.index + T₀.index ≤ 7
    rw [index_comap_eq_mask_div hg hs hSle, index_comap_eq_mask_div hg ht hTle]
    exact hsize
  exact exists_perm_hom_with_kernel_le_of_coset_cover N L hcore hL

/-- One original action of order sixteen has a short faithful action by
an index-four and an index-two coset space. Its full axis is covered. -/
theorem degree_eight_order_sixteen_coset_row {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (G : Subgroup Element) (e : U ≃* G)
    (hg : Matches 3987699199166483829341840497969201155 G) : HasShortAxisEight H := by
  have hbot : Matches 1 ((⊥ : Subgroup G).map G.subtype) := by
    rw [Subgroup.map_bot]
    have hmask : maskRow 1 = {(1 : Element)} := by decide +kernel
    intro x
    rw [← mem_maskRow, hmask, Finset.mem_singleton, Subgroup.mem_bot]
  have hc : shortCosetPairCheck 3987699199166483829341840497969201155 1 3298534883331
      1329233066388827943113946832656400385 = true := by decide +kernel
  obtain ⟨p, hp⟩ := shortCosetPairCheck_sound (⊥ : Subgroup G) hg hbot hc
  have hi : Function.Injective p := p.ker_eq_bot_iff.mp (le_antisymm hp bot_le)
  refine ⟨U, u, hu, p.comp e.toMonoidHom, ?_⟩
  intro x hx
  have hx' : p (e x) = 1 := hx
  have hone : p (e (1 : U)) = 1 := by simp
  have he : e x = e 1 := hi (hx'.trans hone.symm)
  rw [e.injective he]
  exact Subgroup.one_mem _

/-- info: 'Erdos1162.TreeSylowEight.degree_eight_order_sixteen_coset_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_eight_order_sixteen_coset_row

end Erdos1162.TreeSylowEight
