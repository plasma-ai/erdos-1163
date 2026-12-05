module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.SetLike.Fintype

/-!
# Nilpotent lifts through Frattini kernels

`isNilpotent_of_ker_le_frattini` shows that a finite group mapping onto a nilpotent group with
kernel inside its Frattini subgroup is nilpotent. `exists_nilpotent_lift` deduces that every
nilpotent subgroup of the image of a surjective homomorphism from a finite group is the image of a
nilpotent subgroup of the source.
-/

public section

namespace Erdos1162

/-- A finite group is nilpotent when it maps onto a nilpotent group with kernel inside its
Frattini subgroup. -/
theorem isNilpotent_of_ker_le_frattini {E L : Type*} [Group E] [Finite E] [Group L]
    [Group.IsNilpotent L] (g : E →* L) (hg : Function.Surjective g)
    (hker : g.ker ≤ frattini E) : Group.IsNilpotent E := by
  have : Finite L := Finite.of_surjective g hg
  refine (Group.isNilpotent_of_finite_tfae (G := E)).out 3 1 rfl rfl |>.mp fun M hM => ?_
  have hkM : g.ker ≤ M := hker.trans (frattini_le_coatom hM)
  have hcoatom : IsCoatom (M.map g) := by
    refine ⟨fun h => hM.1 ?_, fun X hX => ?_⟩
    · rw [← Subgroup.comap_map_eq_self hkM, h, Subgroup.comap_top]
    · have hle : M ≤ X.comap g := Subgroup.map_le_iff_le_comap.mp hX.le
      have hne : M ≠ X.comap g := by
        intro h
        apply hX.ne
        rw [h, Subgroup.map_comap_eq_self_of_surjective hg]
      rw [← Subgroup.map_comap_eq_self_of_surjective hg X, hM.2 _ (lt_of_le_of_ne hle hne),
        Subgroup.map_top_of_surjective g hg]
  have hnormal : (M.map g).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := L)).out 1 3 rfl rfl |>.mp inferInstance _ hcoatom
  rw [← Subgroup.comap_map_eq_self hkM]
  exact hnormal.comap g

/-- Nilpotent subgroups of an image lift to nilpotent subgroups of a finite source. -/
theorem exists_nilpotent_lift {G Q : Type*} [Group G] [Group Q] [Finite G] (π : G →* Q)
    (hπ : Function.Surjective π) (S : Subgroup Q) [Group.IsNilpotent S] :
    ∃ T : Subgroup G, Group.IsNilpotent T ∧ T.map π = S := by
  -- Descend through the subgroups mapping onto `S` until no proper subgroup maps onto `S`.
  suffices h : ∀ U : Subgroup G, U.map π = S → ∃ T ≤ U, Group.IsNilpotent T ∧ T.map π = S by
    obtain ⟨T, -, hT⟩ := h (S.comap π) (Subgroup.map_comap_eq_self_of_surjective hπ S)
    exact ⟨T, hT⟩
  intro U
  refine WellFoundedLT.induction
    (motive := fun U : Subgroup G => U.map π = S → ∃ T ≤ U, Group.IsNilpotent T ∧ T.map π = S)
    U fun U ih hU => ?_
  by_cases hmin : ∃ U' < U, U'.map π = S
  · obtain ⟨U', hlt, hU'⟩ := hmin
    obtain ⟨T, hTU', hT⟩ := ih U' hlt hU'
    exact ⟨T, hTU'.trans hlt.le, hT⟩
  refine ⟨U, le_rfl, ?_, hU⟩
  have hmem (u : U) : π u ∈ S := by
    rw [← hU]
    exact Subgroup.mem_map_of_mem π u.2
  let ψ : U →* S := (π.comp U.subtype).codRestrict S hmem
  have hψ : Function.Surjective ψ := by
    intro s
    have hs : (s : Q) ∈ U.map π := by
      rw [hU]
      exact s.2
    obtain ⟨g, hg, hgs⟩ := hs
    exact ⟨⟨g, hg⟩, Subtype.ext hgs⟩
  -- Every maximal subgroup of `U` contains the kernel of `ψ`: otherwise it maps onto `S`.
  refine isNilpotent_of_ker_le_frattini ψ hψ (le_iInf₂ fun M hM => ?_)
  have hM : IsCoatom M := hM
  by_contra hkM
  have hsup : M ⊔ ψ.ker = ⊤ := hM.2 _ (left_lt_sup.mpr hkM)
  apply hmin
  refine ⟨M.map U.subtype, lt_of_le_of_ne (Subgroup.map_subtype_le M) fun h => hM.1 ?_, ?_⟩
  · refine eq_top_iff.mpr fun u _ => ?_
    have hu : (u : G) ∈ M.map U.subtype := by
      rw [h]
      exact u.2
    obtain ⟨m, hm, hmu⟩ := hu
    have hmu' : m = u := Subtype.ext hmu
    exact hmu' ▸ hm
  · refine le_antisymm ((Subgroup.map_mono (Subgroup.map_subtype_le M)).trans_eq hU)
      fun s hs => ?_
    obtain ⟨u, hus⟩ := hψ ⟨s, hs⟩
    have hu : u ∈ M ⊔ ψ.ker := by
      rw [hsup]
      exact Subgroup.mem_top u
    obtain ⟨m, hm, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
    have hs' := congrArg Subtype.val hus
    rw [map_mul, (MonoidHom.mem_ker).mp hk, mul_one] at hs'
    exact ⟨U.subtype m, ⟨m, hm, rfl⟩, hs'⟩

end Erdos1162
