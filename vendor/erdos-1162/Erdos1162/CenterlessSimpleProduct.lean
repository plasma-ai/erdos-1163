module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Commutator.Basic

/-! Centreless groups and the normal subgroups of finite products of centreless simple groups.

A group is centreless when its centre is trivial; a simple group is centreless exactly when it
is not abelian. In a finite product of simple centreless groups, a normal subgroup consists of
the elements supported on the coordinates where the subgroup is not trivial. Consequently, for
finitely many distinct normal subgroups of a group whose quotients are simple and centreless,
the map from the group to the product of these quotients is surjective. -/

@[expose] public section

namespace Erdos1162

open Subgroup
open scoped commutatorElement

/-- A group `G` is centreless when its centre is trivial, that is, when the only element of `G`
commuting with every element of `G` is `1`. -/
class IsCenterless (G : Type*) [Group G] : Prop where
  /-- The centre of `G` is the trivial subgroup. -/
  center_eq_bot : center G = ⊥

variable {G H : Type*} [Group G] [Group H]

/-- A group is centreless exactly when every element commuting with all elements is `1`. -/
theorem isCenterless_iff : IsCenterless G ↔ ∀ a : G, (∀ b : G, Commute a b) → a = 1 := by
  refine ⟨fun h a ha => ?_, fun h => ⟨(eq_bot_iff_forall _).mpr fun a ha => h a fun b => ?_⟩⟩
  · exact (eq_bot_iff_forall _).mp h.center_eq_bot a (mem_center_iff.mpr fun b => (ha b).eq.symm)
  · exact (mem_center_iff.mp ha b).symm

/-- In a centreless group, an element commuting with every element is `1`. -/
theorem IsCenterless.eq_one_of_forall_commute [IsCenterless G] {a : G}
    (h : ∀ b : G, Commute a b) : a = 1 :=
  isCenterless_iff.mp ‹_› a h

/-- In a centreless group, an element other than `1` fails to commute with some element. -/
theorem IsCenterless.exists_not_commute [IsCenterless G] {a : G} (ha : a ≠ 1) :
    ∃ b : G, ¬Commute a b := by
  by_contra! h
  exact ha (IsCenterless.eq_one_of_forall_commute h)

/-- A group isomorphic to a centreless group is centreless. -/
theorem IsCenterless.of_mulEquiv [IsCenterless H] (e : G ≃* H) : IsCenterless G :=
  ⟨by rw [← map_center_eq e.symm, IsCenterless.center_eq_bot, Subgroup.map_bot]⟩

/-- A simple group is centreless exactly when it is not abelian. -/
theorem isCenterless_iff_not_isMulCommutative [IsSimpleGroup G] :
    IsCenterless G ↔ ¬IsMulCommutative G := by
  rw [← center_eq_top_iff]
  refine ⟨fun h htop => bot_ne_top (h.center_eq_bot.symm.trans htop), fun h => ?_⟩
  exact ⟨(Normal.eq_bot_or_eq_top (center G)).resolve_right h⟩

/-- A subgroup containing the kernel of a homomorphism and mapped onto the whole target is the
whole group. -/
private theorem eq_top_of_ker_le_of_map_eq_top {f : G →* H} {K : Subgroup G} (hK : f.ker ≤ K)
    (h : K.map f = ⊤) : K = ⊤ := by
  have e := comap_map_eq f K
  rw [h, comap_top, sup_of_le_left hK] at e
  exact e.symm

section Pi

variable {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]

/-- In a finite product of simple centreless groups, an element lies in a normal subgroup `N`
exactly when its coordinate is `1` at every index where all elements of `N` have
coordinate `1`. -/
theorem mem_iff_of_normal_pi [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (N : Subgroup (∀ i, T i)) [N.Normal] (g : ∀ i, T i) :
    g ∈ N ↔ ∀ i, (∀ h ∈ N, h i = 1) → g i = 1 := by
  classical
  refine ⟨fun hg i hi => hi g hg, fun hg => pi_mem_of_mulSingle_mem g fun i => ?_⟩
  by_cases hi : ∀ h ∈ N, h i = 1
  · rw [hg i hi, Pi.mulSingle_one]
    exact one_mem N
  push Not at hi
  obtain ⟨h, hN, hhi⟩ := hi
  obtain ⟨c, hc⟩ := IsCenterless.exists_not_commute hhi
  -- The commutator of `h` with `c` placed at `i` lies in `N` and is supported at `i`.
  have hcomm : Pi.mulSingle i ⁅h i, c⁆ ∈ N := by
    have e : Pi.mulSingle i ⁅h i, c⁆ = ⁅h, Pi.mulSingle i c⁆ := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [commutatorElement_def]
      · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne hj]
    rw [e, commutatorElement_def, mul_assoc, mul_assoc]
    refine mul_mem hN ?_
    rw [← mul_assoc]
    exact Normal.conj_mem inferInstance _ (inv_mem hN) _
  -- The elements placed at `i` that lie in `N` form a nontrivial normal subgroup of `T i`.
  have hS : N.comap (MonoidHom.mulSingle T i) ≠ ⊥ := by
    intro hS
    apply hc
    rw [← commutatorElement_eq_one_iff_commute, ← Subgroup.mem_bot, ← hS]
    exact hcomm
  have hS' := (Normal.eq_bot_or_eq_top (N.comap (MonoidHom.mulSingle T i))).resolve_left hS
  exact (hS' ▸ mem_top (g i) : g i ∈ N.comap (MonoidHom.mulSingle T i))

/-- In a finite product of simple centreless groups, a normal subgroup `N` consists of the
elements whose coordinate is `1` at every index where all elements of `N` have
coordinate `1`. -/
theorem eq_pi_of_normal_pi [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (N : Subgroup (∀ i, T i)) [N.Normal] :
    N = Subgroup.pi {i | ∀ h ∈ N, h i = 1} fun _ => ⊥ := by
  ext g
  rw [mem_iff_of_normal_pi N g, Subgroup.mem_pi]
  simp only [Set.mem_ofPred_eq, Subgroup.mem_bot]

/-- For finitely many distinct normal subgroups `K i` of a group `Γ` whose quotients are simple
and centreless, the map from `Γ` to the product of the quotients `Γ ⧸ K i` is surjective: every
choice of cosets `r i ∈ Γ ⧸ K i` is attained by one element of `Γ`. -/
theorem pi_mk'_surjective {Γ : Type*} [Group Γ] [Finite ι] {K : ι → Subgroup Γ}
    (hK : Function.Injective K) [∀ i, (K i).Normal] [∀ i, IsSimpleGroup (Γ ⧸ K i)]
    [∀ i, IsCenterless (Γ ⧸ K i)] :
    Function.Surjective (MonoidHom.pi fun i => QuotientGroup.mk' (K i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  -- Solve the congruences on a growing finite set of indices.
  suffices h : ∀ (s : Finset ι) (r : ∀ i, Γ ⧸ K i), ∃ a : Γ, ∀ i ∈ s, (a : Γ ⧸ K i) = r i by
    intro r
    obtain ⟨a, ha⟩ := h Finset.univ r
    exact ⟨a, funext fun i => ha i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun r => ⟨1, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert l s hl ih =>
    intro r
    -- The map `φ` to the quotients at the indices in `s` is surjective.
    let φ : Γ →* ∀ i : s, Γ ⧸ K i := MonoidHom.pi fun i => QuotientGroup.mk' (K i)
    have hφ : Function.Surjective φ := by
      intro r'
      obtain ⟨a, ha⟩ := ih fun i => if hi : i ∈ s then r' ⟨i, hi⟩ else 1
      exact ⟨a, funext fun i => (ha i i.2).trans (dite_eq_left i.2)⟩
    have hker (c : Γ) : c ∈ φ.ker ↔ ∀ i ∈ s, c ∈ K i := by
      simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, φ, MonoidHom.pi_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subtype.forall]
    have hnt (i : ι) : K i ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
    obtain ⟨a, ha⟩ := ih r
    have : (φ.ker.map (QuotientGroup.mk' (K l))).Normal :=
      φ.normal_ker.map _ (QuotientGroup.mk'_surjective _)
    rcases Normal.eq_bot_or_eq_top (φ.ker.map (QuotientGroup.mk' (K l))) with hC | hC
    · -- The kernel of `φ` lies in `K l`, so the image of `K l` under `φ` is a proper normal
      -- subgroup, trivial at some coordinate `i`. Then `K l ≤ K i`, which is impossible.
      exfalso
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hC
      have : ((K l).map φ).Normal := Normal.map inferInstance φ hφ
      obtain ⟨i, hi⟩ : ∃ i : s, ∀ h ∈ (K l).map φ, h i = 1 := by
        by_contra! hall
        apply hnt l
        refine eq_top_of_ker_le_of_map_eq_top hC (eq_top_iff.mpr fun g _ => ?_)
        refine (mem_iff_of_normal_pi _ g).mpr fun i hi => ?_
        obtain ⟨h, hh, hhi⟩ := hall i
        exact absurd (hi h hh) hhi
      have hli : K l ≤ K i := fun y hy =>
        (QuotientGroup.eq_one_iff y).mp (hi (φ y) (mem_map_of_mem φ hy))
      have : ((K i).map (QuotientGroup.mk' (K l))).Normal :=
        Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
      rcases Normal.eq_bot_or_eq_top ((K i).map (QuotientGroup.mk' (K l))) with hi' | hi'
      · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hi'
        exact hl (hK (le_antisymm hi' hli) ▸ i.2)
      · refine hnt i (eq_top_of_ker_le_of_map_eq_top ?_ hi')
        rwa [QuotientGroup.ker_mk']
    · -- Correct the solution `a` for `s` by an element of the kernel of `φ`.
      obtain ⟨c, hc, hca⟩ : (a : Γ ⧸ K l)⁻¹ * r l ∈ φ.ker.map (QuotientGroup.mk' (K l)) :=
        hC ▸ mem_top _
      refine ⟨a * c, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [QuotientGroup.mk_mul, show (c : Γ ⧸ K i) = (a : Γ ⧸ K i)⁻¹ * r i from hca,
          mul_inv_cancel_left]
      · rw [QuotientGroup.mk_mul, ha i hi, (QuotientGroup.eq_one_iff c).mpr ((hker c).mp hc i hi),
          mul_one]

end Pi

end Erdos1162
