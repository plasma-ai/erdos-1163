module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.Sylow

/-!
# Sylow normalizers acting on fixed points

For a Sylow subgroup `P`, let `F` be its fixed points with their normalizer action
(`normalizerFixedPoints`). The normalizer realizes every group-induced map between tuples in `F`
(`exists_normalizer_smul_eq_of_fixed_tuple`). If `G` is `k`-transitive on `X`, the normalizer acts
pretransitively on ordered `k`-tuples of distinct points of `F`
(`sylow_normalizer_isMultiplyPretransitive_fixedPoints`), giving `k`-fold transitivity when
`|F| ≥ k`. If `H ≥ P` is supported on `s` and sends one point of `F` to a distinct point of `F`,
some normalizer element moves between one and `|s ∩ F|` points of `F`
(`exists_normalizer_motion_of_subgroup`), while `exists_normalizer_motion_of_orbit_translator` gives
upper bound `2*|s ∩ F|` under its orbit-translation hypotheses.
-/

@[expose] public section

open MulAction
open scoped Classical Pointwise

namespace Erdos1163

/-- A map between tuples of Sylow-fixed points induced by the ambient group
can also be induced by the Sylow normalizer. -/
theorem exists_normalizer_smul_eq_of_fixed_tuple {G X I : Type*} [Group G] [Finite G]
    [MulAction G X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {a b : I → X} (ha : ∀ i, a i ∈ fixedPoints (P : Subgroup G) X)
    (hb : ∀ i, b i ∈ fixedPoints (P : Subgroup G) X)
    (g : G) (hg : ∀ i, g • a i = b i) :
    ∃ h ∈ Subgroup.normalizer (P : Set G), ∀ i, h • a i = b i := by
  let K := fixingSubgroup G (Set.range b)
  have hP : (P : Subgroup G) ≤ K := by
    intro z hz
    apply (mem_fixingSubgroup_iff G).mpr
    rintro _ ⟨i, rfl⟩
    exact hb i ⟨z, hz⟩
  have hgP : (g • P : Sylow p G).toSubgroup ≤ K := by
    intro z hz
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    apply (mem_fixingSubgroup_iff G).mpr
    rintro _ ⟨i, rfl⟩
    change (g * w * g⁻¹) • b i = b i
    rw [← hg i, mul_smul, inv_smul_smul, mul_smul]
    rw [show w • a i = a i from ha i ⟨w, hw⟩]
  obtain ⟨k, hk⟩ := exists_smul_eq K ((g • P).subtype hgP) (P.subtype hP)
  rw [Sylow.smul_subtype] at hk
  have hnorm : (k : G) * g ∈ Subgroup.normalizer (P : Set G) := by
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    rw [mul_smul]
    exact Sylow.subtype_injective hk
  refine ⟨(k : G) * g, hnorm, fun i => ?_⟩
  rw [mul_smul, hg]
  exact (mem_fixingSubgroup_iff G).mp k.property _ ⟨i, rfl⟩

/-- The action of a subgroup normalizer on the points fixed by the subgroup. -/
def normalizerFixedPoints {G X : Type*} [Group G] [MulAction G X] (P : Subgroup G) :
    SubMulAction (Subgroup.normalizer (P : Set G)) X where
  carrier := fixedPoints P X
  smul_mem' := by
    intro g x hx a
    have ha := (Subgroup.mem_normalizer_iff''.mp g.property (a : G)).mp a.property
    change (a : G) • ((g : G) • x) = (g : G) • x
    rw [← inv_smul_eq_iff, smul_smul, smul_smul]
    exact hx ⟨_, ha⟩

/-- The Sylow normalizer inherits multiple transitivity on the fixed points. -/
theorem sylow_normalizer_isMultiplyPretransitive_fixedPoints {G X : Type*} [Group G] [Finite G]
    [MulAction G X] {p k : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hG : IsMultiplyPretransitive G X k) :
    IsMultiplyPretransitive (Subgroup.normalizer (P : Set G)) (normalizerFixedPoints (X := X) (P : Subgroup G)) k := by
  apply isMultiplyPretransitive_iff.mpr
  intro a b
  let a' : Fin k ↪ X := a.trans ⟨Subtype.val, Subtype.val_injective⟩
  let b' : Fin k ↪ X := b.trans ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨g, hg⟩ := isMultiplyPretransitive_iff.mp hG a' b'
  obtain ⟨n, hn, he⟩ := exists_normalizer_smul_eq_of_fixed_tuple P
    (a := a') (b := b') (fun i => (a i).property) (fun i => (b i).property) g
    (fun i => DFunLike.congr_fun hg i)
  refine ⟨⟨n, hn⟩, Function.Embedding.ext fun i => Subtype.ext ?_⟩
  exact he i

/-- Two Sylow-fixed points in one orbit of a subgroup containing the Sylow
subgroup can be moved within that orbit by a normalizer element. -/
theorem exists_normalizer_motion_of_subgroup {G X : Type*} [Group G] [Finite G]
    [Fintype X] [DecidableEq X] [MulAction G X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {H : Subgroup G} (hPH : (P : Subgroup G) ≤ H) {a b : X} (hab : a ≠ b)
    (ha : a ∈ fixedPoints (P : Subgroup G) X) (hb : b ∈ fixedPoints (P : Subgroup G) X)
    (t : H) (ht : t • a = b) (s : Finset X) (hs : ∀ z : H, ∀ x ∉ s, z • x = x) :
    let N := Subgroup.normalizer (P : Set G)
    let F := normalizerFixedPoints (X := X) (P : Subgroup G)
    ∃ n : N, toPermHom N F n ≠ 1 ∧
      (toPermHom N F n).support.card ≤ (s.filter (· ∈ fixedPoints (P : Subgroup G) X)).card := by
  dsimp only
  let Q := P.subtype hPH
  obtain ⟨r, hr, hmove⟩ := exists_normalizer_smul_eq_of_fixed_tuple Q
    (a := fun _ : Unit => a) (b := fun _ : Unit => b)
    (fun _ z => ha ⟨z.val.val, z.property⟩) (fun _ z => hb ⟨z.val.val, z.property⟩)
    t (fun _ => ht)
  have hrP : (r : G) ∈ Subgroup.normalizer (P : Set G) := by
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    apply Sylow.subtype_injective (hP := Sylow.smul_le hPH r) (hQ := hPH)
    rw [← Sylow.smul_subtype]
    exact Sylow.smul_eq_iff_mem_normalizer.mpr hr
  let N := Subgroup.normalizer (P : Set G)
  let F := normalizerFixedPoints (X := X) (P : Subgroup G)
  let n : N := ⟨r, hrP⟩
  let σ := toPermHom N F n
  refine ⟨n, ?_, ?_⟩
  · intro he
    have hh := congrArg Subtype.val (DFunLike.congr_fun he (⟨a, ha⟩ : F))
    exact hab (hh.symm.trans (hmove ()))
  · change σ.support.card ≤ _
    apply Finset.card_le_card_of_injOn (fun x : F => (x : X)) _ Subtype.val_injective.injOn
    intro x hx
    refine Finset.mem_filter.mpr ⟨?_, x.property⟩
    by_contra hxs
    apply Equiv.Perm.mem_support.mp hx
    exact Subtype.ext (hs r x.val hxs)

/-- A normalizer that moves a fixed point while preserving a Sylow orbit
can be replaced by one whose motion on fixed points is at most twice the
number of fixed points used by a supported subgroup meeting that orbit. -/
theorem exists_normalizer_motion_of_orbit_translator {G X : Type*} [Group G] [Finite G]
    [Fintype X] [DecidableEq X] [MulAction G X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {H : Subgroup G} (hPH : (P : Subgroup G) ≤ H) (s : Finset X)
    (hs : ∀ z : H, ∀ x ∉ s, z • x = x)
    {a y : X} (ha : a ∈ fixedPoints (P : Subgroup G) X) (t : H) (ht : t • a = y)
    (r : Subgroup.normalizer (P : Set G)) (hr : r • a ≠ a)
    (hy : r • y ∈ orbit (P : Subgroup G) y) :
    let N := Subgroup.normalizer (P : Set G)
    let F := normalizerFixedPoints (X := X) (P : Subgroup G)
    ∃ n : N, toPermHom N F n ≠ 1 ∧
      (toPermHom N F n).support.card ≤ 2 * (s.filter (· ∈ fixedPoints (P : Subgroup G) X)).card := by
  dsimp only
  let N := Subgroup.normalizer (P : Set G)
  let F := normalizerFixedPoints (X := X) (P : Subgroup G)
  let c := (r : G)
  let cH := H.map (MulAut.conj c).toMonoidHom
  let K := H ⊔ cH
  let S := s ∪ s.image (fun x => c • x)
  have haF : a ∈ F := ha
  have hra : (c • a) ∈ F := F.smul_mem r haF
  obtain ⟨u, hu⟩ := mem_orbit_iff.mp hy
  let first := (u : G) * t.val
  let second := c * t.val * c⁻¹
  have hfirst : first ∈ H := H.mul_mem (hPH u.property) t.property
  have hsecond : second ∈ cH := ⟨t.val, t.property, rfl⟩
  let v : K := ⟨second⁻¹ * first,
    K.mul_mem (K.inv_mem ((show cH ≤ K from le_sup_right) hsecond))
      ((show H ≤ K from le_sup_left) hfirst)⟩
  have hfa : first • a = c • y := by
    rw [show first = (u : G) * t.val from rfl, mul_smul, show t.val • a = y from ht]
    exact hu
  have hsa : second • (c • a) = c • y := by
    simp only [second, mul_smul, inv_smul_smul, show t.val • a = y from ht]
  have hv : v • a = c • a := by
    change (second⁻¹ * first) • a = c • a
    rw [mul_smul, hfa, ← hsa, inv_smul_smul]
  have hK : K ≤ fixingSubgroup G ((S : Set X)ᶜ) := by
    apply sup_le
    · intro z hz
      apply (mem_fixingSubgroup_iff G).mpr
      intro x hx
      exact hs ⟨z, hz⟩ x (fun h => hx (Finset.mem_union_left _ h))
    · rintro z ⟨w, hw, rfl⟩
      apply (mem_fixingSubgroup_iff G).mpr
      intro x hx
      change (c * w * c⁻¹) • x = x
      have hn : c⁻¹ • x ∉ s := fun hm =>
        hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, smul_inv_smul c x⟩))
      simp only [mul_smul, show w • (c⁻¹ • x) = c⁻¹ • x from hs ⟨w, hw⟩ _ hn,
        smul_inv_smul]
  obtain ⟨n, hn, hmotion⟩ := exists_normalizer_motion_of_subgroup P
    (show (P : Subgroup G) ≤ K from hPH.trans le_sup_left)
    (fun h => hr h.symm) ha hra v hv S
    (fun z x hx => (mem_fixingSubgroup_iff G).mp (hK z.property) x hx)
  have hfilter : (s.image (fun x => c • x)).filter (· ∈ fixedPoints (P : Subgroup G) X)
      = (s.filter (· ∈ fixedPoints (P : Subgroup G) X)).image (fun x => c • x) := by
    rw [Finset.filter_image]
    congr 1
    apply Finset.filter_congr
    intro x _
    change (r • x ∈ F) ↔ x ∈ F
    exact ⟨fun h => inv_smul_smul r x ▸ F.smul_mem r⁻¹ h, F.smul_mem r⟩
  refine ⟨n, hn, hmotion.trans ?_⟩
  rw [show S = s ∪ s.image (fun x => c • x) from rfl, Finset.filter_union, hfilter]
  have hc : Function.Injective (fun x : X => c • x) := (toPerm c).injective
  exact (Finset.card_union_le _ _).trans (by
    rw [Finset.card_image_of_injective _ hc, Nat.two_mul])

end Erdos1163

/-- info: 'Erdos1163.sylow_normalizer_isMultiplyPretransitive_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.sylow_normalizer_isMultiplyPretransitive_fixedPoints
