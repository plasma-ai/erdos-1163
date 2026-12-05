module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Greedy halving of orbits by fixing few points

Let `G` act on a finite set `X` with `|X| ≥ 2` so that no subgroup maps onto `S_k`, where `k > 0`.
Then some set of at most `k` points has a pointwise stabilizer whose orbits all have size at most
`(1 - 1/(4k))|X|` (`exists_shrinking_set`), and repeatedly shrinking the unique orbit larger than
half gives a set of at most `4k²` points whose pointwise stabilizer has all orbits of size at most
`|X|/2` (`exists_halving_set`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162.GreedyHalving

variable {G X : Type} [Group G] [Fintype X] [MulAction G X]

omit [Fintype X] in
private theorem index_insert (s : Finset X) (x : X) [DecidableEq X] :
    (fixingSubgroup G (↑(insert x s) : Set X)).index =
      (orbit (fixingSubgroup G (s : Set X)) x).ncard * (fixingSubgroup G (s : Set X)).index := by
  let H := fixingSubgroup G (s : Set X)
  let K := fixingSubgroup G (↑(insert x s) : Set X)
  have hle : K ≤ H := fixingSubgroup_antitone G X (fun y hy => Finset.mem_insert_of_mem hy)
  have he : K.subgroupOf H = stabilizer H x := by
    ext g
    change g.val ∈ fixingSubgroup G _ ↔ g.val • x = x
    rw [mem_fixingSubgroup_iff]
    constructor
    · exact fun h => h x (Finset.mem_insert_self ..)
    · intro h y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h
      · exact (mem_fixingSubgroup_iff _).mp g.property y hy
  change K.index = (orbit H x).ncard * H.index
  rw [← Subgroup.relIndex_mul_index hle, Subgroup.relIndex,he,index_stabilizer]

private theorem index_le_half {k : ℕ} (s : Finset X) (hs : s.card = k)
    (hsection : ∀ H : Subgroup G, ∀ f : H →* Perm (Fin k), ¬Function.Surjective f) :
    2*(fixingSubgroup G (s : Set X)).index ≤ (Nat.card X).choose k * k.factorial := by
  classical
  let T := stabilizer G (s : Set X)
  let P := fixingSubgroup G (s : Set X)
  let f := MulAction.toPermHom T (s : Set X)
  let e : (s : Set X) ≃ Fin k := Finite.equivFinOfCardEq (by simpa using hs)
  have hproper : f.range ≠ ⊤ := by
    intro h
    apply hsection T (e.permCongrHom.toMonoidHom.comp f)
    exact e.permCongrHom.surjective.comp (MonoidHom.range_eq_top.mp h)
  have hker : f.ker = P.subgroupOf T := by
    ext g
    change (MulAction.toPerm g : Perm (s : Set X)) = 1 ↔ g.val ∈ fixingSubgroup G (s : Set X)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      exact congrArg Subtype.val (Equiv.congr_fun h ⟨y,hy⟩)
    · intro h
      exact Equiv.ext fun y => Subtype.ext (h y y.property)
  have hsize : 2*Nat.card f.range ≤ k.factorial := by
    have h2 : 2 ≤ f.range.index := by
      have := f.range.index_ne_zero_of_finite
      have := mt Subgroup.index_eq_one.mp hproper
      omega
    have h := Nat.mul_le_mul_right (Nat.card f.range) h2
    rw [Subgroup.index_mul_card,Nat.card_perm,show Nat.card (s : Set X) = k by simpa using hs] at h
    exact h
  let A : Set.powersetCard X k := ⟨s,hs⟩
  have ht : T.index ≤ (Nat.card X).choose k := by
    change (stabilizer G (A : Set X)).index ≤ _
    rw [← Set.powersetCard.stabilizer_coe (G := G) A,index_stabilizer,← Set.powersetCard.card]
    exact (Set.ncard_univ _ ▸ Set.ncard_le_ncard (Set.subset_univ _))
  have hle : P ≤ T := fixingSubgroup_le_stabilizer G _
  have hi : P.relIndex T = Nat.card f.range := by
    change (P.subgroupOf T).index = _
    rw [← hker,Subgroup.index_ker]
  rw [← Subgroup.relIndex_mul_index hle,hi,← Nat.mul_assoc]
  exact (Nat.mul_le_mul hsize ht).trans_eq (Nat.mul_comm ..)

/-- Excluding a symmetric section forces a small set of points to reduce every orbit.
The loss of one part in four times k avoids a small-index classification. -/
theorem exists_shrinking_set {k : ℕ} (hk : 0 < k) (hn : 2 ≤ Nat.card X)
    (hsection : ∀ H : Subgroup G, ∀ f : H →* Perm (Fin k), ¬Function.Surjective f) :
    ∃ s : Finset X, s.card ≤ k ∧ ∀ x : X,
      ((orbit (fixingSubgroup G (s : Set X)) x).ncard : ℝ) ≤
        (1 - 1/(4*k:ℝ)) * Nat.card X := by
  classical
  let n := Nat.card X
  let a := 1 - 1/(4*k:ℝ)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 1/(4*k:ℝ) ≤ 1/4 := by gcongr; linarith
  have ha : 3/4 ≤ a := by dsimp [a]; linarith
  have hlarge : 1 ≤ a*n := by
    have hn' : (2:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n),hn']
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ k) :
      ∃ s : Finset X, s.card = i ∧ (a*n)^i ≤ ((fixingSubgroup G (s : Set X)).index : ℝ) := by
    induction i with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨s,hs,hi'⟩ := ih (by omega)
      obtain ⟨x,hx⟩ := h s (hs ▸ (by omega))
      have hx' : x ∉ s := by
        intro hxs
        have ho : orbit (fixingSubgroup G (s : Set X)) x = {x} := by
          ext y
          constructor
          · rintro ⟨g,rfl⟩
            exact (mem_fixingSubgroup_iff _).mp g.property x hxs
          · rintro rfl
            exact mem_orbit_self _
        rw [ho,Set.ncard_singleton,Nat.cast_one] at hx
        exact (not_lt_of_ge hlarge) hx
      refine ⟨insert x s,by simp [hx',hs],?_⟩
      rw [pow_succ',index_insert,Nat.cast_mul]
      exact mul_le_mul hx.le hi' (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  obtain ⟨s,hs,hg⟩ := grow k le_rfl
  have hu := index_le_half (G := G) s hs hsection
  have hpow : 2*(fixingSubgroup G (s : Set X)).index ≤ n^k :=
    hu.trans (by rw [Nat.mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow ..)
  have hgap : 3/4 ≤ a^k := by
    have hb := one_add_mul_le_pow (a := -(1/(4*k:ℝ))) (by linarith : -2 ≤ -(1/(4*k:ℝ))) k
    have hh : (k:ℝ)*(1/(4*k:ℝ)) = 1/4 := by field_simp
    dsimp [a]
    rw [sub_eq_add_neg]
    linarith only [hb,hh]
  rw [mul_pow] at hg
  have hp : 0 < (n:ℝ)^k := by positivity
  have hreal : (2:ℝ)*(fixingSubgroup G (s : Set X)).index ≤ (n:ℝ)^k := by exact_mod_cast hpow
  nlinarith only [mul_le_mul_of_nonneg_right hgap hp.le,hg,hreal,hp]

/-- Repeatedly shrink the unique orbit larger than half the original degree. -/
theorem exists_halving_set {k : ℕ} (hk : 0 < k) (hn : 2 ≤ Nat.card X)
    (hsection : ∀ H : Subgroup G, ∀ f : H →* Perm (Fin k), ¬Function.Surjective f) :
    ∃ s : Finset X, s.card ≤ 4*k*k ∧ ∀ x : X,
      2*(orbit (fixingSubgroup G (s : Set X)) x).ncard ≤ Nat.card X := by
  classical
  let n : ℝ := Nat.card X
  let d := n/(8*k)
  have hd : 8*(k:ℝ)*d = n := by dsimp [d]; field_simp
  have hl (i : ℕ) : ∃ s : Finset X, s.card ≤ i*k ∧ ∀ x : X,
      ((orbit (fixingSubgroup G (s : Set X)) x).ncard : ℝ) ≤ max (n/2) (n-i*d) := by
    induction i with
    | zero =>
      refine ⟨∅,by simp,fun x => ?_⟩
      simp only [Nat.cast_zero,zero_mul,sub_zero]
      apply le_trans _ (le_max_right ..)
      dsimp only [n]
      exact_mod_cast ((Set.ncard_le_ncard (Set.subset_univ (orbit (fixingSubgroup G (↑(∅ : Finset X) : Set X)) x))).trans_eq (Set.ncard_univ X))
    | succ i ih =>
      obtain ⟨s,hs,h⟩ := ih
      let H := fixingSubgroup G (s : Set X)
      by_cases done : ∀ x : X, ((orbit H x).ncard : ℝ) ≤ n/2
      · exact ⟨s,hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
          fun x => (done x).trans (le_max_left ..)⟩
      push Not at done
      obtain ⟨x,hx⟩ := done
      let O : SubMulAction H X := ⟨orbit H x,fun g y hy => by
        obtain ⟨u,rfl⟩ := hy
        exact ⟨g*u,mul_smul ..⟩⟩
      have hO : Nat.card O = (orbit H x).ncard := Nat.card_coe_set_eq _
      have hO₂ : 2 ≤ Nat.card O := by
        rw [hO]
        have hn' : (2:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
        have : (1:ℝ) < (orbit H x).ncard := by linarith
        exact_mod_cast this
      have hsect (K : Subgroup H) (f : K →* Perm (Fin k)) (hf : Function.Surjective f) : False := by
        let e := K.equivMapOfInjective H.subtype Subtype.val_injective
        exact hsection _ (f.comp e.symm.toMonoidHom) (hf.comp e.symm.surjective)
      let : Fintype O := Fintype.ofFinite _
      obtain ⟨t,ht,ht'⟩ := exists_shrinking_set (G := H) (X := O) hk hO₂ hsect
      let u := s ∪ t.image Subtype.val
      have hsu : ∀ {y : X}, y ∈ s → y ∈ u := fun hy => Finset.mem_union_left _ hy
      have hsub : fixingSubgroup G (u : Set X) ≤ H :=
        fixingSubgroup_antitone G X (fun _ hy => hsu hy)
      refine ⟨u,?_,fun y => ?_⟩
      · exact (Finset.card_union_le ..).trans ((Nat.add_le_add hs (Finset.card_image_le.trans ht)).trans_eq
          (Nat.succ_mul i k).symm)
      by_cases hy : y ∈ O
      · let y' : O := ⟨y,hy⟩
        have hinc : orbit (fixingSubgroup G (u : Set X)) y ⊆
            Subtype.val '' orbit (fixingSubgroup H (t : Set O)) y' := by
          rintro _ ⟨g,rfl⟩
          let g' : H := ⟨g.val,hsub g.property⟩
          have hg' : g' ∈ fixingSubgroup H (t : Set O) := by
            apply (mem_fixingSubgroup_iff _).mpr
            intro z hz
            exact Subtype.ext ((mem_fixingSubgroup_iff _).mp g.property _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem Subtype.val hz)))
          exact ⟨g' • y',⟨⟨g',hg'⟩,rfl⟩,rfl⟩
        have hc := Set.ncard_le_ncard hinc
        rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc
        have hb := (show ((orbit (fixingSubgroup G (u : Set X)) y).ncard : ℝ) ≤ _ from by exact_mod_cast hc).trans (ht' y')
        rw [hO] at hb
        have hh := h x
        change ((orbit H x).ncard : ℝ) ≤ _ at hh
        have hh' := (le_max_iff.mp hh).resolve_left (not_le.mpr hx)
        have hdiff : n/(8*k) ≤ ((orbit H x).ncard : ℝ)/(4*k) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith only [mul_lt_mul_of_pos_right hx (by positivity : 0 < (8:ℝ)*k)]
        apply le_trans _ (le_max_right ..)
        dsimp only [d] at *
        push_cast
        rw [sub_mul,one_mul,one_div_mul_eq_div] at hb
        linarith
      · have hinc : orbit (fixingSubgroup G (u : Set X)) y ⊆ (orbit H x)ᶜ := by
          rintro _ ⟨g,rfl⟩ hgy
          apply hy
          let g' : H := ⟨g.val,hsub g.property⟩
          change g' • y ∈ O at hgy
          simpa using O.smul_mem g'⁻¹ hgy
        have hc := Set.ncard_le_ncard hinc
        have hsum := Set.ncard_add_ncard_compl (orbit H x)
        have hle : 2*(orbit (fixingSubgroup G (u : Set X)) y).ncard ≤ Nat.card X := by
          have hx' : (Nat.card X:ℝ) < 2*(orbit H x).ncard := by change n < _; linarith
          have hx'' : Nat.card X < 2*(orbit H x).ncard := by exact_mod_cast hx'
          omega
        apply le_trans _ (le_max_left ..)
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        dsimp only [n]
        rw [mul_comm]
        exact_mod_cast hle
  obtain ⟨s,hs,hh⟩ := hl (4*k)
  refine ⟨s,hs,fun x => ?_⟩
  have h := hh x
  push_cast at h
  rw [max_eq_left (by linarith only [hd] : n-4*(k:ℝ)*d ≤ n/2)] at h
  have : (2:ℝ)*(orbit (fixingSubgroup G (s : Set X)) x).ncard ≤ n := by linarith
  dsimp only [n] at this
  exact_mod_cast this

end Erdos1162.GreedyHalving
