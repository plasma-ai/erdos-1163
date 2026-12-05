module

public import Erdos1162.BoundedIndexNormalSubgroups
public import Erdos1162.SmallGeneratingSets
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! Surjections onto a finite 2-group.

Let `G` and `Q` be finite 2-groups, `π` a surjective homomorphism from `G` onto a product of
finite groups of order at most `M`, and `F` a normal subgroup of `Q`, and suppose every normal
subgroup of `G` inside `G' ∩ ker π` is the normal closure of at most `d` elements. The number of
surjections `G → Q` is bounded by a factor depending only on `|G|`, `|Q|`, `M` and `|[F, Q]|`,
times `|[F, Q]| ^ d * |C_Q(F)| ^ rk(G)`.

A surjection `f` is classified by at most `⌊log₂ |Q|⌋` members of a small generating set of `G`
whose images generate `Q`, together with those images. Within a class, `f` is known on the
subgroup `V` these members generate, so the normal closure `N` of the elements of `V` that `f`
maps into `F` is fixed and `f(N) = F`. The restriction of `f` to `N` is fixed by the normal
subgroup `[N, G] ∩ ker π ∩ ker f` and by the values of `f` at coset representatives of it in
`[N, G]`. Given that restriction, `f` is fixed up to an element of `C_Q(F)` at each of `rk(G)`
generators, since the coset `f(g) C_Q(F)` is fixed by how `f(g)` conjugates `F = f(N)`. -/

public section

namespace Erdos1162

open Subgroup
open scoped commutatorElement

variable {G Q : Type*} [Group G] [Group Q]

/-- Homomorphisms `G → Q` that agree on a normal subgroup `N` and map it onto `F` differ at each
element of `G` by an element of the centralizer `C_Q(F)`. So a set of them has at most
`|C_Q(F)| ^ |S|` members for every generating set `S` of `G`. -/
theorem ncard_le_card_centralizer_pow_of_eqOn [Finite Q] {s : Set (G →* Q)} {N : Subgroup G}
    [N.Normal] {F : Subgroup Q} (hF : ∀ f ∈ s, N.map f = F)
    (hN : ∀ f ∈ s, ∀ f' ∈ s, ∀ x ∈ N, f x = f' x) {S : Finset G}
    (hS : closure (S : Set G) = ⊤) :
    s.ncard ≤ Nat.card (centralizer (F : Set Q)) ^ S.card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
  · simp
  -- `f g` and `f₁ g` conjugate `F = f₁(N)` in the same way.
  have hmem : ∀ f ∈ s, ∀ g : G, (f₁ g)⁻¹ * f g ∈ centralizer (F : Set Q) := by
    intro f hf g
    rw [mem_centralizer_iff]
    intro y hy
    rw [SetLike.mem_coe, ← hF f₁ hf₁] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    have hconj := hN f hf f₁ hf₁ _ (Normal.conj_mem inferInstance n hn g)
    simp only [map_mul, map_inv] at hconj
    rw [hN f hf f₁ hf₁ n hn] at hconj
    calc f₁ n * ((f₁ g)⁻¹ * f g) = (f₁ g)⁻¹ * (f₁ g * f₁ n * (f₁ g)⁻¹) * f g := by group
      _ = (f₁ g)⁻¹ * (f g * f₁ n * (f g)⁻¹) * f g := by rw [hconj]
      _ = (f₁ g)⁻¹ * f g * f₁ n := by group
  calc s.ncard ≤ (Set.univ : Set (S → centralizer (F : Set Q))).ncard := by
        refine Set.ncard_le_ncard_of_injOn
          (fun f x => if hf : f ∈ s then ⟨(f₁ x)⁻¹ * f x, hmem f hf x⟩ else 1)
          (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite _)
        intro f hf f' hf' hff'
        refine MonoidHom.eq_of_eqOn_dense hS fun x hx => ?_
        have hx' := congrArg Subtype.val (congrFun hff' ⟨x, hx⟩)
        simpa [hf, hf'] using hx'
    _ = Nat.card (centralizer (F : Set Q)) ^ S.card := by
        rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_finsetCard]

/-- Homomorphisms `G → Q` that vanish on a subgroup `H` are determined on a subgroup `K` by
their values at representatives of the cosets of `H` in `K`. So if every subset of `s` whose
members agree on `K` has at most `n` members, then `s` has at most `|Q| ^ [K : H] * n`
members. -/
theorem ncard_le_pow_relIndex_mul_of_le_ker [Finite G] [Finite Q] {s : Set (G →* Q)}
    {H K : Subgroup G} (hH : ∀ f ∈ s, H ≤ f.ker) {n : ℕ}
    (hn : ∀ s' ⊆ s, (∀ f ∈ s', ∀ f' ∈ s', ∀ x ∈ K, f x = f' x) → s'.ncard ≤ n) :
    s.ncard ≤ Nat.card Q ^ H.relIndex K * n := by
  have : Finite (G →* Q) := FunLike.finite (G →* Q)
  calc s.ncard ≤ (Set.univ : Set (K ⧸ H.subgroupOf K → Q)).ncard * n := by
        refine ncard_le_ncard_mul_of_mapsTo (fun f q => f (q.out : K)) (Set.toFinite _)
          (Set.toFinite _) (Set.mapsTo_univ _ _) fun c _ => hn _ Set.inter_subset_left ?_
        -- Two homomorphisms with the same values at the representatives agree on `K`.
        rintro f ⟨hf, hfc⟩ f' ⟨hf', hf'c⟩ x hx
        have key : ∀ f'' ∈ s,
            f'' x = f'' ((QuotientGroup.mk ⟨x, hx⟩ : K ⧸ H.subgroupOf K).out : K) := by
          intro f'' hf''
          obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) ⟨x, hx⟩
          rw [hh, Subgroup.coe_mul, map_mul,
            MonoidHom.mem_ker.mp (hH f'' hf'' (mem_subgroupOf.mp h.2)), mul_one]
        rw [key f hf, key f' hf']
        exact congrFun ((Set.mem_singleton_iff.mp hfc).trans (Set.mem_singleton_iff.mp hf'c).symm)
          (QuotientGroup.mk ⟨x, hx⟩)
    _ = Nat.card Q ^ H.relIndex K * n := by rw [Set.ncard_univ, Nat.card_fun]; rfl

/-- **Surjections agreeing on a subgroup.** Let `G` and `Q` be finite 2-groups, `π : G →* P`, and
`F` a normal subgroup of `Q`, and suppose `d_G(U) ≤ d` for every normal subgroup `U` of `G` with
`U ≤ G' ∩ ker π`. Let `V ≤ G` and `f₀ : G →* Q` with `f₀(V) = Q`, and let `N` be the normal
closure of the elements of `V` that `f₀` maps into `F`. If `|π(N)| ≤ X`, then at most
`|[F, Q]| ^ d * |Q| ^ (X * |[F, Q]|) * |C_Q(F)| ^ rk(G)` surjections `G → Q` agree with `f₀` on
`V`. -/
theorem ncard_surjective_eqOn_le [Finite G] [Finite Q] (hG : IsPGroup 2 G) (hQ : IsPGroup 2 Q)
    {P : Type*} [Group P] [Finite P] (π : G →* P) (F : Subgroup Q) [F.Normal] {d X : ℕ}
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d)
    {V : Subgroup G} {f₀ : G →* Q} (hV : V.map f₀ = ⊤)
    (hX : Nat.card ((normalClosure ((V ⊓ F.comap f₀ : Subgroup G) : Set G)).map π) ≤ X)
    {s : Set (G →* Q)} (hs : ∀ f ∈ s, Function.Surjective f ∧ ∀ x ∈ V, f x = f₀ x) :
    s.ncard ≤ Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
      Nat.card Q ^ (X * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) *
      Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
  have : Finite (G →* Q) := FunLike.finite (G →* Q)
  -- The elements `T` of `V` mapped into `F`, their normal closure `N`, the bracket `K = [N, G]`
  -- and `E = K ∩ ker π`.
  obtain ⟨T, hT⟩ : ∃ T : Subgroup G, T = V ⊓ F.comap f₀ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Subgroup G, N = normalClosure (T : Set G) := ⟨_, rfl⟩
  have hNn : N.Normal := by rw [hN]; infer_instance
  obtain ⟨K, hK⟩ : ∃ K : Subgroup G, K = ⁅N, ⊤⁆ := ⟨_, rfl⟩
  have hKn : K.Normal := by rw [hK]; infer_instance
  obtain ⟨E, hE⟩ : ∃ E : Subgroup G, E = K ⊓ π.ker := ⟨_, rfl⟩
  have hEn : E.Normal := by rw [hE]; infer_instance
  rw [← hT, ← hN] at hX
  have hKN : K ≤ N := hK ▸ commutator_le_left N ⊤
  have hEK : E ≤ K := hE ▸ inf_le_left
  have hEle : E ≤ commutator G ⊓ π.ker := by
    rw [hE, hK, _root_.commutator_def]
    exact inf_le_inf_right _ (commutator_mono le_top le_rfl)
  -- Every `f ∈ s` maps `N` onto `F` and `K` onto `[F, Q]`.
  have hNF : ∀ f ∈ s, N.map f = F := by
    intro f hf
    have hTF : f '' (T : Set G) = F := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hT] at hx
        rw [(hs f hf).2 x (mem_inf.mp hx).1]
        exact (mem_inf.mp hx).2
      · intro hy
        obtain ⟨x, hxV, rfl⟩ : y ∈ V.map f₀ := hV ▸ mem_top y
        refine ⟨x, ?_, (hs f hf).2 x hxV⟩
        rw [hT]
        exact mem_inf.mpr ⟨hxV, hy⟩
    rw [hN, map_normalClosure _ _ (hs f hf).1, hTF, normalClosure_eq_self]
  have hKF : ∀ f ∈ s, K.map f = ⁅F, ⊤⁆ := by
    intro f hf
    rw [hK, map_commutator, hNF f hf, map_top_of_surjective _ (hs f hf).1]
  -- `N` is generated by `T` and `K`, since `c t c⁻¹ = ⁅c, t⁆ t`.
  have hNTK : N ≤ T ⊔ K := by
    rw [hN]
    refine (closure_le _).mpr ?_
    intro x hx
    obtain ⟨t, ht, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    have hct : c * t * c⁻¹ = ⁅c, t⁆ * t := by rw [commutatorElement_def]; group
    rw [hct]
    refine mul_mem (mem_sup_right ?_) (mem_sup_left ht)
    rw [hK, commutator_comm]
    exact commutator_mem_commutator (mem_top c) (by rw [hN]; exact subset_normalClosure ht)
  -- `|[F, Q]|` is a power of two.
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup ⁅F, ⊤⁆)
  -- For `f ∈ s`, the subgroup `E ⊓ ker f` has index at most `|[F, Q]|` in `E`.
  have hEγ : ∀ f ∈ s, (E ⊓ f.ker).relIndex E ≤ 2 ^ a := by
    intro f hf
    rw [inf_relIndex_left, relIndex_ker, ← ha, ← hKF f hf]
    exact card_le_of_le (map_mono hEK)
  -- `E` has index `|π(K)| ≤ |π(N)| ≤ X` in `K`.
  have hEK' : E.relIndex K ≤ X := by
    rw [hE, inf_relIndex_left, relIndex_ker]
    exact (card_le_of_le (map_mono hKN)).trans hX
  -- Count `f` by the subgroup `H = E ⊓ ker f`, then by the values of `f` at representatives of
  -- the cosets of `H` in `K`, then by the centralizer choices at `rk(G)` generators.
  calc s.ncard ≤ {H : Subgroup G | H.Normal ∧ H ≤ E ∧ H.relIndex E ≤ 2 ^ a}.ncard *
        (Nat.card Q ^ (X * 2 ^ a) * Nat.card (centralizer (F : Set Q)) ^ Group.rank G) := by
        refine ncard_le_ncard_mul_of_mapsTo (fun f => E ⊓ f.ker) (Set.toFinite _)
          (Set.toFinite _) (fun f hf => by exact ⟨inferInstance, inf_le_left, hEγ f hf⟩) ?_
        rintro H ⟨-, hHE, hHa⟩
        -- `H` has index at most `X * |[F, Q]|` in `K`.
        have hHK : H.relIndex K ≤ X * 2 ^ a := by
          rw [← relIndex_mul_relIndex H E K hHE hEK, mul_comm X]
          exact Nat.mul_le_mul hHa hEK'
        calc _ ≤ Nat.card Q ^ H.relIndex K * Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
              refine ncard_le_pow_relIndex_mul_of_le_ker ?_ ?_
              · rintro f ⟨-, hfH⟩
                rw [← Set.mem_singleton_iff.mp hfH]
                exact inf_le_right
              · intro s' hs' hs'K
                obtain ⟨S, hScard, hS⟩ := Group.rank_spec G
                rw [← hScard]
                refine ncard_le_card_centralizer_pow_of_eqOn (fun f hf => hNF f (hs' hf).1) ?_ hS
                intro f hf f' hf' x hx
                -- `f` and `f'` agree on `T ≤ V` and on `K`, hence on `N`.
                have hTe : T ≤ f.eqLocus f' := by
                  intro y hy
                  rw [hT] at hy
                  exact ((hs f (hs' hf).1).2 y (mem_inf.mp hy).1).trans
                    ((hs f' (hs' hf').1).2 y (mem_inf.mp hy).1).symm
                exact sup_le hTe (fun y hy => hs'K f hf f' hf' y hy) (hNTK hx)
          _ ≤ Nat.card Q ^ (X * 2 ^ a) * Nat.card (centralizer (F : Set Q)) ^ Group.rank G :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.card_pos hHK)
    _ ≤ 2 ^ (a * d) *
          (Nat.card Q ^ (X * 2 ^ a) * Nat.card (centralizer (F : Set Q)) ^ Group.rank G) :=
        Nat.mul_le_mul_right _ (ncard_normal_relIndex_le_two_pow_le hG E
          (fun L hL hLE => hd L hL (hLE.trans hEle)) a)
    _ = Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d * Nat.card Q ^ (X * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) *
          Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
        rw [ha, ← pow_mul, mul_assoc]

/-- **Surjections onto a finite 2-group.** Let `G` and `Q` be finite 2-groups, `π` a surjective
homomorphism from `G` onto a product `∏ i, P i` of finitely many finite groups, and `F` a normal
subgroup of `Q`. Let `M ≥ 1` and `d` be natural numbers with `|P i| ≤ M` for every `i` and
`d_G(U) ≤ d` for every normal subgroup `U` of `G` with `U ≤ G' ∩ ker π`. Put
`ℓ = ⌊log₂ |Q|⌋` and `γ = |[F, Q]|`. Then the number of surjective homomorphisms `G → Q` is at
most `(⌊log₂ |G|⌋ + 1) ^ ℓ * |Q| ^ ℓ * γ ^ d * |Q| ^ ((M ^ ℓ * γ) ^ |F|) * |C_Q(F)| ^ rk(G)`. -/
theorem card_surjective_le_mul_card_centralizer_pow [Finite G] [Finite Q] (hG : IsPGroup 2 G)
    (hQ : IsPGroup 2 Q) {I : Type*} [Finite I] {P : I → Type*} [∀ i, Group (P i)]
    [∀ i, Finite (P i)] (π : G →* ((i : I) → P i)) (hπ : Function.Surjective π)
    (F : Subgroup Q) [F.Normal] {M d : ℕ} (hM : 1 ≤ M) (hPM : ∀ i, Nat.card (P i) ≤ M)
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d) :
    Nat.card {f : G →* Q // Function.Surjective f} ≤
      (Nat.log 2 (Nat.card G) + 1) ^ Nat.log 2 (Nat.card Q) *
        Nat.card Q ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
        Nat.card Q ^ ((M ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) ^
          Nat.card F) *
        Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
  classical
  have : Finite (G →* Q) := FunLike.finite (G →* Q)
  have := Fintype.ofFinite I
  obtain ⟨S, hScard, hS, hS1⟩ := exists_finset_closure_eq_top_subsingleton_coordinates π hπ
  -- The generators of `S`, with the identity at the extra place `none`.
  let g : Option S → G := fun o => o.elim 1 (↑)
  have hg : closure (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact closure_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  -- The class of `f`: `⌊log₂ |Q|⌋` places whose images under `f` generate `Q`, and those images.
  let κ : (G →* Q) → (Fin (Nat.log 2 (Nat.card Q)) → Option S) ×
      (Fin (Nat.log 2 (Nat.card Q)) → Q) := fun f =>
    (Classical.epsilon fun u => closure (Set.range (f ∘ g ∘ u)) = ⊤,
      f ∘ g ∘ Classical.epsilon fun u => closure (Set.range (f ∘ g ∘ u)) = ⊤)
  have hκ : ∀ f : G →* Q, Function.Surjective f →
      closure (Set.range (f ∘ g ∘ (κ f).1)) = ⊤ := by
    intro f hf
    refine Classical.epsilon_spec (p := fun u => closure (Set.range (f ∘ g ∘ u)) = ⊤) ?_
    refine exists_fin_log_closure_range_comp_eq_top (f ∘ g) ?_
    rw [Set.range_comp, ← MonoidHom.map_closure, hg, map_top_of_surjective f hf]
  rw [show Nat.card {f : G →* Q // Function.Surjective f} =
    {f : G →* Q | Function.Surjective f}.ncard from Nat.card_coe_set_eq _]
  calc {f : G →* Q | Function.Surjective f}.ncard
      ≤ (Set.univ : Set ((Fin (Nat.log 2 (Nat.card Q)) → Option S) ×
          (Fin (Nat.log 2 (Nat.card Q)) → Q))).ncard *
        (Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
          Nat.card Q ^ (M ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) *
          Nat.card (centralizer (F : Set Q)) ^ Group.rank G) := by
        refine ncard_le_ncard_mul_of_mapsTo κ (Set.toFinite _) (Set.toFinite _)
          (Set.mapsTo_univ _ _) ?_
        rintro ⟨u, w⟩ -
        rcases ({f : G →* Q | Function.Surjective f} ∩ κ ⁻¹' {(u, w)}).eq_empty_or_nonempty with
          h | ⟨f₀, hf₀, hf₀c⟩
        · rw [h, Set.ncard_empty]
          exact Nat.zero_le _
        have hu₀ : (κ f₀).1 = u := congrArg Prod.fst (Set.mem_singleton_iff.mp hf₀c)
        refine ncard_surjective_eqOn_le hG hQ π F hd (V := closure (Set.range (g ∘ u)))
          (f₀ := f₀) ?_ ?_ ?_
        · rw [MonoidHom.map_closure, ← Set.range_comp, ← hu₀]
          exact hκ f₀ hf₀
        · -- The coordinates in which the chosen generators are nontrivial.
          let J : Finset I := Finset.univ.biUnion fun j => {i | π (g (u j)) i ≠ 1}.toFinset
          have hJ : J.card ≤ Nat.log 2 (Nat.card Q) := by
            refine Finset.card_biUnion_le.trans ?_
            calc ∑ j, {i | π (g (u j)) i ≠ 1}.toFinset.card
                ≤ ∑ _j : Fin (Nat.log 2 (Nat.card Q)), 1 := by
                  refine Finset.sum_le_sum fun j _ => Finset.card_le_one.mpr ?_
                  intro i hi i' hi'
                  rw [Set.mem_toFinset] at hi hi'
                  rcases hu : u j with _ | ⟨x, hx⟩
                  · simp [g, hu] at hi
                  · simp only [g, hu, Option.elim_some] at hi hi'
                    exact hS1 x hx hi hi'
              _ = Nat.log 2 (Nat.card Q) := by simp
          -- The elements supported on `J` form a normal subgroup containing `π(V)`.
          let R : ((i : I) → P i) →* ((i : {i // i ∉ J}) → P i) :=
            MonoidHom.pi fun i => Pi.evalMonoidHom P i.1
          have hgen : ∀ j, π (g (u j)) ∈ R.ker := by
            intro j
            rw [MonoidHom.mem_ker]
            funext ⟨i, hi⟩
            by_contra h
            exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa [R] using h⟩)
          have hVR : closure (Set.range (g ∘ u)) ≤ R.ker.comap π := by
            refine (closure_le _).mpr ?_
            rintro _ ⟨j, rfl⟩
            exact hgen j
          have hNR : (normalClosure ((closure (Set.range (g ∘ u)) ⊓ F.comap f₀ :
              Subgroup G) : Set G)).map π ≤ R.ker := by
            refine (map_normalClosure_le _ _).trans (normalClosure_le_normal ?_)
            rintro _ ⟨x, hx, rfl⟩
            exact hVR (mem_inf.mp hx).1
          calc _ ≤ Nat.card ((i : J) → P i) := by
                refine Nat.card_le_card_of_injective
                  (fun y (i : J) => (y : (i : I) → P i) i) ?_
                intro y y' hyy'
                refine Subtype.ext (funext fun i => ?_)
                by_cases hi : i ∈ J
                · exact congrFun hyy' ⟨i, hi⟩
                · have h1 := congrFun (MonoidHom.mem_ker.mp (hNR y.2)) ⟨i, hi⟩
                  have h2 := congrFun (MonoidHom.mem_ker.mp (hNR y'.2)) ⟨i, hi⟩
                  simp only [R, MonoidHom.pi_apply, Pi.evalMonoidHom_apply, Pi.one_apply] at h1 h2
                  rw [h1, h2]
            _ = ∏ i : J, Nat.card (P i) := Nat.card_pi
            _ ≤ M ^ J.card := by
                simpa using Finset.prod_le_pow_card Finset.univ (fun i : J => Nat.card (P i)) M
                  fun i _ => hPM i
            _ ≤ M ^ Nat.log 2 (Nat.card Q) := Nat.pow_le_pow_right hM hJ
        · rintro f ⟨hf, hfc⟩
          refine ⟨hf, fun x hx => ?_⟩
          have hfc' := Set.mem_singleton_iff.mp hfc
          have hu : (κ f).1 = u := congrArg Prod.fst hfc'
          have hfw : f ∘ g ∘ u = w := by
            rw [← hu]
            exact congrArg Prod.snd hfc'
          have hf₀w : f₀ ∘ g ∘ u = w := by
            rw [← hu₀]
            exact congrArg Prod.snd (Set.mem_singleton_iff.mp hf₀c)
          refine MonoidHom.eqOn_closure (fun y hy => ?_) hx
          obtain ⟨j, rfl⟩ := hy
          exact (congrFun hfw j).trans (congrFun hf₀w j).symm
    _ ≤ (Nat.log 2 (Nat.card G) + 1) ^ Nat.log 2 (Nat.card Q) *
          Nat.card Q ^ Nat.log 2 (Nat.card Q) *
          (Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
            Nat.card Q ^ ((M ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) ^
              Nat.card F) *
            Nat.card (centralizer (F : Set Q)) ^ Group.rank G) := by
        rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Finite.card_option,
          Nat.card_eq_finsetCard, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
        gcongr
        · exact Nat.card_pos
        · exact Nat.le_self_pow Nat.card_pos.ne' _
    _ = _ := by ring

end Erdos1162
