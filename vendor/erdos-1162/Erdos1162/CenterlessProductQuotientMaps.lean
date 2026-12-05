module

public import Erdos1162.CenterlessSimpleProduct
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.SurjectionKernelClass
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Quotient maps onto a product of centreless simple groups

Let `J` be a finite group.

* For a simple centreless group `S`, distinct kernels `K₁, …, Kₘ` of surjections `J → S` make
  `J → ∏ₗ J ⧸ Kₗ` surjective (`pi_mk'_surjective`), so `2 ^ m ≤ |J|` and `m ≤ ⌊log₂ |J|⌋`.
  Labelling each surjection by its kernel then gives `|Surj(J, S)| ≤ ⌊log₂ |J|⌋ |Aut(S)|`.
* Let `e : L ≃* ∏ i, S i` decompose a finite group `L` into finitely many finite simple
  centreless groups, and let `N` be a normal subgroup of `L`. The coordinates `i` at which `N` is
  trivial give homomorphisms `L ⧸ N → S i`, which together are injective (`mem_iff_of_normal_pi`).
  So a surjection `J → L ⧸ N` is determined by its coordinates there, each a surjection onto a
  factor, and `|Surj(J, L ⧸ N)| ≤ ∏ i, (1 + |Surj(J, S i)|)`.
* Summing over `N` gives `|Z_J(L)| ≤ ν(L) (1 + k A) ^ |I|` when `|Aut(S i)| ≤ A` for every `i` and
  `⌊log₂ |J|⌋ ≤ k`, where `ν(L)` is the number of normal subgroups of `L`.
-/

@[expose] public section

open Function

namespace Erdos1162

/-- Homomorphisms between finite groups form a finite set. -/
private theorem finite_monoidHom {J A : Type*} [Group J] [Group A] [Finite J] [Finite A] :
    Finite (J →* A) :=
  .of_injective _ DFunLike.coe_injective

attribute [local instance] finite_monoidHom

variable {J S : Type*} [Group J] [Group S]

/-- For a finite group `J` and a simple centreless group `S`, the surjections `J → S` have at most
`⌊log₂ |J|⌋` distinct kernels. -/
theorem card_range_ker_le_log [Finite J] [IsSimpleGroup S] [IsCenterless S] :
    Nat.card (Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker) ≤
      Nat.log 2 (Nat.card J) := by
  classical
  let Λ := Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker
  let := Fintype.ofFinite Λ
  have hnormal (K : Λ) : K.1.Normal := by
    obtain ⟨φ, hφ⟩ := K.2
    rw [← hφ]
    infer_instance
  -- Each quotient `J ⧸ K` by a kernel is isomorphic to `S`.
  have hequiv (K : Λ) : Nonempty (J ⧸ K.1 ≃* S) := by
    obtain ⟨φ, hφ⟩ := K.2
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hφ).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2)⟩
  have hsimple (K : Λ) : IsSimpleGroup (J ⧸ K.1) := (hequiv K).some.isSimpleGroup
  have hcenterless (K : Λ) : IsCenterless (J ⧸ K.1) := .of_mulEquiv (hequiv K).some
  -- The quotients by distinct kernels are independent, so `J` maps onto their product.
  have hsurj := pi_mk'_surjective (K := fun K : Λ => K.1) Subtype.val_injective
  have hle : 2 ^ Nat.card Λ ≤ Nat.card J := by
    calc
      2 ^ Nat.card Λ = 2 ^ (Finset.univ : Finset Λ).card := by
        rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ ∏ K : Λ, Nat.card (J ⧸ K.1) :=
        Finset.pow_card_le_prod _ _ _ fun K _ => Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      _ = Nat.card (∀ K : Λ, J ⧸ K.1) := Nat.card_pi.symm
      _ ≤ Nat.card J := Nat.card_le_card_of_surjective _ hsurj
  exact Nat.le_log_of_pow_le one_lt_two hle

/-- For a finite group `J` and a finite simple centreless group `S`,
`|Surj(J, S)| ≤ ⌊log₂ |J|⌋ |Aut(S)|`. -/
theorem card_surjective_le_log_mul_card_mulAut [Finite J] [Finite S] [IsSimpleGroup S]
    [IsCenterless S] :
    Nat.card {f : J →* S // Surjective f} ≤ Nat.log 2 (Nat.card J) * Nat.card (MulAut S) := by
  let label (φ : {f : J →* S // Surjective f}) :
      Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker :=
    ⟨φ.1.ker, φ, rfl⟩
  calc
    _ ≤ Nat.card (Set.range fun φ : {f : J →* S // Surjective f} => φ.1.ker) *
          Nat.card (MulAut S) :=
      card_surjective_le_card_mul_card_mulAut label fun φ ψ h => congrArg Subtype.val h
    _ ≤ _ := Nat.mul_le_mul_right _ card_range_ker_le_log

variable {L I : Type*} [Group L] {T : I → Type*} [∀ i, Group (T i)]

/-- Let `e : L ≃* ∏ i, T i` with finitely many simple centreless factors, and let `N` be a normal
subgroup of `L`. A surjection `J → L ⧸ N` is determined by its coordinates at the factors where
`N` is trivial, each a surjection onto that factor, so
`|Surj(J, L ⧸ N)| ≤ ∏ i, (1 + |Surj(J, T i)|)`. -/
private theorem card_surjective_quotient_le [Finite J] [Fintype I]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (e : L ≃* ∀ i, T i) (N : Subgroup L) [N.Normal] :
    Nat.card {f : J →* L ⧸ N // Surjective f} ≤
      ∏ i, (Nat.card {g : J →* T i // Surjective g} + 1) := by
  classical
  -- The coordinate `p i : L → T i` and, where `N` lies in its kernel, its quotient `L ⧸ N → T i`.
  let p (i : I) : L →* T i := (Pi.evalMonoidHom T i).comp e.toMonoidHom
  have hp (i : I) : Surjective (p i) := fun t =>
    ⟨e.symm (Pi.mulSingle i t), by simp [p]⟩
  let code (f : {f : J →* L ⧸ N // Surjective f}) (i : I) :
      Option {g : J →* T i // Surjective g} :=
    if h : N ≤ (p i).ker then
      some ⟨(QuotientGroup.lift N (p i) h).comp f.1,
        (QuotientGroup.lift_surjective_of_surjective N (p i) (hp i) h).comp f.2⟩
    else none
  have hcode : Injective code := by
    intro f f' hff'
    apply Subtype.ext
    ext j
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (f.1 j)
    obtain ⟨y', hy'⟩ := QuotientGroup.mk_surjective (f'.1 j)
    -- At each coordinate where `N` is trivial, `y` and `y'` have the same coordinate.
    have hcoord (i : I) (h : N ≤ (p i).ker) : e y i = e y' i := by
      have hi := congrFun hff' i
      simp only [code, h, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hi
      have hj := DFunLike.congr_fun hi j
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hy, ← hy'] at hj
      exact hj
    -- So `e (y⁻¹ y')` lies in the image of `N`, by the normal subgroups of the product.
    have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ e.surjective
    have hmem : e (y⁻¹ * y') ∈ N.map e.toMonoidHom := by
      refine (mem_iff_of_normal_pi _ _).mpr fun i hi => ?_
      have h : N ≤ (p i).ker := fun n hn => hi (e n) ⟨n, hn, rfl⟩
      rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hcoord i h, inv_mul_cancel]
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at hmem
    rw [← hy, ← hy']
    exact QuotientGroup.eq.mpr hmem
  calc
    _ ≤ Nat.card (∀ i, Option {g : J →* T i // Surjective g}) :=
      Nat.card_le_card_of_injective code hcode
    _ = ∏ i, (Nat.card {g : J →* T i // Surjective g} + 1) := by
      rw [Nat.card_pi]
      exact Finset.prod_congr rfl fun i _ => Finite.card_option

/-- Let `J` and `L` be finite groups and `e : L ≃* ∏ i, T i` an isomorphism onto the product of
finitely many finite simple centreless groups. If `|Aut(T i)| ≤ A` for every `i` and
`⌊log₂ |J|⌋ ≤ k`, then `|Z_J(L)| ≤ ν(L) (1 + k A) ^ |I|`, where `ν(L)` is the number of normal
subgroups of `L`. -/
theorem card_orbitQuotientMap_le_of_mulEquiv_pi [Finite J] [Finite L] [Finite I]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (e : L ≃* ∀ i, T i) {A k : ℕ} (hA : ∀ i, Nat.card (MulAut (T i)) ≤ A)
    (hk : Nat.log 2 (Nat.card J) ≤ k) :
    Nat.card (OrbitQuotientMap J L) ≤
      Nat.card {N : Subgroup L // N.Normal} * (1 + k * A) ^ Nat.card I := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite {N : Subgroup L // N.Normal}
  have (N : {N : Subgroup L // N.Normal}) :
      Finite (letI := N.2; {f : J →* L ⧸ N.1 // Surjective f}) := by
    have := N.2
    infer_instance
  -- Each surjection onto a factor is counted by `⌊log₂ |J|⌋ |Aut(T i)| ≤ k A`.
  have hfactor (i : I) : Nat.card {g : J →* T i // Surjective g} + 1 ≤ 1 + k * A := by
    rw [add_comm]
    exact Nat.add_le_add_left
      (card_surjective_le_log_mul_card_mulAut.trans (Nat.mul_le_mul hk (hA i))) 1
  have hquotient (N : {N : Subgroup L // N.Normal}) :
      (letI := N.2; Nat.card {f : J →* L ⧸ N.1 // Surjective f}) ≤ (1 + k * A) ^ Nat.card I := by
    have := N.2
    calc
      _ ≤ ∏ i, (Nat.card {g : J →* T i // Surjective g} + 1) := card_surjective_quotient_le e N.1
      _ ≤ ∏ _i : I, (1 + k * A) := Finset.prod_le_prod fun i _ => hfactor i
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
  calc
    Nat.card (OrbitQuotientMap J L) =
        ∑ N : {N : Subgroup L // N.Normal},
          (letI := N.2; Nat.card {f : J →* L ⧸ N.1 // Surjective f}) :=
      Nat.card_sigma
    _ ≤ ∑ _N : {N : Subgroup L // N.Normal}, (1 + k * A) ^ Nat.card I :=
      Finset.sum_le_sum fun N _ => hquotient N
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card (α := {N : Subgroup L // N.Normal})]

end Erdos1162
