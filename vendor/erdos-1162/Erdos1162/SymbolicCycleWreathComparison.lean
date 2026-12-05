module

public import Erdos1162.BoundedSemisimpleWreathOrbit
public import Erdos1162.ElementaryConjugationDualCount
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.PrimitiveCommutativeMinimalNormal
public import Erdos1162.VectorWreathCycleCapacity
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# Wreath top comparison from a cycle cover of the blocks

Let `ρ : A → D ≀_I Q` be an embedding surjective on the top and on block stabilizers, with `r` seeds
whose orbits under powers of one top image cover `I`. For every `J ≤ S_b`,
`symbolic_wreath_top_comparison_of_cycle_cover` gives
`|OrbitQuotientMap J A| ≤ C (b+1)^k (∏_p M_p^r) |OrbitQuotientMap J Q|` with fixed `C` and `k`. The
product runs over the prime factors of `|D|` with multiplicity, and each `M_p ≥ 1` bounds the
homomorphism count from every `F ≤ J` of index at most `|A|` to `C_p`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv WreathProduct
open scoped IsMulCommutative

/-- The elementary local layer retains the literal exterior character cap. -/
private theorem elementary_compression_count_le_character_product
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (N : Subgroup D) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ L : Subgroup D, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (g : A) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
      (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
      Nat.card (OrbitQuotientMap J A) ≤ C*((Nat.card N).primeFactorsList.map (fun p => M p ^ r)).prod*
        Nat.card (OrbitQuotientMap J ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range) := by
  obtain ⟨p,hp,_,hpN⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  let : Fact p.Prime := ⟨hp⟩
  let φ := QuotientGroup.mk' N
  have hφ : φ.ker = N := QuotientGroup.ker_mk' N
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hLocal : ∀ x : φ.ker, x^p = 1 := by
    rw [hφ]
    exact fun a => Subtype.ext (by simpa using hpN a a.2)
  let := zmodModule hLocal
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod p) (Additive φ.ker) := Module.Finite.of_finite
  let d := Module.finrank (ZMod p) (Additive φ.ker)
  have hN : Nat.card N = p^d := by
    rw [← hφ,← Nat.card_congr (α := Additive φ.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  let K := ((WreathProduct.map φ).comp ρ).ker
  let R := A ⧸ K
  let π := QuotientGroup.mk' K
  obtain ⟨hComm,hPower⟩ := elementary_compression_kernel_properties ρ φ hρ hLocal
  let : IsMulCommutative K := hComm
  let : IsMulCommutative π.ker := by rw [QuotientGroup.ker_mk']; exact hComm
  let := zmodModule hPower
  let e : π.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  have hgen := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hLocal hPower g seeds hcover
  have hsep := separates_of_dual_generators p π e (conjRepresentation K p) id
    (fun g x => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen
  let f := (WreathProduct.map φ).comp ρ
  let C := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank R
  refine ⟨C,fun b J M hM => ?_⟩
  have hchar (T : OrbitFibre J R) : Nat.card (T.exteriorKernel →* Multiplicative (ZMod p)) ≤ M p := by
    obtain ⟨hF,hi⟩ := exteriorKernel_index_le T
    exact hM p _ hp hF (hi.trans (Nat.card_le_card_of_surjective π (QuotientGroup.mk'_surjective K)))
  have h := quotient_maps_le_of_exterior_character_bound π (QuotientGroup.mk'_surjective K) J hsep hchar
  have ef : R ≃* f.range := QuotientGroup.quotientKerEquivRange f
  rw [orbit_quotient_maps_congr J ef] at h
  rw [hN,hp.primeFactorsList_pow,List.map_replicate,List.prod_replicate,← pow_mul]
  exact h

/-- The remaining semisimple cost is polynomial in the exterior degree. -/
private theorem semisimple_compression_count_le_polynomial
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (N : Subgroup D) [N.Normal]
    (hmin : ∀ L : Subgroup D, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (hnc : ¬ IsMulCommutative N) :
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤
        C*(b+1)^k*Nat.card (OrbitQuotientMap J ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).range) := by
  let φ := QuotientGroup.mk' N
  let B := Nat.card D
  let m := B*Nat.card I
  obtain ⟨C⟩ := nonempty_directPowerDecomposition_of_minimal N hnc hmin
  let C' : DirectPowerDecomposition φ.ker :=
    { n := C.n
      n_pos := C.n_pos
      T := C.T
      equiv := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).trans C.equiv }
  refine ⟨2^m*(1+B^B)^m,2*m,fun b J => ?_⟩
  have h := bounded_wreath_semisimple_compression_maps_le ρ φ hρ hfull C'
    (show Nat.card φ.ker ≤ B from φ.ker.card_le_card_group) J
  apply h.trans
  apply Nat.mul_le_mul_right
  have hb : b*(b+1) ≤ (b+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right (b+1) (Nat.le_succ b)
  have hpos : 1 ≤ (b+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos b))
  have hh : 1+b*(b+1)*B^B ≤ (1+B^B)*(b+1)^2 := by
    calc
      _ ≤ (b+1)^2+(b+1)^2*B^B := Nat.add_le_add hpos (Nat.mul_le_mul_right _ hb)
      _ = _ := by ring
  calc
    _ ≤ 2^m*((1+B^B)*(b+1)^2)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]

set_option maxHeartbeats 700000 in
/-- Actual local normal quotients preserve the top action and charge each
elementary factor through the same exterior character maxima. One seed per
top cycle bounds the number of coordinate tests. Semisimple layers
contribute only a polynomial in the exterior degree. -/
theorem symbolic_wreath_top_comparison_of_cycle_cover
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (rightHom.comp ρ)) (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (g : A) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
      (∀ p, 1 ≤ M p) →
      (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
      Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*((Nat.card D).primeFactorsList.map (fun p => M p ^ r)).prod*
        Nat.card (OrbitQuotientMap J Q) := by
  classical
  let P := fun n : ℕ => ∀ (A D : Type) [Group A] [Finite A] [Group D] [Finite D],
    Nat.card D = n → ∀ (ρ : A →* WreathProduct D Q I), Function.Injective ρ →
    Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
    ∀ (g : A), (∀ i, ∃ j : Fin r, ∃ m : ℕ, (ρ g).right^m • seeds j = i) →
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
      (∀ p, 1 ≤ M p) →
      (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
      Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*((Nat.card D).primeFactorsList.map (fun p => M p ^ r)).prod*
        Nat.card (OrbitQuotientMap J Q)
  have main (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A D _ _ _ _ hD ρ hρ htop hfull g hcover
      rcases subsingleton_or_nontrivial D with hsub | hnon
      · let := hsub
        let f := rightHom.comp ρ
        have hf : Function.Injective f := fun _ _ h =>
          hρ (SemidirectProduct.ext (Subsingleton.elim _ _) h)
        refine ⟨1,0,fun b J M _ _ => ?_⟩
        rw [orbit_quotient_maps_congr J (MulEquiv.ofBijective f ⟨hf,htop⟩),
          Nat.card_unique (α := D),Nat.primeFactorsList_one]
        simp
      · let := hnon
        obtain ⟨N,hN,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup D
        let := hN
        let φ := QuotientGroup.mk' N
        let f := (WreathProduct.map φ).comp ρ
        let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
        have hsize : Nat.card (D ⧸ N)*Nat.card N = Nat.card D := by
          rw [← N.index_eq_card,N.index_mul_card]
        have hlt : Nat.card (D ⧸ N) < n := by
          rw [← hD,← hsize]
          exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hne)
        have hNextTop : Function.Surjective (rightHom.comp f.range.subtype) := by
          intro q
          obtain ⟨a,ha⟩ := htop q
          exact ⟨f.rangeRestrict a,ha⟩
        have hNextFull : WreathProduct.SurjectiveOnBlockStabilizers f.range.subtype :=
          (hfull.map_comp (QuotientGroup.mk'_surjective N)).range_subtype
        obtain ⟨C₁,k₁,hnext⟩ := ih (Nat.card (D ⧸ N)) hlt f.range (D ⧸ N) rfl
          f.range.subtype Subtype.val_injective hNextTop hNextFull (f.rangeRestrict g) hcover
        have hs : ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ → ℕ),
            (∀ p, 1 ≤ M p) →
            (∀ p (F : Subgroup (Perm (Fin b))), p.Prime → F ≤ J → F.relIndex J ≤ Nat.card A →
              Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) →
            Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*((Nat.card N).primeFactorsList.map (fun p => M p ^ r)).prod*
              Nat.card (OrbitQuotientMap J f.range) := by
          by_cases hab : IsMulCommutative N
          · let := hab
            obtain ⟨C,hcount⟩ := elementary_compression_count_le_character_product ρ hρ N hne hmin g seeds hcover
            exact ⟨C,0,fun b J M _ hM => by simpa only [pow_zero,mul_one] using hcount b J M hM⟩
          · obtain ⟨C,k,hcount⟩ := semisimple_compression_count_le_polynomial ρ hρ hfull N hmin hab
            refine ⟨C,k,fun b J M hM _ => (hcount b J).trans ?_⟩
            apply Nat.mul_le_mul_right
            apply le_mul_of_one_le_right'
            apply List.one_le_prod_of_one_le
            intro t ht
            obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
            exact Nat.one_le_pow r _ (hM p)
        obtain ⟨C₂,k₂,hstep⟩ := hs
        refine ⟨C₂*C₁,k₂+k₁,fun b J M hM hchar => ?_⟩
        have hcard : Nat.card f.range ≤ Nat.card A :=
          Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
        have hnext' := hnext b J M hM (fun p F hp hF hidx => hchar p F hp hF (hidx.trans hcard))
        apply (hstep b J M hM hchar).trans
        apply (Nat.mul_le_mul_left _ hnext').trans_eq
        have hp := Nat.perm_primeFactorsList_mul
          (show Nat.card (D ⧸ N) ≠ 0 from Nat.card_pos.ne') (show Nat.card N ≠ 0 from Nat.card_pos.ne')
        rw [← hsize, (hp.map (fun p => M p ^ r)).prod_eq,List.map_append,List.prod_append,pow_add]
        ac_rfl
  exact main (Nat.card D) A D rfl ρ hρ htop hfull g hcover

end Erdos1162

/-- info: 'Erdos1162.symbolic_wreath_top_comparison_of_cycle_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.symbolic_wreath_top_comparison_of_cycle_cover
