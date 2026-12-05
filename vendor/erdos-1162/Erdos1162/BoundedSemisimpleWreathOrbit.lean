module

public import Erdos1162.OriginalBlockQuotientCover
public import Erdos1162.SemisimpleCenterlessLifts
public import Erdos1162.PrimitiveOrderBudget

/-!
# Bounded semisimple compressions in wreath products

Let `A` embed in `D ≀ Q` on blocks `I`, surjectively on block stabilizers. If a local map `φ` has
kernel of order at most `B` with a direct power decomposition,
`bounded_wreath_semisimple_compression_maps_le` bounds the orbit quotient map count for `J ≤ S_b`
and `A` by `2^(B|I|) (1 + b(b + 1) B^B)^(B|I|)` times the count for the compressed image. For fixed
`B`, every integer `m > 0` and all large `s = |I|`, `bounded_semisimple_wreath_budget` bounds this
factor by `2^⌊s(s+b)/m⌋` uniformly in `b`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv Filter WreathProduct

/-- A semisimple local kernel of bounded order gives a product of at most
one bounded number of simple factors per block in the actual compression. -/
theorem bounded_wreath_semisimple_compression_maps_le
    {A D M Q I : Type} [Group A] [Finite A] [Group D] [Finite D] [Group M]
    [Group Q] [MulAction Q I] [Finite I] (ρ : A →* WreathProduct D Q I)
    (φ : D →* M) (hρ : Function.Injective ρ) (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (C : DirectPowerDecomposition φ.ker) {B : ℕ} (hB : Nat.card φ.ker ≤ B)
    {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (OrbitQuotientMap J A) ≤
      (2^(B*Nat.card I)*(1+b*(b+1)*B^B)^(B*Nat.card I)) *
        Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  classical
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  let : Finite ((WreathProduct.map φ).comp ρ).range :=
    Finite.of_surjective π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  have hker : π.ker = ((WreathProduct.map φ).comp ρ).ker := MonoidHom.ker_rangeRestrict _
  obtain ⟨t,⟨e⟩⟩ := compression_kernel_simple_power ρ hρ hfull φ C
  have hS2 : 1 < Nat.card C.T := Finite.one_lt_card
  have hcard : Nat.card φ.ker = Nat.card C.T^C.n := by
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_congr C.equiv.toEquiv
  have hS : Nat.card C.T ≤ B := by
    rw [hcard] at hB
    exact ((Nat.pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (by omega) C.n_pos)).trans hB
  have hC : C.n ≤ B := by
    rw [hcard] at hB
    exact ((Nat.lt_two_pow_self (n := C.n)).le.trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ Nat.card C.T) _)).trans hB
  have ht : t ≤ B*Nat.card I := by
    have h := Nat.card_le_card_of_injective _ (WreathProduct.pi_kernelCoordinate_injective hρ φ)
    rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_fun,hcard,← pow_mul] at h
    exact ((Nat.pow_le_pow_iff_right hS2).mp h).trans (Nat.mul_le_mul_right _ hC)
  have haut : Nat.card (MulAut C.T) ≤ B^B := by
    have he : Function.Injective (fun (f : MulAut C.T) => (f : C.T → C.T)) :=
      fun _ _ h => MulEquiv.ext (congrFun h)
    calc
      _ ≤ Nat.card (C.T → C.T) := Nat.card_le_card_of_injective _ he
      _ = Nat.card C.T ^ Nat.card C.T := Nat.card_fun
      _ ≤ B^B := (Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by omega) hS)
  let S (_ : Fin t) : Type := C.T
  let e' : π.ker ≃* ∀ i, S i := (MulEquiv.subgroupCongr hker).trans e
  have h := orbitQuotientMap_le_semisimple_centerless_kernel J π
    ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective S e'
      (fun _ => inferInstance) (fun _ => inferInstance) (B^B) (fun _ => haut)
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht) (Nat.pow_le_pow_right (by positivity) ht)))

private theorem eventually_mul_log_le_degree (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, D*(Nat.log 2 n+1) ≤ n := by
  let δ := (1:ℝ)/((D:ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [primitive_order_block_budget δ hδ] with n hn
  let l := Nat.log 2 n+1
  have hq : 1 ≤ primitiveOrderBudget n := Nat.succ_le_of_lt (by unfold primitiveOrderBudget; positivity)
  have hreal : (l:ℝ) ≤ (primitiveOrderBudget n:ℝ)*(l:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hq)
  have h := hreal.trans (by simpa only [l,Nat.cast_add,Nat.cast_one] using hn)
  have hscaled := (le_div_iff₀ (show (0:ℝ)<(D:ℝ)+1 by positivity)).mp
    (show (l:ℝ) ≤ (n:ℝ)/((D:ℝ)+1) by
      simpa only [δ,one_div,mul_comm (n:ℝ),div_eq_mul_inv,one_mul] using h)
  exact_mod_cast (show (D:ℝ)*(l:ℝ) ≤ n by nlinarith only [hscaled,Nat.cast_nonneg (α := ℝ) l])

/-- The bounded semisimple overhead fits any fixed quadratic budget once the
number of blocks is large, simultaneously for every exterior degree. -/
theorem bounded_semisimple_wreath_budget (B m : ℕ) (hm : 0 < m) :
    ∀ᶠ s : ℕ in atTop, ∀ b : ℕ,
      2^(B*s)*(1+b*(b+1)*B^B)^(B*s) ≤ 2^(s*(s+b)/m) := by
  let k := B*(Nat.log 2 B+1)
  let C := 4+k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mul_log_le_degree (m*B*C))
  filter_upwards [eventually_ge_atTop N] with s hs
  intro b
  let l := Nat.log 2 (s+b)+1
  have hl : 1 ≤ l := Nat.succ_pos _
  have hbl : b+1 ≤ 2^l := (Nat.add_le_add_right (Nat.le_add_left b s) _).trans
    (Nat.lt_pow_succ_log_self (by decide) (s+b))
  have hb : b*(b+1) ≤ 2^(2*l) := by
    rw [mul_comm 2,pow_mul,pow_two]
    exact Nat.mul_le_mul ((Nat.le_succ _).trans hbl) hbl
  have hB : B^B ≤ 2^k := by
    dsimp only [k]
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) B).le _
  have hbody : 1+b*(b+1)*B^B ≤ 2^(1+2*l+k) := by
    have h := Nat.mul_le_mul hb hB
    rw [← pow_add] at h
    have he : 1+(2:ℕ)*l+k = 1+(2*l+k) := by ring
    rw [he,pow_add,pow_one,two_mul]
    exact Nat.add_le_add (Nat.succ_le_of_lt (Nat.two_pow_pos _)) h
  have hbits : (2+2*l+k)*(B*s) ≤ s*(s+b)/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    have hloc : 2+2*l+k ≤ C*l := by
      dsimp [C]
      nlinarith only [hl,Nat.mul_le_mul_left k hl]
    calc
      _ ≤ (C*l)*(B*s)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hloc)
      _ = s*((m*B*C)*l) := by ring
      _ ≤ _ := Nat.mul_le_mul_left s (hN (s+b) (by omega))
  calc
    _ ≤ 2^(B*s)*(2^(1+2*l+k))^(B*s) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbody _)
    _ = 2^((2+2*l+k)*(B*s)) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits

end Erdos1162

/-- info: 'Erdos1162.bounded_wreath_semisimple_compression_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_wreath_semisimple_compression_maps_le
