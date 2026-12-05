module

public import Erdos1162.BoundedSemisimpleWreathOrbit
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.RelativeWreathCensus

/-!
# Quotient maps for a wreath action with a simple block group

For an embedding `ρ : A → D ≀_I Q` with `D` nonabelian simple, surjective on block stabilizers and
onto the top group, `simple_wreath_top_quotient_maps_le` gives
`|OrbitQuotientMap J A| ≤ C (b+1)^k |OrbitQuotientMap J Q|` for every `J ≤ S_b`: a fixed polynomial
in the exterior degree times the orbit quotient maps for the top group `Q`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

/-- A nonabelian simple block component contributes a fixed polynomial in
exterior degree when the actual block action is retained. -/
theorem simple_wreath_top_quotient_maps_le
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D] [IsSimpleGroup D]
    [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ) (htop : Function.Surjective (rightHom.comp ρ))
    (hnc : ¬ IsMulCommutative D) :
    ∃ C k : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤ C*(b+1)^k*Nat.card (OrbitQuotientMap J Q) := by
  let φ : D →* PUnit := 1
  let f := (WreathProduct.map φ).comp ρ
  let η : f.range →* Q := rightHom.comp f.range.subtype
  have hη : Function.Injective η := by
    intro x y h
    apply Subtype.ext
    exact SemidirectProduct.ext (Subsingleton.elim _ _) h
  have hη' : Function.Surjective η := by
    intro q
    obtain ⟨a,ha⟩ := htop q
    exact ⟨f.rangeRestrict a,ha⟩
  let : IsCenterless D := isCenterless_iff_not_isMulCommutative.mpr hnc
  let C : DirectPowerDecomposition φ.ker :=
    { n := 1
      n_pos := by decide
      T := D
      equiv := ((MulEquiv.subgroupCongr (show φ.ker = ⊤ from MonoidHom.ker_one)).trans
        Subgroup.topEquiv).trans (MulEquiv.funUnique (Fin 1) D).symm }
  let B := Nat.card D
  let m := B*Nat.card I
  refine ⟨2^m*(1+B^B)^m,2*m,fun b J => ?_⟩
  have hcount := bounded_wreath_semisimple_compression_maps_le ρ φ hρ hfull C
    (show Nat.card φ.ker ≤ B from φ.ker.card_le_card_group) J
  change Nat.card (OrbitQuotientMap J A) ≤ 2^m*(1+b*(b+1)*B^B)^m*Nat.card (OrbitQuotientMap J f.range) at hcount
  rw [orbit_quotient_maps_congr J (MulEquiv.ofBijective η ⟨hη,hη'⟩)] at hcount
  apply hcount.trans
  apply Nat.mul_le_mul_right
  have hh : 1+b*(b+1)*B^B ≤ (1+B^B)*(b+1)^2 := by
    have hb : b*(b+1) ≤ (b+1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right (b+1) (Nat.le_succ b)
    have hpos : 1 ≤ (b+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos b))
    calc
      _ ≤ (b+1)^2+(b+1)^2*B^B := Nat.add_le_add hpos (Nat.mul_le_mul_right _ hb)
      _ = _ := by ring
  calc
    _ ≤ 2^m*((1+B^B)*(b+1)^2)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]

end Erdos1162

/-- info: 'Erdos1162.simple_wreath_top_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.simple_wreath_top_quotient_maps_le
