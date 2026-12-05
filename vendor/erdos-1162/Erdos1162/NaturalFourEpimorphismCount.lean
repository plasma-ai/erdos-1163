module

public import Erdos1162.NaturalFourDerivedKernel
public import Erdos1162.NormalEpimorphismCoordinates
public import Erdos1162.PGroupAbelianQuotient
import Erdos1162.SurjectionKernelClass
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Count of epimorphisms onto the natural S₄ action

For `J ≤ S_b`, `natural_four_epimorphism_card_le` bounds the epimorphisms `J → S₄` by
`2^⌊b/4⌋·|Aut(S₄)|`, controlling them through the binary abelian quotient of the second derived
subgroup of `J`. `natural_four_quotient_maps_real_le` deduces that the quotient maps from `J` to
`S₄` (`OrbitQuotientMap`) number at most those to `S₃` plus `|Aut(S₄)|·2^(b/4)`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

open NormalEpimorphismCoordinates

private abbrev S4 := Perm (Fin 4)
private abbrev K4 := quartetPairingOnFour.ker

private noncomputable def kleinCoordinates : K4 ≃* Multiplicative (Fin 2 → ZMod 2) :=
  (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv

local instance kleinCommGroup : CommGroup ↥quartetPairingOnFour.ker :=
  { (inferInstance : Group ↥quartetPairingOnFour.ker) with
    mul_comm := fun x y => by
      let e := (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv
      apply e.injective
      simp only [map_mul]
      exact mul_comm _ _ }

private theorem card_klein_pairing_ker : Nat.card K4 = 4 := by
  change Nat.card ↥quartetPairingOnFour.ker = 4
  rw [quartetPairingOnFour_ker,card_kleinBlock]

private theorem klein_minimal_normal (N : Subgroup S4) (hN : N.Normal) (h : N ≤ K4) :
    N = ⊥ ∨ N = K4 := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · exact Or.inr (le_antisymm h (quartetPairingOnFour_ker_le_of_ne_bot N hN hbot))

private abbrev distinguishedSwap : S4 := swap 0 1
private abbrev distinguishedInvolution : S4 := distinguishedSwap * swap 2 3

private theorem distinguished_fixed_points :
    ∀ x : S4, (∀ i : Fin 3, quartetPairFun x i = i) →
      distinguishedSwap*x*distinguishedSwap⁻¹ = x →
      x = 1 ∨ x = distinguishedInvolution := by decide

private theorem distinguished_conjugates :
    ∀ x : S4, (∀ i : Fin 3, quartetPairFun x i = i) →
      x = 1 ∨ ∃ s : S4, s*distinguishedInvolution*s⁻¹ = x := by decide

private theorem klein_conjugation_centralizer (e : K4 ≃* K4)
    (he : ∀ s : S4, ∀ k : K4, e (MulAut.conjNormal s k) = MulAut.conjNormal s (e k)) :
    e = MulEquiv.refl K4 := by
  let k : K4 := ⟨distinguishedInvolution,MonoidHom.mem_ker.mpr (by decide)⟩
  have hkn : k ≠ 1 := fun h => (by decide : distinguishedInvolution ≠ 1) (congrArg Subtype.val h)
  have hfix : MulAut.conjNormal distinguishedSwap k = k := Subtype.ext (by decide)
  have hfix' : distinguishedSwap*(e k).val*distinguishedSwap⁻¹ = (e k).val := by
    have h := he distinguishedSwap k
    rw [hfix] at h
    exact congrArg Subtype.val h.symm
  have hpair (x : K4) (i : Fin 3) : quartetPairFun x.val i = i :=
    congrArg (fun p : Perm (Fin 3) => p i) (MonoidHom.mem_ker.mp x.property)
  have hek : e k = k := by
    rcases distinguished_fixed_points (e k).val (hpair (e k)) hfix' with h | h
    · exact False.elim (hkn (e.map_eq_one_iff.mp (Subtype.ext h)))
    · exact Subtype.ext h
  apply MulEquiv.ext
  intro x
  rcases distinguished_conjugates x.val (hpair x) with h | ⟨s,hs⟩
  · have hx : x = 1 := Subtype.ext h
    rw [hx,map_one,map_one]
  · have hx : MulAut.conjNormal s k = x := Subtype.ext hs
    rw [← hx,he,hek]
    rfl

variable {J : Type*} [Group J]

private abbrev FourEpi (J : Type*) [Group J] := {f : J →* S4 // Function.Surjective f}

private theorem secondDerived_image (f : FourEpi J) :
    (derivedSeries J 2).map f.val = K4 :=
  (map_derivedSeries_eq f.property 2).trans symmetric_four_secondDerived_eq_pairing_ker

private abbrev restrictFour (f : FourEpi J) : derivedSeries J 2 →* K4 :=
  restrict (derivedSeries J 2) K4 secondDerived_image f

private abbrev fourCoordinates {n : ℕ} (f : Fin n → FourEpi J) :
    derivedSeries J 2 →* (Fin n → K4) :=
  coordinates (derivedSeries J 2) K4 secondDerived_image f

private abbrev onCoordinate {n : ℕ} (q : (Fin n → K4) →* K4) (i : Fin n) : K4 →* K4 :=
  q.comp (MonoidHom.mulSingle (fun _ : Fin n => K4) i)

private theorem four_factor_equivariance {n : ℕ} {f : Fin n → FourEpi J}
    (hs : Function.Surjective (fourCoordinates f)) (g : FourEpi J)
    (q : (Fin n → K4) →* K4) (hq : q.comp (fourCoordinates f) = restrictFour g)
    (a : J) (x : Fin n → K4) :
    q (fun i => MulAut.conjNormal ((f i).val a) (x i)) = MulAut.conjNormal (g.val a) (q x) := by
  obtain ⟨y,rfl⟩ := hs x
  let z := MulAut.conjNormal a y
  have hz : (fun i => MulAut.conjNormal ((f i).val a) (fourCoordinates f y i)) =
      fourCoordinates f z := by
    funext i
    apply Subtype.ext
    simp only [coordinates_apply,MulAut.conjNormal_apply]
    change (f i).val a * (f i).val y.val * ((f i).val a)⁻¹ =
      (f i).val (a*y.val*a⁻¹)
    rw [map_mul,map_mul,map_inv]
  rw [hz]
  have ha (x : derivedSeries J 2) : q (fourCoordinates f x) = restrictFour g x :=
    DFunLike.congr_fun hq x
  rw [ha,ha]
  apply Subtype.ext
  change g.val (a*y.val*a⁻¹) = g.val a * g.val y.val * (g.val a)⁻¹
  rw [map_mul,map_mul,map_inv]

private theorem four_coordinate_equivariance {n : ℕ} {f : Fin n → FourEpi J}
    (hs : Function.Surjective (fourCoordinates f)) (g : FourEpi J)
    (q : (Fin n → K4) →* K4) (hq : q.comp (fourCoordinates f) = restrictFour g)
    (i : Fin n) (a : J) (x : K4) :
    onCoordinate q i (MulAut.conjNormal ((f i).val a) x) =
      MulAut.conjNormal (g.val a) (onCoordinate q i x) := by
  have h := four_factor_equivariance hs g q hq a (Pi.mulSingle i x)
  have he : (fun j => MulAut.conjNormal ((f j).val a) (Pi.mulSingle (M := fun _ : Fin n => K4) i x j)) =
      Pi.mulSingle i (MulAut.conjNormal ((f i).val a) x) := by
    funext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [hij]
  rw [he] at h
  exact h

private theorem four_coordinate_bijective {f g : FourEpi J} (p : K4 →* K4)
    (h : ∀ a : J, ∀ x : K4,
      p (MulAut.conjNormal (f.val a) x) = MulAut.conjNormal (g.val a) (p x))
    (hp : p ≠ 1) : Function.Bijective p := by
  let L := p.ker.map K4.subtype
  have hLn : L.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ s
    obtain ⟨a,rfl⟩ := f.property s
    refine ⟨MulAut.conjNormal (f.val a) x,?_ ,rfl⟩
    change p (MulAut.conjNormal (f.val a) x) = 1
    rw [h,MonoidHom.mem_ker.mp hx,map_one]
  have hLK : L ≤ K4 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hL : L = ⊥ := by
    rcases klein_minimal_normal L hLn hLK with hb | ht
    · exact hb
    · exfalso
      apply hp
      apply MonoidHom.ext
      intro x
      have hx : x.val ∈ L := by rw [ht]; exact x.property
      obtain ⟨y,hy,he⟩ := hx
      have hxy : y = x := Subtype.ext he
      exact MonoidHom.mem_ker.mp (hxy ▸ hy)
  have hi : Function.Injective p := (MonoidHom.ker_eq_bot_iff p).mp (by
    apply eq_bot_iff.mpr
    intro x hx
    have hm : x.val ∈ L := ⟨x,hx,rfl⟩
    rw [hL] at hm
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hm)))
  exact ⟨hi,Finite.surjective_of_injective hi⟩

private theorem four_equivariant_iso_unique {f g : FourEpi J} (a b : K4 ≃* K4)
    (ha : ∀ x : J, ∀ v : K4, a (MulAut.conjNormal (f.val x) v) = MulAut.conjNormal (g.val x) (a v))
    (hb : ∀ x : J, ∀ v : K4, b (MulAut.conjNormal (f.val x) v) = MulAut.conjNormal (g.val x) (b v)) :
    a = b := by
  let c := a.trans b.symm
  have hc : c = MulEquiv.refl K4 := by
    apply klein_conjugation_centralizer
    intro s v
    obtain ⟨x,rfl⟩ := f.property s
    apply b.injective
    change b (b.symm (a (MulAut.conjNormal (f.val x) v))) =
      b (MulAut.conjNormal (f.val x) (b.symm (a v)))
    rw [b.apply_symm_apply,hb,b.apply_symm_apply,ha]
  apply MulEquiv.ext
  intro v
  have hv : b.symm (a v) = v := DFunLike.congr_fun hc v
  simpa using congrArg b hv

private theorem four_equal_coordinate_support {n : ℕ} {f : Fin n → FourEpi J}
    (hs : Function.Surjective (fourCoordinates f)) (g h : FourEpi J)
    (p q : (Fin n → K4) →* K4) (hp : p.comp (fourCoordinates f) = restrictFour g)
    (hq : q.comp (fourCoordinates f) = restrictFour h)
    (hsupp : ∀ i : Fin n, onCoordinate p i ≠ 1 ↔ onCoordinate q i ≠ 1) :
    (restrictFour g).ker = (restrictFour h).ker := by
  have ep (i : Fin n) := four_coordinate_equivariance hs g p hp i
  have eq (i : Fin n) := four_coordinate_equivariance hs h q hq i
  by_cases hn : ∃ i : Fin n, onCoordinate p i ≠ 1
  · obtain ⟨i,hi⟩ := hn
    let a := MulEquiv.ofBijective (onCoordinate p i) (four_coordinate_bijective _ (ep i) hi)
    let b := MulEquiv.ofBijective (onCoordinate q i)
      (four_coordinate_bijective _ (eq i) ((hsupp i).mp hi))
    have ha (x : J) (v : K4) :
        a.symm (MulAut.conjNormal (g.val x) v) =
          MulAut.conjNormal ((f i).val x) (a.symm v) := by
      apply a.injective
      have he := ep i x (a.symm v)
      change a (MulAut.conjNormal ((f i).val x) (a.symm v)) =
        MulAut.conjNormal (g.val x) (a (a.symm v)) at he
      rw [a.apply_symm_apply,he,a.apply_symm_apply]
    have hb (x : J) (v : K4) :
        b.symm (MulAut.conjNormal (h.val x) v) =
          MulAut.conjNormal ((f i).val x) (b.symm v) := by
      apply b.injective
      have he := eq i x (b.symm v)
      change b (MulAut.conjNormal ((f i).val x) (b.symm v)) =
        MulAut.conjNormal (h.val x) (b (b.symm v)) at he
      rw [b.apply_symm_apply,he,b.apply_symm_apply]
    have he : a.symm.toMonoidHom.comp p = b.symm.toMonoidHom.comp q := by
      apply MonoidHom.functions_ext' (M := fun _ : Fin n => K4) K4 _ _
      intro j
      change a.symm.toMonoidHom.comp (onCoordinate p j) =
        b.symm.toMonoidHom.comp (onCoordinate q j)
      by_cases hj : onCoordinate p j = 1
      · have hj' : onCoordinate q j = 1 := by
          by_contra hne
          exact ((hsupp j).mpr hne) hj
        rw [hj,hj']
        apply MonoidHom.ext
        intro x
        simp
      · let c := MulEquiv.ofBijective (onCoordinate p j) (four_coordinate_bijective _ (ep j) hj)
        let d := MulEquiv.ofBijective (onCoordinate q j)
          (four_coordinate_bijective _ (eq j) ((hsupp j).mp hj))
        have hcd : c.trans a.symm = d.trans b.symm :=
          four_equivariant_iso_unique (f := f j) (g := f i) _ _
            (fun x v => by
              change a.symm (onCoordinate p j (MulAut.conjNormal ((f j).val x) v)) = _
              rw [ep j,ha]
              rfl)
            (fun x v => by
              change b.symm (onCoordinate q j (MulAut.conjNormal ((f j).val x) v)) = _
              rw [eq j,hb]
              rfl)
        exact congrArg MulEquiv.toMonoidHom hcd
    ext x
    simp only [MonoidHom.mem_ker]
    have hx := DFunLike.congr_fun he (fourCoordinates f x)
    change a.symm (p (fourCoordinates f x)) = b.symm (q (fourCoordinates f x)) at hx
    rw [show p (fourCoordinates f x) = restrictFour g x from DFunLike.congr_fun hp x,
      show q (fourCoordinates f x) = restrictFour h x from DFunLike.congr_fun hq x] at hx
    rw [← a.symm.map_eq_one_iff, hx, b.symm.map_eq_one_iff]
  · have he : p = q := by
      apply MonoidHom.functions_ext' (M := fun _ : Fin n => K4) K4 _ _
      intro i
      change onCoordinate p i = onCoordinate q i
      have hi : onCoordinate p i = 1 := by
        by_contra hne
        exact hn ⟨i,hne⟩
      have hi' : onCoordinate q i = 1 := by
        by_contra hne
        exact ((hsupp i).mpr hne) hi
      rw [hi,hi']
    rw [← hp, ← hq, he]

/-- The number of onto maps to the natural symmetric four-point action is
controlled by the binary abelian quotient of one common derived subgroup. -/
theorem natural_four_epimorphism_card_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* Perm (Fin 4) // Function.Surjective f} ≤
      2^(b/4) * Nat.card (Perm (Fin 4) ≃* Perm (Fin 4)) := by
  classical
  have hk : 1 < Nat.card K4 := by rw [card_klein_pairing_ker]; decide
  obtain ⟨n,f,hf,hfactor⟩ := exists_surjective_coordinates (derivedSeries J 2) K4
    secondDerived_image hk klein_minimal_normal
  choose q hq using hfactor
  let label (g : FourEpi J) (i : Fin n) := decide (onCoordinate (q g) i ≠ 1)
  have hlabel (g h : FourEpi J) (he : label g = label h) : g.val.ker = h.val.ker := by
    apply symmetric_four_ker_eq_of_secondDerivedMap_ker_eq g.val h.val g.property h.property
    apply four_equal_coordinate_support hf g h (q g) (q h) (hq g) (hq h)
    intro i
    have he' := congrFun he i
    change decide (onCoordinate (q g) i ≠ 1) = decide (onCoordinate (q h) i ≠ 1) at he'
    exact decide_eq_decide.mp he'
  have hc := card_surjective_le_card_mul_card_mulAut label hlabel
  rw [Nat.card_fun,Nat.card_fin,show Nat.card Bool = 2 by simp] at hc
  let Bin := Multiplicative (Fin 2 → ZMod 2)
  let e := MulEquiv.piCongrRight (fun _ : Fin n => kleinCoordinates)
  let π : derivedSeries J 2 →* (Fin n → Bin) := e.toMonoidHom.comp (fourCoordinates f)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbin : Nat.card Bin = 2^2 := by
    change Nat.card (Fin 2 → ZMod 2) = _
    simp
  have hp : IsPGroup 2 (Fin n → Bin) := IsPGroup.of_card (n := 2*n) (by
    rw [Nat.card_fun,Nat.card_fin,hbin,pow_mul])
  have hsize := card_le_pow_of_surjective_of_isPGroup (Y := Fin b) π (e.surjective.comp hf) hp
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,hbin,← pow_mul] at hsize
  have hn : 2*n ≤ b/2 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hsize
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The three-point quotient contribution and the onto four-point contribution
are bounded separately. -/
theorem natural_four_quotient_maps_real_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    (Nat.card (OrbitQuotientMap J (Perm (Fin 4))) : ℝ) ≤
      Nat.card (OrbitQuotientMap J (Perm (Fin 3))) +
        Nat.card (Perm (Fin 4) ≃* Perm (Fin 4)) * (2:ℝ)^((1/4:ℝ)*b) := by
  have h := (card_orbitQuotientMap_perm_four_le J).trans
    (Nat.add_le_add_left (natural_four_epimorphism_card_le J) _)
  apply (Nat.cast_le.mpr h).trans
  push_cast
  rw [mul_comm ((2:ℝ)^(b/4 : ℕ)),← Real.rpow_natCast]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hb : ((b/4:ℕ):ℝ) ≤ (b:ℝ)/4 := Nat.cast_div_le
  simpa only [div_eq_inv_mul,one_div,mul_one] using hb

end Erdos1162

/-- info: 'Erdos1162.natural_four_epimorphism_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.natural_four_epimorphism_card_le

/-- info: 'Erdos1162.natural_four_quotient_maps_real_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.natural_four_quotient_maps_real_le
