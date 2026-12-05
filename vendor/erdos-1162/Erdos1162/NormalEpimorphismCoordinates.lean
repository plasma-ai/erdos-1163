module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Coordinates of epimorphisms on a minimal normal subgroup

Suppose every epimorphism from `J` onto `S` maps a fixed subgroup `F` onto `K`. Defines `restrict`
on `F` and the joint restriction `coordinates` for a tuple of epimorphisms. For finite `J` and `S`,
if `F` is normal in `J`, `|K| > 1`, and every normal subgroup of `S` contained in `K` is trivial or
equals `K`, `exists_surjective_coordinates` gives a tuple with joint restriction onto `K^n` through
which every such restriction factors.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

namespace NormalEpimorphismCoordinates

variable {J S : Type*} [Group J] [Group S]

abbrev Epi := {f : J →* S // Function.Surjective f}

variable (F : Subgroup J) (K : Subgroup S)
    (hF : ∀ f : Epi (J := J) (S := S), F.map f.val = K)

/-- Restrict an onto map to the fixed normal subgroups. -/
def restrict (f : Epi (J := J) (S := S)) : F →* K :=
  (f.val.comp F.subtype).codRestrict K (fun x => hF f ▸ ⟨x.val,x.property,rfl⟩)

theorem restrict_surjective (f : Epi (J := J) (S := S)) :
    Function.Surjective (restrict F K hF f) := by
  intro y
  obtain ⟨x,hx,hr⟩ := (show y.val ∈ F.map f.val from hF f ▸ y.property)
  exact ⟨⟨x,hx⟩,Subtype.ext hr⟩

/-- Record the simultaneous restrictions of a tuple of onto maps. -/
def coordinates {n : ℕ} (f : Fin n → Epi (J := J) (S := S)) : F →* (Fin n → K) :=
  MonoidHom.pi (fun i => restrict F K hF (f i))

@[simp] theorem coordinates_apply {n : ℕ} (f : Fin n → Epi (J := J) (S := S)) (x : F) (i : Fin n) :
    coordinates F K hF f x i = restrict F K hF (f i) x := rfl

/-- A maximal independent choice of restrictions determines every other
restriction to the same normal subgroup. -/
theorem exists_surjective_coordinates [Finite J] [Finite S] [F.Normal]
    (hK : 1 < Nat.card K)
    (hminimal : ∀ L : Subgroup S, L.Normal → L ≤ K → L = ⊥ ∨ L = K) :
    ∃ n : ℕ, ∃ f : Fin n → Epi (J := J) (S := S),
      Function.Surjective (coordinates F K hF f) ∧
      ∀ g : Epi (J := J) (S := S), ∃ q : (Fin n → K) →* K,
        q.comp (coordinates F K hF f) = restrict F K hF g := by
  classical
  let Good (n : ℕ) := ∃ f : Fin n → Epi (J := J) (S := S),
    Function.Surjective (coordinates F K hF f)
  have base : Good 0 := ⟨Fin.elim0,fun _ => ⟨1,funext (fun i => i.elim0)⟩⟩
  have bound (n : ℕ) (hn : Good n) : n ≤ Nat.card F := by
    obtain ⟨f,hf⟩ := hn
    have hcard := Nat.card_le_card_of_surjective _ hf
    rw [Nat.card_fun,Nat.card_fin] at hcard
    exact n.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hK n).trans hcard)
  let n := Nat.findGreatest Good (Nat.card F)
  obtain ⟨f,hf⟩ := Nat.findGreatest_spec (Nat.zero_le (Nat.card F)) base
  refine ⟨n,f,hf,?_⟩
  intro g
  let a : J →* (Fin n → S) := MonoidHom.pi (fun i => (f i).val)
  let R : Subgroup J := F ⊓ a.ker
  have hR : R.Normal := by dsimp only [R]; infer_instance
  have hRK : R.map g.val ≤ K := by
    rw [← hF g]
    exact Subgroup.map_mono inf_le_left
  have hmap : R.map g.val = ⊥ := by
    rcases hminimal _ (hR.map _ g.property) hRK with he | he
    · exact he
    exfalso
    have extend : Good (n+1) := by
      refine ⟨Fin.snoc f g,?_⟩
      intro v
      obtain ⟨x,hx⟩ := hf (fun i => v i.castSucc)
      let w := (restrict F K hF g x)⁻¹ * v (Fin.last n)
      obtain ⟨y,hy,hyw⟩ := (show w.val ∈ R.map g.val by rw [he]; exact w.property)
      let z : F := ⟨y,hy.1⟩
      have hz (i : Fin n) : restrict F K hF (f i) z = 1 := by
        apply Subtype.ext
        exact congrFun (MonoidHom.mem_ker.mp hy.2) i
      refine ⟨x*z,funext (Fin.lastCases ?_ ?_)⟩
      · rw [coordinates_apply,Fin.snoc_last,map_mul]
        have hw : restrict F K hF g z = w := Subtype.ext hyw
        rw [hw]
        simp [w]
      · intro i
        rw [coordinates_apply,Fin.snoc_castSucc,map_mul,hz,mul_one]
        exact congrFun hx i
    exact Nat.findGreatest_is_greatest (show n < n+1 from Nat.lt_succ_self n)
      (bound _ extend) extend
  let π := coordinates F K hF f
  let ρ := restrict F K hF g
  have hk : π.ker ≤ ρ.ker := by
    intro x hx
    have hxR : x.val ∈ R := by
      refine ⟨x.property,MonoidHom.mem_ker.mpr (funext fun i => ?_)⟩
      exact congrArg Subtype.val (congrFun (MonoidHom.mem_ker.mp hx) i)
    have hmem : g.val x.val ∈ R.map g.val := ⟨x.val,hxR,rfl⟩
    rw [hmap] at hmem
    exact MonoidHom.mem_ker.mpr (Subtype.ext (Subgroup.mem_bot.mp hmem))
  refine ⟨π.liftOfSurjective hf ⟨ρ,hk⟩,?_⟩
  exact π.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hf) ⟨ρ,hk⟩

end NormalEpimorphismCoordinates

end Erdos1162

/-- info: 'Erdos1162.NormalEpimorphismCoordinates.exists_surjective_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.NormalEpimorphismCoordinates.exists_surjective_coordinates
