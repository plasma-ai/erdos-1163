module

public import Erdos1162.DihedralBlock

/-!
# The matched dihedral group of two quartets

Defines `dihedralPairExchange`, the surjective character of the dihedral block recording the
exchange of its two pairs, and `matchedDihedral`, the subgroup of `dihedralBlock × dihedralBlock`
whose two components exchange their pairs together. Both projections of `matchedDihedral` are
surjective (`matchedDihedral_fst_surjective`, `matchedDihedral_snd_surjective`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- The first bit of the dihedral quotient records the exchange of the two pairs. -/
def dihedralPairExchange : dihedralBlock →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd ((dihedralBlockQuotient g).toAdd 0)
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

theorem dihedralPairExchange_surjective : Function.Surjective dihedralPairExchange := by
  intro b
  obtain ⟨g, hg⟩ := dihedralBlockQuotient_surjective (Multiplicative.ofAdd fun _ => b.toAdd)
  exact ⟨g, congrArg (fun z : Multiplicative (Fin 2 → ZMod 2) =>
    Multiplicative.ofAdd (z.toAdd 0)) hg⟩

/-- The two original quartet actions exchange their pairs together. -/
def matchedDihedral : Subgroup (dihedralBlock × dihedralBlock) where
  carrier := {g | dihedralPairExchange g.1 = dihedralPairExchange g.2}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change dihedralPairExchange (a.1 * b.1) = dihedralPairExchange (a.2 * b.2)
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) ha hb
  inv_mem' {a} ha := by
    change dihedralPairExchange a.1⁻¹ = dihedralPairExchange a.2⁻¹
    rw [map_inv, map_inv]
    exact congrArg Inv.inv ha

@[simp] theorem mem_matchedDihedral (g : dihedralBlock × dihedralBlock) :
    g ∈ matchedDihedral ↔ dihedralPairExchange g.1 = dihedralPairExchange g.2 := Iff.rfl

theorem matchedDihedral_fst_surjective :
    Function.Surjective (fun g : matchedDihedral => g.val.1) :=
  fun g => ⟨⟨(g, g), rfl⟩, rfl⟩

theorem matchedDihedral_snd_surjective :
    Function.Surjective (fun g : matchedDihedral => g.val.2) :=
  fun g => ⟨⟨(g, g), rfl⟩, rfl⟩

end Erdos1162
