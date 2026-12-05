module

public import Erdos1162.BlockModel

/-!
# Orbit types determined by degree and order

`BinaryOrbitBlock.card_group` gives the order `c · 2^k` for a block with kernel of order `c` and
binary quotient of dimension `k`. Among the six profile orbit types, the degree and group order
determine the type (`profileOrbitType_eq_of_degree_card`). Consequently a conjugacy of orbit actions
preserves the type, including the distinction between the two degree-four actions
(`block_type_eq_of_conjugate`).
-/

public section

namespace Erdos1162

/-- The binary quotient and its kernel determine the order of a transitive block. -/
theorem BinaryOrbitBlock.card_group {d k c : ℕ} {N : Subgroup (Equiv.Perm (Fin d))}
    (M : BinaryOrbitBlock d k c N) : Nat.card M.group = c * 2 ^ k := by
  have h := M.quotient.ker.card_mul_index
  rw [M.card_ker, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr M.quotient_surjective, Subgroup.card_top] at h
  change c * Nat.card (Fin k → ZMod 2) = _ at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod 2),
    ZMod.card] using h.symm

/-- The degree and group order identify an orbit type. -/
theorem profileOrbitType_eq_of_degree_card
    (M : ∀ i, BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
      (profileOrbitKernelCard i) (profileOrbitNormalizer i))
    {i j : Fin 6} (hd : profileOrbitDegree i = profileOrbitDegree j)
    (hc : Nat.card (M i).group = Nat.card (M j).group) : i = j := by
  rw [(M i).card_group, (M j).card_group] at hc
  have h : Function.Injective (fun t : Fin 6 =>
    (profileOrbitDegree t, profileOrbitKernelCard t * 2 ^ profileOrbitRank t)) := by decide
  exact h (Prod.ext hd hc)

/-- A conjugacy between two orbit actions preserves their type. The degree and
the group order distinguish all six types, including the two actions of degree four. -/
theorem block_type_eq_of_conjugate
    (M : ∀ i, BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
      (profileOrbitKernelCard i) (profileOrbitNormalizer i))
    {i j : Fin 6} (e : Fin (profileOrbitDegree i) ≃ Fin (profileOrbitDegree j))
    (he : (M i).group.map e.permCongrHom.toMonoidHom = (M j).group) : i = j := by
  have hd : profileOrbitDegree i = profileOrbitDegree j := by
    simpa only [Nat.card_fin] using Nat.card_congr e
  have hc := congrArg (fun H : Subgroup (Equiv.Perm (Fin (profileOrbitDegree j))) =>
    Nat.card H) he
  change Nat.card ((M i).group.map _) = Nat.card (M j).group at hc
  rw [Subgroup.card_map_of_injective e.permCongrHom.injective] at hc
  exact profileOrbitType_eq_of_degree_card M hd hc

end Erdos1162
