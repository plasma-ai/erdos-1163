module

public import Erdos1162.EightCensusCriterion
public import Erdos1162.FastMaskComplete
public import Erdos1162.SectionCoverageBooleanData

/-!
# Normal generation in transitive binary groups of degree eight

For a transitive `2`-subgroup `K` of `S₈`, every normal subgroup of `K` has normal generation number
at most three, except `K` itself when `K` is conjugate to the extraspecial block
`ExtraspecialBlock.finBlock` (`degreeEight_normalGen_le_three_or_conj_finBlock`). The proof applies
the census criterion to the completed mask census and its section coverage data.
-/

public section

open Equiv

namespace Erdos1162

/-- For a transitive binary action of degree eight, every ambient normal
subgroup has at most three normal generators, except for the whole group
when that action is conjugate to the extraspecial block. -/
theorem degreeEight_normalGen_le_three_or_conj_finBlock
    (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (N : Subgroup K) [N.Normal] :
    normalGenerationNumber N ≤ 3 ∨ N = ⊤ ∧ ∃ p : Perm (Fin 8),
      K.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock :=
  TreeSylowEight.normalGen_le_three_or_conj_finBlock_of_census
    TreeSylowEight.fast_census_complete
    TreeSylowEight.normalGen_le_three_or_exceptionalMask_of_members K hK N

/-- info: 'Erdos1162.degreeEight_normalGen_le_three_or_conj_finBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeEight_normalGen_le_three_or_conj_finBlock

end Erdos1162
