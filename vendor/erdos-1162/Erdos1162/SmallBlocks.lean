module

public import Erdos1162.BlockModel
public import Erdos1162.DihedralBlock
public import Erdos1162.KleinBlock
public import Erdos1162.SymmetricBlocks
public import Erdos1162.ExtraspecialNormalizer

/-!
# The six profile blocks

`profileBlock` assembles the six transitive blocks of the profile as `BinaryOrbitBlock`s, each with
its binary quotient, kernel order and normalizer. In profile order they are the dihedral and Klein
blocks on four points, the symmetric block on two points, the extraspecial block on eight points,
the symmetric block on three points and the fixed point.
-/

@[expose] public section

namespace Erdos1162

/-- The six transitive blocks realizing the profile weights and binary quotient data. -/
noncomputable def profileBlock : (i : Fin 6) →
    BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
      (profileOrbitKernelCard i) (profileOrbitNormalizer i)
  | 0 => ⟨dihedralBlock, dihedralBlockQuotient, dihedralBlockQuotient_surjective,
      dihedralBlockQuotient_card_ker, dihedralBlock_transitive, dihedralBlock_normalizer⟩
  | 1 => ⟨kleinBlock, kleinBlockQuotient, kleinBlockQuotient_surjective,
      card_ker_kleinBlockQuotient, kleinBlock_transitive, normalizer_kleinBlock⟩
  | 2 => ⟨symmetricBlock 2, symmetricBlockSign 2, symmetricBlockSign_surjective 2,
      cyclicBlockSign_card_ker, symmetricBlock_transitive 2, symmetricBlock_normalizer 2⟩
  | 3 => ⟨ExtraspecialBlock.finBlock, ExtraspecialBlock.finQuotient,
      ExtraspecialBlock.finQuotient_surjective, ExtraspecialBlock.card_finQuotient_ker,
      ExtraspecialBlock.finBlock_transitive, ExtraspecialBlock.normalizer_finBlock⟩
  | 4 => ⟨symmetricBlock 3, symmetricBlockSign 3, symmetricBlockSign_surjective 3,
      threeBlockSign_card_ker, symmetricBlock_transitive 3, symmetricBlock_normalizer 3⟩
  | 5 => ⟨symmetricBlock 1, fixedBlockQuotient, fixedBlockQuotient_surjective,
      fixedBlockQuotient_card_ker, symmetricBlock_transitive 1, symmetricBlock_normalizer 1⟩

end Erdos1162
