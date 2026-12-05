module

public import Erdos1162.ExceptionalQuotient
public import Erdos1162.ExtraspecialEightStructure
public import Erdos1162.DegreeEightNormalGeneration

/-!
# Nonabelian quotients in the exceptional degree-eight case

Let `K` be a transitive `2`-subgroup of `S₈` with a normal subgroup that needs at least four normal
generators. Then every normal subgroup `Q` with `K ⧸ Q` nonabelian is trivial, and `K ⧸ Q` has
center and derived subgroup of order two (`degreeEight_quotient_center_commutator_card_two`).
-/

public section

open Equiv

namespace Erdos1162

/-- A nonabelian quotient in the degree-eight exceptional case has trivial
kernel, center of order two and derived group of order two. -/
theorem degreeEight_quotient_center_commutator_card_two
    (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (N Q : Subgroup K) [N.Normal] [Q.Normal]
    (hrank : 4 ≤ normalGenerationNumber N) (hnonabelian : ¬ IsMulCommutative (K ⧸ Q)) :
    Q = ⊥ ∧ Nat.card (Subgroup.center (K ⧸ Q)) = 2 ∧ Nat.card (commutator (K ⧸ Q)) = 2 := by
  obtain ⟨_,p,hp⟩ := (degreeEight_normalGen_le_three_or_conj_finBlock K hK N).resolve_left (by omega)
  let e := ((MulAut.conj p).subgroupMap K).trans (MulEquiv.subgroupCongr hp)
  exact quotient_eq_bot_and_card_center_eq_two e
    ExtraspecialBlock.commutator_finBlock_eq_center
    (ExtraspecialBlock.commutator_finBlock_eq_center.symm ▸ ExtraspecialBlock.card_center_finBlock)
    Q hnonabelian

/-- info: 'Erdos1162.degreeEight_quotient_center_commutator_card_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeEight_quotient_center_commutator_card_two

end Erdos1162
