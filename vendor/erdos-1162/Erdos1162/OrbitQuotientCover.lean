module

public import Erdos1162.OrbitKernelComparison

/-!
# Quotient maps through a surjection of local groups

`orbitQuotientMap_card_le_of_surjective` shows that for a surjection `π : U → Q` of finite groups
and any subgroup `J` of a finite group, the quotient maps from `J` to `Q` number at most those to
`U`, since each full fibre lifts by taking its inverse image.
-/

public section

namespace Erdos1162

/-- A surjection on local groups lifts each full fibre by taking the inverse image.
Consequently the smaller permutation action need only surject onto the quotient. -/
theorem orbitQuotientMap_card_le_of_surjective
    {G U Q : Type} [Group G] [Group U] [Group Q] [Finite G] [Finite U]
    (J : Subgroup G) (π : U →* Q) (hπ : Function.Surjective π) :
    Nat.card (OrbitQuotientMap J Q) ≤ Nat.card (OrbitQuotientMap J U) := by
  rw [card_orbitQuotientMap_eq_fibre, card_orbitQuotientMap_eq_fibre]
  apply Nat.card_le_card_of_surjective (OrbitFibre.quotientImage (J := J) π hπ)
  intro T
  let f := (MonoidHom.id G).prodMap π
  have hf : Function.Surjective f := Function.Surjective.prodMap Function.surjective_id hπ
  let S := T.val.comap f
  have hmap : S.map f = T.val := Subgroup.map_comap_eq_self_of_surjective hf _
  have hfirst : S.map (MonoidHom.fst G U) = J := by
    calc
      _ = (S.map f).map (MonoidHom.fst G Q) := (Subgroup.map_map _ _ _).symm
      _ = J := hmap ▸ T.property.1
  have hsecond : S.map (MonoidHom.snd G U) = ⊤ := by
    apply top_unique
    intro u _
    have hu : π u ∈ T.val.map (MonoidHom.snd G Q) := by
      rw [T.property.2]
      exact Subgroup.mem_top _
    obtain ⟨⟨g,q⟩,hg,hq⟩ := hu
    change q = π u at hq
    exact ⟨(g,u),show (g,π u) ∈ T.val from hq ▸ hg,rfl⟩
  exact ⟨⟨S,hfirst,hsecond⟩,Subtype.ext hmap⟩

end Erdos1162
