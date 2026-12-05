module

public import Erdos1162.BlockType
public import Erdos1162.ChartMatching
public import Erdos1162.LayoutRecovery
public import Erdos1162.ProfilePointLabel
public import Erdos1162.CanonicalConfiguration

/-!
# Recovery of labelled configurations from their subgroups

`HasProfileCharts` requires the subgroup to induce the prescribed orbit action in every chart of a
labelled layout. `profile_eq_of_orbitCharts` recovers the four multiplicities and the odd marker,
and `layout_eq_of_orbitCharts` recovers the layout up to reordering copies of each type and applying
local normalizers. A full configuration supplies these charts, and
`realizeProfileConfiguration_injective_on_full` shows that its realized subgroup determines the
configuration.
-/

public section

namespace Erdos1162

variable {R : ℕ} {ε : Bool}
variable (M : ∀ i, BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i))

/-- Every orbit chart in a labelled profile can be read from the actual subgroup. -/
abbrev HasProfileCharts {p : ↥(profileFiber R ε)} (l : ProfileLayout ε p.val)
    (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat)))) :=
  ∀ b : ProfileBlock ε p.val,
    IsOrbitChart H (M b.1).group (fun x => profilePointLabel p l ⟨b,x⟩)

private theorem match_profile_charts {p q : ↥(profileFiber R ε)}
    (l : ProfileLayout ε p.val) (l' : ProfileLayout ε q.val)
    (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hp : HasProfileCharts M (p := p) l H) (hq : HasProfileCharts M (p := q) l' H) :
    ∃ σ : ProfileBlock ε p.val ≃ ProfileBlock ε q.val, ∀ i,
      ∃ c : Fin (profileOrbitDegree i.1) ≃ Fin (profileOrbitDegree (σ i).1),
        (∀ x, profilePointLabel p l ⟨i,x⟩ = profilePointLabel q l' ⟨σ i,c x⟩) ∧
        (M i.1).group.map c.permCongrHom.toMonoidHom = (M (σ i).1).group := by
  have hne (i : Fin 6) : Nonempty (Fin (profileOrbitDegree i)) := by
    have h : 0 < profileOrbitDegree i := by fin_cases i <;> decide
    exact ⟨⟨0, h⟩⟩
  let (i : ProfileBlock ε p.val) : Nonempty (Fin (profileOrbitDegree i.1)) := hne i.1
  let (i : ProfileBlock ε q.val) : Nonempty (Fin (profileOrbitDegree i.1)) := hne i.1
  exact orbit_layout_recovery (profilePointLabel p l) (profilePointLabel q l') H
    (fun i => (M i.1).group) (fun i => (M i.1).group) hp hq
    (fun i => (M i.1).transitive) (fun i => (M i.1).transitive)

private theorem profileMultiplicity_injective (ε : Bool) : Function.Injective (profileMultiplicity ε) := by
  rintro ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩ ⟨⟨⟨⟨b',v'⟩,a'⟩,e'⟩,s'⟩ hm
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  have h2 := congrFun hm 2
  have h3 := congrFun hm 3
  have h4 := congrFun hm 4
  cases s <;> cases s' <;> simp_all [profileMultiplicity]

/-- The labelled orbit actions determine all four multiplicities and the odd marker. -/
theorem profile_eq_of_orbitCharts {p q : ↥(profileFiber R ε)}
    (l : ProfileLayout ε p.val) (l' : ProfileLayout ε q.val)
    (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hp : HasProfileCharts M (p := p) l H) (hq : HasProfileCharts M (p := q) l' H) : p = q := by
  obtain ⟨σ, hs⟩ := match_profile_charts M (p := p) (q := q) l l' H hp hq
  have hm := multiplicities_eq_of_matching σ (fun b => by
    obtain ⟨c, _, hc⟩ := hs b
    exact (block_type_eq_of_conjugate M c hc).symm)
  exact Subtype.ext (profileMultiplicity_injective ε hm)

private theorem profile_pointCharts_subset {p : ↥(profileFiber R ε)}
    (l l' : ProfileLayout ε p.val) (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hl : HasProfileCharts M (p := p) l H) (hl' : HasProfileCharts M (p := p) l' H) (i : Fin 6) :
    pointCharts _ _ profileOrbitNormalizer l.out i ⊆ pointCharts _ _ profileOrbitNormalizer l'.out i := by
  obtain ⟨σ, hs⟩ := match_profile_charts M (p := p) (q := p) l l' H hl hl'
  apply pointCharts_subset_of_copy_match
  intro t j
  have hm := hs ⟨t,j⟩
  generalize hb : σ ⟨t,j⟩ = b at hm
  obtain ⟨t', k⟩ := b
  obtain ⟨c, hpoint, hc⟩ := hm
  have htt : t = t' := block_type_eq_of_conjugate M c hc
  subst t'
  have hN : c ∈ profileOrbitNormalizer t := by
    rw [← (M t).normalizer_eq]
    exact chart_mem_normalizer _ c hc
  exact ⟨k, ⟨c, hN⟩, fun x => (profilePositionsLabel p).injective (hpoint x)⟩

/-- After the orbit profile is recovered, the subgroup determines its layout modulo local normalizers. -/
theorem layout_eq_of_orbitCharts {p : ↥(profileFiber R ε)}
    (l l' : ProfileLayout ε p.val) (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hl : HasProfileCharts M (p := p) l H) (hl' : HasProfileCharts M (p := p) l' H) : l = l' := by
  have h := layout_eq_of_pointCharts_eq (profileMultiplicity ε p.val) profileOrbitDegree
    profileOrbitNormalizer (fun i => by fin_cases i <;> decide)
    (p := l.out) (q := l'.out) (funext fun i => Set.Subset.antisymm
      (profile_pointCharts_subset M (p := p) l l' H hl hl' i) (profile_pointCharts_subset M (p := p) l' l H hl' hl i))
  exact l.out_eq.symm.trans (h.trans l'.out_eq)

/-- Full projection supplies the orbit charts of the realized subgroup. -/
theorem hasProfileCharts_realize (x : LabelledConfiguration R ε) (hx : ConfigurationFull x) :
    HasProfileCharts M (p := x.1) x.2.1 (realizeProfileConfiguration M x) := fun b =>
  isOrbitChart_realizeBlockLift _ _ _ (fun i => (M i.1).quotient_surjective) _ b
    ((configurationQuotientSubgroup_full_iff x.1 x.2.2 b).mpr (hx b))

/-- A full labelled configuration is recovered from its actual permutation subgroup. -/
theorem realizeProfileConfiguration_injective_on_full :
    Function.Injective (fun c : {x : LabelledConfiguration R ε // ConfigurationFull x} =>
      realizeProfileConfiguration M c.1) := by
  rintro ⟨⟨p,l,U⟩, hU⟩ ⟨⟨q,l',V⟩, hV⟩ h
  change realizeProfileConfiguration M ⟨p,l,U⟩ = realizeProfileConfiguration M ⟨q,l',V⟩ at h
  have hleft := hasProfileCharts_realize M ⟨p,l,U⟩ hU
  rw [h] at hleft
  have hright := hasProfileCharts_realize M ⟨q,l',V⟩ hV
  obtain rfl := profile_eq_of_orbitCharts M (p := p) (q := q) l l' _ hleft hright
  obtain rfl := layout_eq_of_orbitCharts M (p := p) l l' _ hleft hright
  have hspace := realizeBlockLift_injective (fun i : ProfileBlock ε p.val => (M i.1).group)
    (profilePointLabel p l) (fun i => (M i.1).quotient) (fun i => (M i.1).quotient_surjective) h
  obtain rfl := configurationQuotientSubgroup_injective p hspace
  rfl

end Erdos1162
