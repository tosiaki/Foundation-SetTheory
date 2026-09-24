module

public import Foundation.FirstOrder.SetTheory.Topology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem ordinalPairType_strict_left {a b c : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hc : IsOrdinal c) (hac : a ∈ c) :
    ordinalPairInitialSegmentType ⟨a,b⟩ₖ ∈ ordinalPairInitialSegmentType ⟨c,b⟩ₖ := by
  apply ordinalPairInitialSegmentType_strictIncreasing
  refine ⟨IsOrdinalPair.mk ha hb, IsOrdinalPair.mk hc hb, ?_⟩
  simp only [kpair.π₁_kpair, kpair.π₂_kpair]
  have hsub : ordinalMax a b ⊆ ordinalMax c b := by
    intro x hx
    exact (mem_union_iff.mp hx).elim
      (fun h ↦ mem_union_iff.mpr (Or.inl (hc.transitive _ hac _ h)))
      (fun h ↦ mem_union_iff.mpr (Or.inr h))
  letI := ordinalMax_isOrdinal ha hb
  letI := ordinalMax_isOrdinal hc hb
  rcases (IsOrdinal.subset_iff.mp hsub) with he | hm
  · exact Or.inr ⟨he, Or.inl hac⟩
  · exact Or.inl hm

theorem ordinalPairType_strict_right {a b c : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hc : IsOrdinal c) (hbc : b ∈ c) :
    ordinalPairInitialSegmentType ⟨a,b⟩ₖ ∈ ordinalPairInitialSegmentType ⟨a,c⟩ₖ := by
  apply ordinalPairInitialSegmentType_strictIncreasing
  refine ⟨IsOrdinalPair.mk ha hb, IsOrdinalPair.mk ha hc, ?_⟩
  simp only [kpair.π₁_kpair, kpair.π₂_kpair]
  have hsub : ordinalMax a b ⊆ ordinalMax a c := by
    intro x hx
    exact (mem_union_iff.mp hx).elim
      (fun h ↦ mem_union_iff.mpr (Or.inl h))
      (fun h ↦ mem_union_iff.mpr (Or.inr (hc.transitive _ hbc _ h)))
  letI := ordinalMax_isOrdinal ha hb
  letI := ordinalMax_isOrdinal ha hc
  rcases (IsOrdinal.subset_iff.mp hsub) with he | hm
  · exact Or.inr ⟨he, Or.inr ⟨rfl, hbc⟩⟩
  · exact Or.inl hm

theorem omegaPairCode_left_subset {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    a ⊆ omegaPairCode a b := by
  exact strictIncreasing_function_subset_value
    (fun x ↦ ordinalPairInitialSegmentType ⟨x,b⟩ₖ) (by definability)
    (fun x y hx hy hxy ↦ ordinalPairType_strict_left hx (IsOrdinal.nat hb) hy hxy)
    (fun x _ ↦ ordinalPairInitialSegmentType_isOrdinal _) a (IsOrdinal.nat ha)

theorem omegaPairCode_right_subset {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    b ⊆ omegaPairCode a b := by
  exact strictIncreasing_function_subset_value
    (fun x ↦ ordinalPairInitialSegmentType ⟨a,x⟩ₖ) (by definability)
    (fun x y hx hy hxy ↦ ordinalPairType_strict_right (IsOrdinal.nat ha) hx hy hxy)
    (fun x _ ↦ ordinalPairInitialSegmentType_isOrdinal _) b (IsOrdinal.nat hb)

/-- Reserve arities zero and one, while encoding a finite input size and an
enumeration index. Surjectivity is not needed: unused arities may use a default. -/
noncomputable def finiteArityCode (k n : V) : V := succ (succ (omegaPairCode k n))

instance finiteArityCode.definable : ℒₛₑₜ-function₂[V] finiteArityCode := by
  unfold finiteArityCode
  definability

theorem finiteArityCode_mem_omega {k n : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    finiteArityCode k n ∈ (ω : V) :=
  ω_succ_closed (ω_succ_closed (omegaPairCode_mem_omega hk hn))

theorem finiteArityCode_injective {k n l m : V}
    (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) (hl : l ∈ (ω : V)) (hm : m ∈ (ω : V))
    (he : finiteArityCode k n = finiteArityCode l m) : k = l ∧ n = m :=
  omegaPairCode_injective hk hn hl hm (succ_inj (succ_inj he))

theorem finiteArityCode_input_subset {k n : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    k ⊆ finiteArityCode k n :=
  subset_trans (omegaPairCode_left_subset hk hn)
    (subset_trans (mem_subset_refl _) (mem_subset_refl _))

theorem two_subset_finiteArityCode {k n : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    (2 : V) ⊆ finiteArityCode k n := by
  have hNat := omegaPairCode_mem_omega hk hn
  letI : IsOrdinal (omegaPairCode k n) := IsOrdinal.nat hNat
  have h0 : (0 : V) ∈ succ (omegaPairCode k n) := by
    rcases IsOrdinal.subset_iff.mp (empty_subset (omegaPairCode k n)) with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)
  have h1 : (1 : V) ⊆ succ (omegaPairCode k n) := by
    intro x hx
    have hx0 : x = 0 := by simpa only [one_def, mem_singleton_iff] using hx
    exact hx0.symm ▸ h0
  intro x hx
  rcases (mem_two_iff x).mp hx with rfl | rfl
  · exact mem_succ_iff.mpr (Or.inr h0)
  · letI : IsOrdinal (succ (omegaPairCode k n)) := inferInstance
    letI : IsOrdinal (1 : V) := IsOrdinal.nat one_mem_ω
    rcases IsOrdinal.subset_iff.mp h1 with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)

end LO.FirstOrder.SetTheory
