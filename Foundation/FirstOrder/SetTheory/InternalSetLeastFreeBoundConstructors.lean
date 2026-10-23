module

public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The exact least native natural free-name bound of a term. -/
def IsInternalSetTermLeastFreeBound (n t k : V) : Prop :=
  k ∈ (ω : V) ∧ IsInternalSetTerm k n t ∧
    ∀ j ∈ k, ¬ IsInternalSetTerm j n t

/-- One fixed parameter-free definition, with argument order n, t, k. -/
def IsInternalSetTermLeastFreeBound.dfn : Semisentence ℒₛₑₜ 3 := f“n t k.
  k ∈ !isω ∧ !IsInternalSetTerm.dfn k n t ∧
    ∀ j ∈ k, ¬ !IsInternalSetTerm.dfn j n t”

instance IsInternalSetTermLeastFreeBound.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTermLeastFreeBound via
      IsInternalSetTermLeastFreeBound.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTermLeastFreeBound.dfn,
    IsInternalSetTermLeastFreeBound]⟩

instance IsInternalSetTermLeastFreeBound.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetTermLeastFreeBound :=
  IsInternalSetTermLeastFreeBound.defined.to_definable

theorem IsInternalSetTermLeastFreeBound.unique {n t k l : V}
    (hk : IsInternalSetTermLeastFreeBound n t k)
    (hl : IsInternalSetTermLeastFreeBound n t l) : k = l := by
  letI : IsOrdinal k := IsOrdinal.nat hk.1
  letI : IsOrdinal l := IsOrdinal.nat hl.1
  rcases IsOrdinal.mem_trichotomy k l with hkl | hEq | hlk
  · exact (hl.2.2 k hkl hk.2.1).elim
  · exact hEq
  · exact (hk.2.2 l hlk hl.2.1).elim

/-- An exact term bound is below every adequate native natural bound. -/
theorem IsInternalSetTermLeastFreeBound.subset_of_term {n t k j : V}
    (hk : IsInternalSetTermLeastFreeBound n t k)
    (hj : j ∈ (ω : V)) (ht : IsInternalSetTerm j n t) : k ⊆ j := by
  letI : IsOrdinal k := IsOrdinal.nat hk.1
  letI : IsOrdinal j := IsOrdinal.nat hj
  rcases IsOrdinal.mem_trichotomy k j with hkj | hEq | hjk
  · exact IsOrdinal.subset_iff.mpr (Or.inr hkj)
  · exact hEq ▸ subset_refl k
  · exact (hk.2.2 j hjk ht).elim

private theorem termLeast_bvar {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    IsInternalSetTermLeastFreeBound n (internalSetBvar i) 0 := by
  refine ⟨zero_mem_ω, isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩, ?_⟩
  intro j hj
  simp only [zero_def, not_mem_empty] at hj

private theorem termLeast_fvar {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) :
    IsInternalSetTermLeastFreeBound n (internalSetFvar i) (succ i) := by
  refine ⟨ω_succ_closed hi,
    isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_succ_self i⟩, ?_⟩
  intro j hj ht
  have hij := (isInternalSetTerm_fvar_iff.mp ht).2
  rcases mem_succ_iff.mp hj with rfl | hji
  · exact mem_irrefl j hij
  · exact mem_asymm hij hji

@[simp] theorem isInternalSetTermLeastFreeBound_bvar_iff {n i k : V} :
    IsInternalSetTermLeastFreeBound n (internalSetBvar i) k ↔
      n ∈ (ω : V) ∧ i ∈ n ∧ k = 0 := by
  constructor
  · intro hk
    obtain ⟨hn, hi⟩ := isInternalSetTerm_bvar_iff.mp hk.2.1
    exact ⟨hn, hi, hk.unique (termLeast_bvar hn hi)⟩
  · rintro ⟨hn, hi, rfl⟩
    exact termLeast_bvar hn hi

@[simp] theorem isInternalSetTermLeastFreeBound_fvar_iff {n i k : V} :
    IsInternalSetTermLeastFreeBound n (internalSetFvar i) k ↔
      n ∈ (ω : V) ∧ i ∈ (ω : V) ∧ k = succ i := by
  constructor
  · intro hk
    obtain ⟨hn, hi⟩ := isInternalSetTerm_fvar_iff.mp hk.2.1
    have hiω := IsOrdinal.ω.transitive k hk.1 i hi
    exact ⟨hn, hiω, hk.unique (termLeast_fvar hn hiω)⟩
  · rintro ⟨hn, hi, rfl⟩
    exact termLeast_fvar hn hi

/-- Intrinsic constructor characterization; no external standardness is used. -/
theorem isInternalSetTermLeastFreeBound_iff {n t k : V} :
    IsInternalSetTermLeastFreeBound n t k ↔
      n ∈ (ω : V) ∧
        ((∃ i ∈ n, t = internalSetBvar i ∧ k = 0) ∨
          ∃ i ∈ (ω : V), t = internalSetFvar i ∧ k = succ i) := by
  constructor
  · intro hk
    refine ⟨hk.2.1.1, ?_⟩
    rcases hk.2.1.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, hi, rfl,
        (isInternalSetTermLeastFreeBound_bvar_iff.mp hk).2.2⟩
    · obtain ⟨_, hiω, hEq⟩ := isInternalSetTermLeastFreeBound_fvar_iff.mp hk
      exact Or.inr ⟨i, hiω, rfl, hEq⟩
  · rintro ⟨hn, h⟩
    rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact termLeast_bvar hn hi
    · exact termLeast_fvar hn hi

/-- Every native omega-free-name term has exactly one least free bound. -/
theorem IsInternalSetTerm.existsUnique_leastFreeBound {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) :
    ∃! k, IsInternalSetTermLeastFreeBound n t k := by
  have hn := ht.1
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have h := termLeast_bvar hn hi
    exact ⟨0, h, fun k hk ↦ hk.unique h⟩
  · have h := termLeast_fvar hn hi
    exact ⟨succ i, h, fun k hk ↦ hk.unique h⟩

/-- Binary union computes the maximum of two native natural bounds. -/
theorem internalSetNatural_union_mem_omega {a b : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) : a ∪ b ∈ (ω : V) := by
  letI : IsOrdinal a := IsOrdinal.nat ha
  letI : IsOrdinal b := IsOrdinal.nat hb
  rcases IsOrdinal.subset_or_supset a b with hab | hba
  · simpa only [union_eq_iff_left.mpr hab] using hb
  · simpa only [union_eq_iff_right.mpr hba] using ha

private theorem union_bound_minimal {a b j : V}
    (hj : j ∈ a ∪ b) (ha : a ⊆ j) (hb : b ⊆ j) : False := by
  have hUnion : a ∪ b ⊆ j := fun x hx ↦ (mem_union_iff.mp hx).elim (ha x) (hb x)
  exact mem_irrefl j (hUnion j hj)

variable [V ⊧ₘ* 𝗭𝗙]

/-- An exact formula bound is below every adequate native natural bound. -/
theorem IsInternalSetLeastFreeBound.subset_of_formula {n p k j : V}
    (hk : IsInternalSetLeastFreeBound n p k)
    (hj : j ∈ (ω : V)) (hp : IsInternalSetFormula j n p) : k ⊆ j := by
  letI : IsOrdinal k := IsOrdinal.nat hk.1
  letI : IsOrdinal j := IsOrdinal.nat hj
  rcases IsOrdinal.mem_trichotomy k j with hkj | hEq | hjk
  · exact IsOrdinal.subset_iff.mpr (Or.inr hkj)
  · exact hEq ▸ subset_refl k
  · exact (hk.2.2 j hjk hp).elim

theorem IsInternalSetLeastFreeBound.rel {n r t u a b : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTermLeastFreeBound n t a)
    (hu : IsInternalSetTermLeastFreeBound n u b) :
    IsInternalSetLeastFreeBound n (internalSetRel r t u) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega ht.1 hu.1
  refine ⟨hab, isInternalSetFormula_rel_iff.mpr
    ⟨ht.2.1.1, hr, ht.2.1.mono_free (subset_union_left a b),
      hu.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨_, _, hjt, hju⟩ := isInternalSetFormula_rel_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (ht.subset_of_term hjω hjt) (hu.subset_of_term hjω hju)

theorem IsInternalSetLeastFreeBound.nrel {n r t u a b : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTermLeastFreeBound n t a)
    (hu : IsInternalSetTermLeastFreeBound n u b) :
    IsInternalSetLeastFreeBound n (internalSetNRel r t u) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega ht.1 hu.1
  refine ⟨hab, isInternalSetFormula_nrel_iff.mpr
    ⟨ht.2.1.1, hr, ht.2.1.mono_free (subset_union_left a b),
      hu.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨_, _, hjt, hju⟩ := isInternalSetFormula_nrel_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (ht.subset_of_term hjω hjt) (hu.subset_of_term hjω hju)

theorem IsInternalSetLeastFreeBound.verum {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetLeastFreeBound n internalSetVerum 0 := by
  refine ⟨zero_mem_ω, isInternalSetFormula_verum_iff.mpr hn, ?_⟩
  intro j hj
  simp only [zero_def, not_mem_empty] at hj

theorem IsInternalSetLeastFreeBound.falsum {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetLeastFreeBound n internalSetFalsum 0 := by
  refine ⟨zero_mem_ω, isInternalSetFormula_falsum_iff.mpr hn, ?_⟩
  intro j hj
  simp only [zero_def, not_mem_empty] at hj

theorem IsInternalSetLeastFreeBound.and {n p q a b : V}
    (hp : IsInternalSetLeastFreeBound n p a)
    (hq : IsInternalSetLeastFreeBound n q b) :
    IsInternalSetLeastFreeBound n (internalSetAnd p q) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega hp.1 hq.1
  refine ⟨hab, isInternalSetFormula_and_iff.mpr
    ⟨hp.2.1.mono_free (subset_union_left a b),
      hq.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨hjp, hjq⟩ := isInternalSetFormula_and_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (hp.subset_of_formula hjω hjp) (hq.subset_of_formula hjω hjq)

theorem IsInternalSetLeastFreeBound.or {n p q a b : V}
    (hp : IsInternalSetLeastFreeBound n p a)
    (hq : IsInternalSetLeastFreeBound n q b) :
    IsInternalSetLeastFreeBound n (internalSetOr p q) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega hp.1 hq.1
  refine ⟨hab, isInternalSetFormula_or_iff.mpr
    ⟨hp.2.1.mono_free (subset_union_left a b),
      hq.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨hjp, hjq⟩ := isInternalSetFormula_or_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (hp.subset_of_formula hjω hjp) (hq.subset_of_formula hjω hjq)

theorem IsInternalSetLeastFreeBound.all {n p k : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetLeastFreeBound (succ n) p k) :
    IsInternalSetLeastFreeBound n (internalSetAll p) k := by
  refine ⟨hp.1, isInternalSetFormula_all_iff.mpr ⟨hn, hp.2.1⟩, ?_⟩
  intro j hj hjForm
  exact hp.2.2 j hj (isInternalSetFormula_all_iff.mp hjForm).2

theorem IsInternalSetLeastFreeBound.exs {n p k : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetLeastFreeBound (succ n) p k) :
    IsInternalSetLeastFreeBound n (internalSetExs p) k := by
  refine ⟨hp.1, isInternalSetFormula_exs_iff.mpr ⟨hn, hp.2.1⟩, ?_⟩
  intro j hj hjForm
  exact hp.2.2 j hj (isInternalSetFormula_exs_iff.mp hjForm).2

@[simp] theorem isInternalSetLeastFreeBound_verum_iff {n k : V} :
    IsInternalSetLeastFreeBound n internalSetVerum k ↔ n ∈ (ω : V) ∧ k = 0 := by
  constructor
  · intro hk
    have hn := isInternalSetFormula_verum_iff.mp hk.2.1
    exact ⟨hn, hk.unique (IsInternalSetLeastFreeBound.verum hn)⟩
  · rintro ⟨hn, rfl⟩
    exact IsInternalSetLeastFreeBound.verum hn

@[simp] theorem isInternalSetLeastFreeBound_falsum_iff {n k : V} :
    IsInternalSetLeastFreeBound n internalSetFalsum k ↔ n ∈ (ω : V) ∧ k = 0 := by
  constructor
  · intro hk
    have hn := isInternalSetFormula_falsum_iff.mp hk.2.1
    exact ⟨hn, hk.unique (IsInternalSetLeastFreeBound.falsum hn)⟩
  · rintro ⟨hn, rfl⟩
    exact IsInternalSetLeastFreeBound.falsum hn

@[simp] theorem isInternalSetLeastFreeBound_all_iff {n p k : V} :
    IsInternalSetLeastFreeBound n (internalSetAll p) k ↔
      n ∈ (ω : V) ∧ IsInternalSetLeastFreeBound (succ n) p k := by
  constructor
  · intro hk
    obtain ⟨hn, hp⟩ := isInternalSetFormula_all_iff.mp hk.2.1
    refine ⟨hn, hk.1, hp, ?_⟩
    intro j hj hjp
    exact hk.2.2 j hj (isInternalSetFormula_all_iff.mpr ⟨hn, hjp⟩)
  · rintro ⟨hn, hp⟩
    exact IsInternalSetLeastFreeBound.all hn hp

@[simp] theorem isInternalSetLeastFreeBound_exs_iff {n p k : V} :
    IsInternalSetLeastFreeBound n (internalSetExs p) k ↔
      n ∈ (ω : V) ∧ IsInternalSetLeastFreeBound (succ n) p k := by
  constructor
  · intro hk
    obtain ⟨hn, hp⟩ := isInternalSetFormula_exs_iff.mp hk.2.1
    refine ⟨hn, hk.1, hp, ?_⟩
    intro j hj hjp
    exact hk.2.2 j hj (isInternalSetFormula_exs_iff.mpr ⟨hn, hjp⟩)
  · rintro ⟨hn, hp⟩
    exact IsInternalSetLeastFreeBound.exs hn hp

end LO.FirstOrder.SetTheory
