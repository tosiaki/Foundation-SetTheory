module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Enlarging the native free-name context preserves term validity. -/
theorem IsInternalSetTerm.mono_free {X Y n t : V}
    (ht : IsInternalSetTerm X n t) (hXY : X ⊆ Y) : IsInternalSetTerm Y n t := by
  refine ⟨ht.1, ?_⟩
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨x, hXY x hx, rfl⟩

/-- A native variable with natural-number free names has a finite free
context, including internally nonstandard indices and bound contexts. -/
theorem IsInternalSetTerm.exists_finite_free_bound {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) :
    ∃ k ∈ (ω : V), IsInternalSetTerm k n t := by
  have hn := ht.1
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨0, zero_mem_ω, isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩⟩
  · exact ⟨succ x, ω_succ_closed hx,
      isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_succ_self x⟩⟩

private theorem exists_common_free_bound {k l : V}
    (hk : k ∈ (ω : V)) (hl : l ∈ (ω : V)) :
    ∃ m ∈ (ω : V), k ⊆ m ∧ l ⊆ m := by
  letI : IsOrdinal k := IsOrdinal.nat hk
  letI : IsOrdinal l := IsOrdinal.nat hl
  rcases IsOrdinal.subset_or_supset k l with hkl | hlk
  · exact ⟨l, hl, hkl, subset_refl l⟩
  · exact ⟨k, hk, subset_refl k, hlk⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Free-context monotonicity for every native formula code. The
induction property is definable; no external well-foundedness is assumed. -/
theorem IsInternalSetFormula.mono_free {X Y n p : V}
    (hp : IsInternalSetFormula X n p) (hXY : X ⊆ Y) : IsInternalSetFormula Y n p := by
  have hAll : ∀ Y, X ⊆ Y → IsInternalSetFormula Y n p := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ Y, X ⊆ Y → IsInternalSetFormula Y n p) (by definability)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u hn hr ht hu Y hXY
      exact isInternalSetFormula_rel_iff.mpr ⟨hn, hr, ht.mono_free hXY, hu.mono_free hXY⟩
    · intro n r t u hn hr ht hu Y hXY
      exact isInternalSetFormula_nrel_iff.mpr ⟨hn, hr, ht.mono_free hXY, hu.mono_free hXY⟩
    · intro n hn Y _hXY
      exact isInternalSetFormula_verum_iff.mpr hn
    · intro n hn Y _hXY
      exact isInternalSetFormula_falsum_iff.mpr hn
    · intro n p q _hp _hq ihp ihq Y hXY
      exact isInternalSetFormula_and_iff.mpr ⟨ihp Y hXY, ihq Y hXY⟩
    · intro n p q _hp _hq ihp ihq Y hXY
      exact isInternalSetFormula_or_iff.mpr ⟨ihp Y hXY, ihq Y hXY⟩
    · intro n p hn _hp ih Y hXY
      exact isInternalSetFormula_all_iff.mpr ⟨hn, ih Y hXY⟩
    · intro n p hn _hp ih Y hXY
      exact isInternalSetFormula_exs_iff.mpr ⟨hn, ih Y hXY⟩
  exact hAll Y hXY

/-- Every native formula whose free names are internal naturals fits in
one finite native free context. Bounds are combined by ordinal comparison,
not by choosing bounds for an external family of formulas. -/
theorem IsInternalSetFormula.exists_finite_free_bound {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃ k ∈ (ω : V), IsInternalSetFormula k n p := by
  refine IsInternalSetFormula.induction
    (fun n p ↦ ∃ k ∈ (ω : V), IsInternalSetFormula k n p) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    obtain ⟨k, hk, ht⟩ := ht.exists_finite_free_bound
    obtain ⟨l, hl, hu⟩ := hu.exists_finite_free_bound
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_rel_iff.mpr
      ⟨hn, hr, ht.mono_free hkm, hu.mono_free hlm⟩⟩
  · intro n r t u hn hr ht hu
    obtain ⟨k, hk, ht⟩ := ht.exists_finite_free_bound
    obtain ⟨l, hl, hu⟩ := hu.exists_finite_free_bound
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_nrel_iff.mpr
      ⟨hn, hr, ht.mono_free hkm, hu.mono_free hlm⟩⟩
  · intro n hn
    exact ⟨0, zero_mem_ω, isInternalSetFormula_verum_iff.mpr hn⟩
  · intro n hn
    exact ⟨0, zero_mem_ω, isInternalSetFormula_falsum_iff.mpr hn⟩
  · intro n p q _hp _hq ihp ihq
    obtain ⟨k, hk, hp⟩ := ihp
    obtain ⟨l, hl, hq⟩ := ihq
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_and_iff.mpr
      ⟨hp.mono_free hkm, hq.mono_free hlm⟩⟩
  · intro n p q _hp _hq ihp ihq
    obtain ⟨k, hk, hp⟩ := ihp
    obtain ⟨l, hl, hq⟩ := ihq
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_or_iff.mpr
      ⟨hp.mono_free hkm, hq.mono_free hlm⟩⟩
  · intro n p hn _hp ih
    obtain ⟨k, hk, hp⟩ := ih
    exact ⟨k, hk, isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩⟩
  · intro n p hn _hp ih
    obtain ⟨k, hk, hp⟩ := ih
    exact ⟨k, hk, isInternalSetFormula_exs_iff.mpr ⟨hn, hp⟩⟩

/-- The least finite free-name context in which a native formula is valid.
Bound context n and candidate free bound k are arbitrary native naturals. -/
def IsInternalSetLeastFreeBound (n p k : V) : Prop :=
  k ∈ (ω : V) ∧ IsInternalSetFormula k n p ∧
    ∀ j ∈ k, ¬ IsInternalSetFormula j n p

/-- One fixed parameter-free formula, not a model-specific witness to
parameter-bearing definability. Argument order is n, p, k. -/
def IsInternalSetLeastFreeBound.dfn : Semisentence ℒₛₑₜ 3 := f“n p k.
  k ∈ !isω ∧ !IsInternalSetFormula.dfn k n p ∧
    ∀ j ∈ k, ¬ !IsInternalSetFormula.dfn j n p”

instance IsInternalSetLeastFreeBound.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetLeastFreeBound via IsInternalSetLeastFreeBound.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetLeastFreeBound.dfn, IsInternalSetLeastFreeBound]⟩

instance IsInternalSetLeastFreeBound.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetLeastFreeBound :=
  IsInternalSetLeastFreeBound.defined.to_definable

theorem IsInternalSetLeastFreeBound.unique {n p k l : V}
    (hk : IsInternalSetLeastFreeBound n p k) (hl : IsInternalSetLeastFreeBound n p l) : k = l := by
  letI : IsOrdinal k := IsOrdinal.nat hk.1
  letI : IsOrdinal l := IsOrdinal.nat hl.1
  rcases IsOrdinal.mem_trichotomy k l with hkl | hEq | hlk
  · exact (hl.2.2 k hkl hk.2.1).elim
  · exact hEq
  · exact (hk.2.2 l hlk hl.2.1).elim

/-- Internal ordinal minimization supplies a unique least free bound for
every valid omega-free-name formula, including native nonstandard codes. -/
theorem IsInternalSetFormula.existsUnique_leastFreeBound {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃! k, IsInternalSetLeastFreeBound n p k := by
  obtain ⟨k, hk, hForm⟩ := hp.exists_finite_free_bound
  obtain ⟨a, _haOrd, ⟨haω, haForm⟩, hMin⟩ := exists_least_ordinal_of_exists
    (fun a ↦ a ∈ (ω : V) ∧ IsInternalSetFormula a n p) (by definability)
    ⟨k, IsOrdinal.nat hk, hk, hForm⟩
  have ha : IsInternalSetLeastFreeBound n p a := by
    refine ⟨haω, haForm, ?_⟩
    intro j hj hjForm
    have hjω := IsOrdinal.ω.transitive a haω j hj
    have haj := hMin j (IsOrdinal.nat hjω) ⟨hjω, hjForm⟩
    exact mem_irrefl j (haj j hj)
  exact ⟨a, ha, fun b hb ↦ hb.unique ha⟩

end LO.FirstOrder.SetTheory
