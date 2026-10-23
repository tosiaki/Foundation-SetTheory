module

public import Foundation.FirstOrder.SetTheory.InternalLanguage
public import Foundation.FirstOrder.SetTheory.SetSyntaxQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The set language has an empty set of function symbols at every arity. -/
noncomputable def internalSetFunctionFamily : V := (ω : V) ×ˢ ({∅} : V)

instance internalSetFunctionFamily.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFunctionFamily (V := V)) := by
  unfold internalSetFunctionFamily
  definability

/-- The only relation-symbol codes are equality `0` and membership `1`,
both of arity `2`. The codomain bound `{∅,2}` keeps this a Z construction. -/
noncomputable def internalSetRelationFamily : V :=
  {p ∈ (ω : V) ×ˢ doubleton (∅ : V) (2 : V);
    (kpair.π₁ p = 2 ∧ kpair.π₂ p = 2) ∨
    (kpair.π₁ p ≠ 2 ∧ kpair.π₂ p = ∅)}

instance internalSetRelationFamily.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetRelationFamily (V := V)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun R ↦ ∀ p,
      p ∈ R ↔ p ∈ (ω : V) ×ˢ doubleton (∅ : V) (2 : V) ∧
        ((kpair.π₁ p = 2 ∧ kpair.π₂ p = 2) ∨
        (kpair.π₁ p ≠ 2 ∧ kpair.π₂ p = ∅))) := by definability
  apply Language.Definable.of_iff hd
  intro v
  change v 0 = internalSetRelationFamily ↔ _
  simp only [mem_ext_iff, internalSetRelationFamily, mem_sep_iff]

/-- Native membership-language data, using the same symbol tags as
`SetSyntaxQuotation.setRelCode`. -/
noncomputable def internalSetLanguage : V :=
  ⟨internalSetFunctionFamily, internalSetRelationFamily⟩ₖ

instance internalSetLanguage.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetLanguage (V := V)) := by
  unfold internalSetLanguage
  definability

theorem internalSetFunctionFamily_mem_function :
    internalSetFunctionFamily (V := V) ∈ ({∅} : V) ^ (ω : V) := by
  apply mem_function.intro (fun _ h ↦ h)
  intro n hn
  refine ⟨∅, by simp [hn], ?_⟩
  intro y hy
  exact mem_singleton_iff.mp (kpair_mem_iff.mp hy).2

@[simp] theorem internalSetFunctionFamily_value {n : V} (hn : n ∈ (ω : V)) :
    internalSetFunctionFamily ‘ n = ∅ :=
  value_eq_of_kpair_mem internalSetFunctionFamily_mem_function
    (by simp [internalSetFunctionFamily, hn])

@[simp] theorem kpair_mem_internalSetRelationFamily {n y : V} :
    ⟨n, y⟩ₖ ∈ internalSetRelationFamily (V := V) ↔ n ∈ (ω : V) ∧
      ((n = 2 ∧ y = 2) ∨ (n ≠ 2 ∧ y = ∅)) := by
  simp only [internalSetRelationFamily, mem_sep_iff, kpair_mem_iff,
    mem_doubleton_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨hn, h⟩
    exact ⟨⟨hn, by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp⟩, h⟩

theorem internalSetRelationFamily_mem_function :
    internalSetRelationFamily (V := V) ∈ doubleton (∅ : V) (2 : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro n hn
  by_cases h : n = 2
  · subst n
    refine ⟨2, by simp, ?_⟩
    intro y hy
    exact ((kpair_mem_internalSetRelationFamily.mp hy).2.resolve_right (by simp)).2
  · refine ⟨∅, by simp [hn, h], ?_⟩
    intro y hy
    exact ((kpair_mem_internalSetRelationFamily.mp hy).2.resolve_left
      (fun hh ↦ h hh.1)).2

@[simp] theorem internalSetRelationFamily_value_two :
    internalSetRelationFamily ‘ (2 : V) = 2 :=
  value_eq_of_kpair_mem internalSetRelationFamily_mem_function (by simp)

theorem internalSetRelationFamily_value_of_ne {n : V} (hn : n ∈ (ω : V)) (h : n ≠ 2) :
    internalSetRelationFamily ‘ n = ∅ :=
  value_eq_of_kpair_mem internalSetRelationFamily_mem_function (by simp [hn, h])

theorem internalSetLanguage_isInternalLanguage :
    IsInternalLanguage (internalSetLanguage (V := V)) := by
  simpa only [IsInternalLanguage, internalSetLanguage, kpair.π₁_kpair, kpair.π₂_kpair] using
    ⟨True.intro, IsFunction.of_mem internalSetFunctionFamily_mem_function,
      domain_eq_of_mem_function internalSetFunctionFamily_mem_function,
      IsFunction.of_mem internalSetRelationFamily_mem_function,
      domain_eq_of_mem_function internalSetRelationFamily_mem_function⟩

@[simp] theorem internalFunctionSymbols_internalSetLanguage :
    internalFunctionSymbols (internalSetLanguage (V := V)) = ∅ := by
  apply subset_empty_iff_eq_empty.mp
  intro p hp
  obtain ⟨hpProd, hpSym⟩ := mem_sep_iff.mp hp
  obtain ⟨n, hn, s, _hs, rfl⟩ := mem_prod_iff.mp hpProd
  have : s ∈ internalSetFunctionFamily ‘ n := by
    simpa only [internalSetLanguage, kpair.π₁_kpair, kpair.π₂_kpair] using hpSym
  rw [internalSetFunctionFamily_value hn] at this
  exact False.elim (not_mem_empty this)

@[simp] theorem internalRelationSymbols_internalSetLanguage :
    internalRelationSymbols (internalSetLanguage (V := V)) =
      doubleton (⟨(2 : V), (0 : V)⟩ₖ) (⟨(2 : V), (1 : V)⟩ₖ) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpProd, hpSym⟩ := mem_sep_iff.mp hp
    obtain ⟨n, hn, s, _hs, rfl⟩ := mem_prod_iff.mp hpProd
    have hs : s ∈ internalSetRelationFamily ‘ n := by
      simpa only [internalSetLanguage, kpair.π₁_kpair, kpair.π₂_kpair] using hpSym
    by_cases h : n = 2
    · subst n
      rw [internalSetRelationFamily_value_two, mem_two_iff] at hs
      rcases hs with rfl | rfl <;> simp
    · rw [internalSetRelationFamily_value_of_ne hn h] at hs
      exact False.elim (not_mem_empty hs)
  · intro hp
    have hTwoRange : (2 : V) ∈ range (internalSetRelationFamily (V := V)) := by
      simpa only [internalSetRelationFamily_value_two] using
        value_mem_range internalSetRelationFamily_mem_function (two_mem_ω (V := V))
    rcases mem_doubleton_iff.mp hp with rfl | rfl <;>
      apply mem_sep_iff.mpr <;> constructor
    · exact kpair_mem_iff.mpr ⟨two_mem_ω,
        mem_sUnion_iff.mpr ⟨2, by simpa [internalSetLanguage] using hTwoRange, by simp⟩⟩
    · simp [internalSetLanguage]
    · exact kpair_mem_iff.mpr ⟨two_mem_ω,
        mem_sUnion_iff.mpr ⟨2, by simpa [internalSetLanguage] using hTwoRange, by simp⟩⟩
    · simp [internalSetLanguage]

/-- Equality on native two-tuples of elements of `A`. -/
noncomputable def internalSetEquality (A : V) : V :=
  {v ∈ A ^ (2 : V); v ‘ (0 : V) = v ‘ (1 : V)}

/-- Inherited membership on native two-tuples of elements of `A`. -/
noncomputable def internalSetMembership (A : V) : V :=
  {v ∈ A ^ (2 : V); v ‘ (0 : V) ∈ v ‘ (1 : V)}

instance internalSetEquality.definable : ℒₛₑₜ-function₁[V] internalSetEquality := by
  have hd : ℒₛₑₜ-relation[V] (fun R A ↦ ∀ v,
      v ∈ R ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) = v ‘ (1 : V)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalSetEquality (v 1) ↔ _
  simp only [mem_ext_iff, internalSetEquality, mem_sep_iff]

instance internalSetMembership.definable : ℒₛₑₜ-function₁[V] internalSetMembership := by
  have hd : ℒₛₑₜ-relation[V] (fun R A ↦ ∀ v,
      v ∈ R ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) ∈ v ‘ (1 : V)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalSetMembership (v 1) ↔ _
  simp only [mem_ext_iff, internalSetMembership, mem_sep_iff]

@[simp] theorem mem_internalSetEquality {A v : V} :
    v ∈ internalSetEquality A ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) = v ‘ (1 : V) := mem_sep_iff

@[simp] theorem mem_internalSetMembership {A v : V} :
    v ∈ internalSetMembership A ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) ∈ v ‘ (1 : V) := mem_sep_iff

/-- A finite interpretation graph, indexed by arity-tagged relation codes. -/
noncomputable def internalSetRelationInterpretation (A : V) : V :=
  insert ⟨⟨(2 : V), (0 : V)⟩ₖ, internalSetEquality A⟩ₖ
    {⟨⟨(2 : V), (1 : V)⟩ₖ, internalSetMembership A⟩ₖ}

instance internalSetRelationInterpretation.definable :
    ℒₛₑₜ-function₁[V] internalSetRelationInterpretation := by
  unfold internalSetRelationInterpretation
  definability

instance internalSetRelationInterpretation_isFunction (A : V) :
    IsFunction (internalSetRelationInterpretation A) := by
  apply IsFunction.insert
  simp [mem_domain_iff, kpair_iff]

@[simp] theorem domain_internalSetRelationInterpretation (A : V) :
    domain (internalSetRelationInterpretation A) =
      doubleton (⟨(2 : V), (0 : V)⟩ₖ) (⟨(2 : V), (1 : V)⟩ₖ) := by
  ext p
  simp [internalSetRelationInterpretation, mem_domain_iff, kpair_iff]

@[simp] theorem internalSetRelationInterpretation_eq (A : V) :
    (internalSetRelationInterpretation A) ‘ (⟨(2 : V), (0 : V)⟩ₖ) = internalSetEquality A := by
  apply (IsFunction.value_eq_iff_kpair_mem (by simp)).mpr
  simp [internalSetRelationInterpretation]

@[simp] theorem internalSetRelationInterpretation_mem (A : V) :
    (internalSetRelationInterpretation A) ‘ (⟨(2 : V), (1 : V)⟩ₖ) = internalSetMembership A := by
  apply (IsFunction.value_eq_iff_kpair_mem (by simp)).mpr
  simp [internalSetRelationInterpretation]

/-- The native membership structure on `A`: empty function interpretation,
and equality/membership relations inherited from the ambient universe. -/
noncomputable def internalSetStructure (A : V) : V :=
  ⟨A, ⟨(∅ : V), internalSetRelationInterpretation A⟩ₖ⟩ₖ

instance internalSetStructure.definable : ℒₛₑₜ-function₁[V] internalSetStructure := by
  unfold internalSetStructure
  definability

@[simp] theorem internalSetStructure_carrier (A : V) :
    kpair.π₁ (internalSetStructure A) = A := by simp [internalSetStructure]

theorem internalSetStructure_isInternalStructure {A : V} (hA : IsNonempty A) :
    IsInternalStructure internalSetLanguage (internalSetStructure A) := by
  simp only [IsInternalStructure, internalSetStructure, kpair.π₁_kpair, kpair.π₂_kpair,
    internalFunctionSymbols_internalSetLanguage, internalRelationSymbols_internalSetLanguage,
    domain_empty, domain_internalSetRelationInterpretation]
  refine ⟨internalSetLanguage_isInternalLanguage, True.intro, hA, inferInstance, True.intro,
    ?_, inferInstance, True.intro, ?_⟩
  · intro p hp
    exact False.elim (not_mem_empty hp)
  · intro p hp
    rcases mem_doubleton_iff.mp hp with rfl | rfl
    · simpa only [kpair.π₁_kpair, internalSetRelationInterpretation_eq] using
        (sep_subset : internalSetEquality A ⊆ A ^ (2 : V))
    · simpa only [kpair.π₁_kpair, internalSetRelationInterpretation_mem] using
        (sep_subset : internalSetMembership A ⊆ A ^ (2 : V))

/-- Quoted external equality and membership symbols are present in the
native language at exactly their external arity. -/
theorem setRelCode_mem_internalSetLanguage {k : ℕ} (r : (ℒₛₑₜ).Rel k) :
    ⟨(k : V), SetSyntaxQuotation.setRelCode k r⟩ₖ ∈
      internalRelationSymbols (internalSetLanguage (V := V)) := by
  cases r <;> simp [SetSyntaxQuotation.setRelCode]

end LO.FirstOrder.SetTheory
