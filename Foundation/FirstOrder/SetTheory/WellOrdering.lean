module

public import Foundation.FirstOrder.SetTheory.Cardinal
public import Foundation.FirstOrder.SetTheory.ChoicePrinciples

@[expose] public section

namespace LO.FirstOrder.SetTheory

def IsWellOrderOn.dfn : Semisentence ℒₛₑₜ 2 := f“R X.
  (R ⊆ !prod.dfn X X ∧
    (∀ x ∈ X, !kpair.dfn x x ∉ R) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
      !kpair.dfn x y ∈ R → !kpair.dfn y z ∈ R → !kpair.dfn x z ∈ R) ∧
    (∀ x ∈ X, ∀ y ∈ X, !kpair.dfn x y ∈ R ∨ x = y ∨ !kpair.dfn y x ∈ R)) ∧
  ∀ A, A ⊆ X → !isNonempty A → ∃ m ∈ A, ∀ a ∈ A, a = m ∨ !kpair.dfn m a ∈ R”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance IsWellOrderOn.defined : ℒₛₑₜ-relation[V] IsWellOrderOn via IsWellOrderOn.dfn :=
  ⟨fun v ↦ by simp [IsWellOrderOn.dfn, IsWellOrderOn, IsStrictLinearOrderOn, IsLeastOf]⟩

instance IsWellOrderOn.definable : ℒₛₑₜ-relation[V] IsWellOrderOn := IsWellOrderOn.defined.to_definable

/-- A set is well-orderable when some set-coded strict relation well-orders it. -/
def IsWellOrderable (X : V) : Prop := ∃ R : V, IsWellOrderOn R X

def IsWellOrderable.dfn : Semisentence ℒₛₑₜ 1 := “X. ∃ R, !IsWellOrderOn.dfn R X”

instance IsWellOrderable.defined : ℒₛₑₜ-predicate[V] IsWellOrderable via IsWellOrderable.dfn :=
  ⟨fun v ↦ by simp [IsWellOrderable.dfn, IsWellOrderable]⟩

instance IsWellOrderable.definable : ℒₛₑₜ-predicate[V] IsWellOrderable := IsWellOrderable.defined.to_definable

/-- The well-ordering principle is a single sentence of the membership language. -/
def Axiom.wellOrdering : Sentence ℒₛₑₜ := “∀ X, !IsWellOrderable.dfn X”

def WellOrderingPrinciple : Theory ℒₛₑₜ := {Axiom.wellOrdering}
notation "𝗪𝗢" => WellOrderingPrinciple
abbrev ZermeloFraenkelWellOrdering : Theory ℒₛₑₜ := 𝗭𝗙 + 𝗪𝗢
notation "𝗭𝗙𝗪𝗢" => ZermeloFraenkelWellOrdering

instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗪𝗢 := inferInstance
instance : 𝗪𝗢 ⪯ 𝗭𝗙𝗪𝗢 := inferInstance

def HasWellOrdering (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] : Prop :=
  ∀ X : V, IsWellOrderable X

def HasChoice (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] : Prop :=
  ∀ H : V, (∀ A ∈ H, IsNonempty A) ∧
    (∀ A ∈ H, ∀ B ∈ H, (∃ x : V, x ∈ A ∧ x ∈ B) → A = B) →
    ∃ C : V, ∀ A ∈ H, ∃! x : V, x ∈ C ∧ x ∈ A

@[simp] lemma models_wellOrdering_iff : V ⊧ₘ Axiom.wellOrdering ↔ HasWellOrdering V := by
  simp [models_iff, Axiom.wellOrdering, HasWellOrdering]

@[simp] lemma models_choice_iff : V ⊧ₘ Axiom.choice ↔ HasChoice V := by
  simp [models_iff, Axiom.choice, HasChoice]

@[simp] lemma models_WO_iff : V ⊧ₘ* 𝗪𝗢 ↔ HasWellOrdering V := by simp [WellOrderingPrinciple]
@[simp] lemma models_AC_iff : V ⊧ₘ* 𝗔𝗖 ↔ HasChoice V := by simp [AxiomOfChoice]

lemma IsLeastOf.unique {R X A x y : V} (hR : IsStrictLinearOrderOn R X)
    (hAX : A ⊆ X) (hx : IsLeastOf R A x) (hy : IsLeastOf R A y) : x = y := by
  rcases hx.2 y hy.1 with heq | hxy
  · exact heq.symm
  rcases hy.2 x hx.1 with heq | hyx
  · exact heq
  · exact (hR.asymm (hAX x hx.1) (hAX y hy.1) hxy hyx).elim

/-- Well-order the union and take the least point of each member of the family. -/
lemma HasWellOrdering.hasChoice (hWO : HasWellOrdering V) : HasChoice V := by
  intro H hH
  rcases hWO (⋃ˢ H) with ⟨R, hR⟩
  let C : V := {x ∈ ⋃ˢ H ; ∃ A ∈ H, IsLeastOf R A x}
  refine ⟨C, ?_⟩
  intro A hA
  have hAS : A ⊆ ⋃ˢ H := fun x hx ↦ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
  rcases hR.2 A hAS (ne_empty_iff_isNonempty.mpr (hH.1 A hA)) with ⟨x, hx⟩
  refine ⟨x, ⟨mem_sep_iff.mpr ⟨hAS x hx.1, A, hA, hx⟩, hx.1⟩, ?_⟩
  intro y hy
  rcases (mem_sep_iff.mp hy.1).2 with ⟨B, hB, hyLeast⟩
  have hBA : B = A := hH.2 B hB A hA ⟨y, hyLeast.1, hy.2⟩
  exact IsLeastOf.unique hR.1 hAS (by simpa [hBA] using hyLeast) hx

private lemma taggedChoicePredicate_definable (C : V) :
    ℒₛₑₜ-predicate[V] (fun p ↦ p ∈ C ∧ kpair.π₂ p ∈ kpair.π₁ p) := by
  definability

/-- The set of nonempty subsets of a given set. -/
noncomputable def nonemptySubsets (X : V) : V := {A ∈ ℘ X ; IsNonempty A}

/-- AC in its disjoint-family formulation yields a single choice function
on all nonempty subsets of `X`, by replacing each subset with its tagged copy. -/
lemma HasChoice.exists_power_choiceFunction (hAC : HasChoice V) (X : V) :
    ∃ c ∈ X ^ nonemptySubsets X, ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A := by
  let H : V := nonemptySubsets X
  let T : V := {Z ∈ ℘ (H ×ˢ X) ; ∃ A ∈ H, Z = ({A} : V) ×ˢ A}
  have hTag : ∀ A ∈ H, ({A} : V) ×ˢ A ∈ T := by
    intro A hA
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr ?_, A, hA, rfl⟩
    intro p hp
    rcases mem_prod_iff.mp hp with ⟨B, hB, x, hx, rfl⟩
    have hBA := mem_singleton_iff.mp hB
    subst B
    exact kpair_mem_iff.mpr ⟨hA, mem_power_iff.mp (mem_sep_iff.mp hA).1 x hx⟩
  have hNonempty : ∀ Z ∈ T, IsNonempty Z := by
    intro Z hZ
    rcases (mem_sep_iff.mp hZ).2 with ⟨A, hA, rfl⟩
    rcases (mem_sep_iff.mp hA).2 with ⟨x, hx⟩
    exact ⟨⟨A, x⟩ₖ, kpair_mem_iff.mpr ⟨by simp, hx⟩⟩
  have hDisjoint : ∀ Z ∈ T, ∀ W ∈ T, (∃ p : V, p ∈ Z ∧ p ∈ W) → Z = W := by
    intro Z hZ W hW hp
    rcases (mem_sep_iff.mp hZ).2 with ⟨A, hA, rfl⟩
    rcases (mem_sep_iff.mp hW).2 with ⟨B, hB, rfl⟩
    rcases hp with ⟨p, hpA, hpB⟩
    rcases mem_prod_iff.mp hpA with ⟨a, ha, x, _hx, rfl⟩
    have haA := mem_singleton_iff.mp ha
    have haB := mem_singleton_iff.mp (kpair_mem_iff.mp hpB).1
    rw [← haA, ← haB]
  rcases hAC T ⟨hNonempty, hDisjoint⟩ with ⟨C, hC⟩
  let c : V := sep (H ×ˢ X) (fun p ↦ p ∈ C ∧ kpair.π₂ p ∈ kpair.π₁ p)
    (taggedChoicePredicate_definable C)
  have hPair : ∀ A x : V, ⟨A, x⟩ₖ ∈ c ↔ A ∈ H ∧ ⟨A, x⟩ₖ ∈ C ∧ x ∈ A := by
    intro A x
    simp only [c, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    constructor
    · rintro ⟨⟨hA, _hxX⟩, hpC, hxA⟩
      exact ⟨hA, hpC, hxA⟩
    · rintro ⟨hA, hpC, hxA⟩
      exact ⟨⟨hA, mem_power_iff.mp (mem_sep_iff.mp hA).1 x hxA⟩, hpC, hxA⟩
  have hc : c ∈ X ^ H := by
    apply mem_function.intro sep_subset
    intro A hA
    rcases hC _ (hTag A hA) with ⟨p, hp, hUnique⟩
    rcases mem_prod_iff.mp hp.2 with ⟨B, hB, x, hxA, rfl⟩
    have hBA := mem_singleton_iff.mp hB
    subst B
    refine ⟨x, (hPair A x).mpr ⟨hA, hp.1, hxA⟩, ?_⟩
    intro y hy
    rcases (hPair A y).mp hy with ⟨_, hBy, hyA⟩
    exact (kpair_inj (hUnique ⟨A, y⟩ₖ ⟨hBy, kpair_mem_iff.mpr ⟨by simp, hyA⟩⟩)).2
  refine ⟨c, hc, ?_⟩
  intro A hAX hAne
  have hA : A ∈ H := mem_sep_iff.mpr ⟨mem_power_iff.mpr hAX, hAne⟩
  rcases exists_of_mem_function hc A hA with ⟨x, _hx, hAx⟩
  rw [value_eq_of_kpair_mem hc hAx]
  exact ((hPair A x).mp hAx).2.2

/-- Pulling the membership order back along an injection into an ordinal
well-orders the domain. -/
lemma isWellOrderable_of_cardLE_ordinal {X α : V} (hα : IsOrdinal α) (h : X ≤# α) :
    IsWellOrderable X := by
  rcases h with ⟨e, he, heInj⟩
  let R : V := {p ∈ X ×ˢ X ; e ‘ (kpair.π₁ p) ∈ e ‘ (kpair.π₂ p)}
  have hR : ∀ x y : V, ⟨x, y⟩ₖ ∈ R ↔ x ∈ X ∧ y ∈ X ∧ e ‘ x ∈ e ‘ y := by
    intro x y
    simp [R, and_assoc]
  have hVal : ∀ x ∈ X, e ‘ x ∈ α :=
    fun x hx ↦ range_subset_of_mem_function he _ (value_mem_range he hx)
  have hInj : ∀ x ∈ X, ∀ y ∈ X, e ‘ x = e ‘ y → x = y := by
    intro x hx y hy heq
    rcases exists_of_mem_function he x hx with ⟨a, _ha, hxa⟩
    rcases exists_of_mem_function he y hy with ⟨b, _hb, hyb⟩
    have hab : a = b := (value_eq_of_kpair_mem he hxa).symm.trans (heq.trans (value_eq_of_kpair_mem he hyb))
    exact heInj x y a hxa (hab ▸ hyb)
  refine ⟨R, ⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro x _hx hxx
    exact mem_irrefl _ ((hR x x).mp hxx).2.2
  · intro x hx y _hy z hz hxy hyz
    exact (hR x z).mpr ⟨hx, hz,
      (hα.of_mem (hVal z hz)).transitive _ ((hR y z).mp hyz).2.2 _ ((hR x y).mp hxy).2.2⟩
  · intro x hx y hy
    rcases hα.trichotomy _ (hVal x hx) _ (hVal y hy) with hxy | heq | hyx
    · exact Or.inl ((hR x y).mpr ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inl (hInj x hx y hy heq))
    · exact Or.inr (Or.inr ((hR y x).mpr ⟨hy, hx, hyx⟩))
  · intro A hAX hAne
    let B : V := e “ A
    have hBα : B ⊆ α := image_subset_of_mem_function he
    have hBne : B ≠ ∅ := by
      rcases ne_empty_iff_isNonempty.mp hAne with ⟨x, hx⟩
      rcases exists_of_mem_function he x (hAX x hx) with ⟨y, _hy, hxy⟩
      have hyB : y ∈ B := mem_image_iff.mpr ⟨x, hx, hxy⟩
      intro hB0
      simp [hB0] at hyB
    letI : IsOrdinal α := hα
    rcases (IsOrdinal.wellOrderOn_memRelOn (α := α)).2 B hBα hBne with ⟨m, hm⟩
    rcases mem_image_iff.mp hm.1 with ⟨x, hx, hxm⟩
    have hxmVal := value_eq_of_kpair_mem he hxm
    refine ⟨x, hx, ?_⟩
    intro y hy
    rcases exists_of_mem_function he y (hAX y hy) with ⟨z, _hz, hyz⟩
    have hyzVal := value_eq_of_kpair_mem he hyz
    rcases hm.2 z (mem_image_iff.mpr ⟨y, hy, hyz⟩) with hzm | hmz
    · exact Or.inl (hInj y (hAX y hy) x (hAX x hx) (hyzVal.trans (hzm.trans hxmVal.symm)))
    · exact Or.inr ((hR x y).mpr ⟨hAX x hx, hAX y hy, by
        rw [hxmVal, hyzVal]
        exact (IsOrdinal.kpair_mem_memRelOn_iff.mp hmz).2.2⟩)

section TransfiniteChoice

variable [V ⊧ₘ* 𝗭𝗙]

/-- Select the next point from what has not yet appeared in the history. -/
noncomputable def choiceEnumerationStep (c X r : V) : V := c ‘ (X \ range r)

instance choiceEnumerationStep_definable (c X : V) :
    ℒₛₑₜ-function₁[V] (choiceEnumerationStep c X) := by
  unfold choiceEnumerationStep
  definability

noncomputable def choiceEnumerationHistory (c X α : V) : V :=
  IsOrdinal.recursionFunctionOrDefault (choiceEnumerationStep c X) α

noncomputable def choiceEnumerationValue (c X α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (choiceEnumerationStep c X) α

instance choiceEnumerationHistory_definable (c X : V) :
    ℒₛₑₜ-function₁[V] (choiceEnumerationHistory c X) :=
  IsOrdinal.recursionFunctionOrDefault_definable _ (by infer_instance)

instance choiceEnumerationValue_definable (c X : V) :
    ℒₛₑₜ-function₁[V] (choiceEnumerationValue c X) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _ (by infer_instance)

lemma choiceEnumerationHistory_spec {c X α : V} (hα : IsOrdinal α) :
    IsFunction (choiceEnumerationHistory c X α) ∧ domain (choiceEnumerationHistory c X α) = α ∧
      ∀ β ∈ α, ∀ y : V, ⟨β, y⟩ₖ ∈ choiceEnumerationHistory c X α ↔ y = choiceEnumerationValue c X β := by
  letI : IsOrdinal α := hα
  have h := IsOrdinal.recursionFunctionOrDefault_notDefaultBranch_on
    (choiceEnumerationStep c X) (by infer_instance) (IsOrdinal.toOrdinal α)
  refine ⟨h.1, h.2.1, ?_⟩
  intro β hβ y
  exact IsOrdinal.kpair_mem_recursionFunctionOrDefault_iff_eq_transfiniteRecursionValueFn_of_mem
    _ (by infer_instance) hα hβ

omit [V ⊧ₘ* 𝗭𝗙] in
lemma choiceEnumeration_fresh {c X α : V}
    (hChoice : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A)
    (hNot : ¬ X ⊆ range (choiceEnumerationHistory c X α)) :
    choiceEnumerationValue c X α ∈ X ∧
      choiceEnumerationValue c X α ∉ range (choiceEnumerationHistory c X α) := by
  have hNonempty : IsNonempty (X \ range (choiceEnumerationHistory c X α)) := by
    by_contra hEmpty
    apply hNot
    intro x hx
    by_contra hxNot
    exact hEmpty ⟨x, mem_sdiff_iff.mpr ⟨hx, hxNot⟩⟩
  exact mem_sdiff_iff.mp (hChoice _ (fun x hx ↦ (mem_sdiff_iff.mp hx).1) hNonempty)

lemma choiceEnumerationValue_injective_before {c X α : V} (hα : IsOrdinal α)
    (hChoice : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A)
    (hBefore : ∀ β ∈ α, ¬ X ⊆ range (choiceEnumerationHistory c X β)) :
    ∀ β ∈ α, ∀ γ ∈ α, choiceEnumerationValue c X β = choiceEnumerationValue c X γ → β = γ := by
  intro β hβ γ hγ heq
  letI : IsOrdinal β := hα.of_mem hβ
  letI : IsOrdinal γ := hα.of_mem hγ
  have hLess : ∀ δ ε : V, δ ∈ α → ε ∈ α → δ ∈ ε →
      choiceEnumerationValue c X δ = choiceEnumerationValue c X ε → False := by
    intro δ ε _hδ hε hδε hEq
    have hPair := ((choiceEnumerationHistory_spec (c := c) (X := X) (hα.of_mem hε)).2.2 δ hδε
      (choiceEnumerationValue c X δ)).mpr rfl
    have hMem := mem_range_of_kpair_mem hPair
    exact (choiceEnumeration_fresh hChoice (hBefore ε hε)).2 (hEq ▸ hMem)
  rcases IsOrdinal.mem_trichotomy (α := β) (β := γ) with hlt | he | hgt
  · exact (hLess β γ hβ hγ hlt heq).elim
  · exact he
  · exact (hLess γ β hγ hβ hgt heq.symm).elim

/-- Hartogs' ordinal bounds the recursion: choosing fresh points at every
earlier stage would inject that ordinal into `X`, contradicting Burali--Forti. -/
lemma choiceEnumeration_exhausts {c X : V}
    (hChoice : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A) :
    ∃ α ∈ hartogs X, X ⊆ range (choiceEnumerationHistory c X α) := by
  classical
  by_contra hNo
  have hBefore : ∀ α ∈ hartogs X, ¬ X ⊆ range (choiceEnumerationHistory c X α) :=
    fun α hα hSub ↦ hNo ⟨α, hα, hSub⟩
  rcases graph_exists_mem_function_of_definableFunction (hartogs X) X (choiceEnumerationValue c X)
      (by infer_instance) (fun α hα ↦ (choiceEnumeration_fresh hChoice (hBefore α hα)).1) with
    ⟨f, hf, hGraph⟩
  apply hartogs_not_cardLE X
  refine ⟨f, hf, ?_⟩
  intro α β y hαy hβy
  have hα := (mem_of_mem_functions hf hαy).1
  have hβ := (mem_of_mem_functions hf hβy).1
  exact choiceEnumerationValue_injective_before (hartogs_isOrdinal X) hChoice hBefore α hα β hβ
    (((hGraph α hα y).1 hαy).symm.trans ((hGraph β hβ y).1 hβy))

/-- At the first exhausted stage the history is a bijection from an ordinal
onto `X`. The construction also handles the empty set, with stage zero. -/
lemma exists_ordinal_bijection_of_power_choiceFunction {c X : V}
    (hChoice : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A) :
    ∃ α : V, IsOrdinal α ∧ ∃ f : V, Bijective f α X := by
  rcases choiceEnumeration_exhausts hChoice with ⟨θ, hθ, hExhaust⟩
  let P : V → Prop := fun α ↦ X ⊆ range (choiceEnumerationHistory c X α)
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  rcases exists_least_ordinal_of_exists P hP
      ⟨θ, (hartogs_isOrdinal X).of_mem hθ, hExhaust⟩ with ⟨α, hα, hEx, hLeast⟩
  have hBefore : ∀ β ∈ α, ¬ X ⊆ range (choiceEnumerationHistory c X β) := by
    intro β hβ hβEx
    exact mem_irrefl β (hLeast β (hα.of_mem hβ) hβEx β hβ)
  let f := choiceEnumerationHistory c X α
  have hSpec := choiceEnumerationHistory_spec (c := c) (X := X) hα
  have hDom : domain f = α := hSpec.2.1
  letI : IsFunction f := hSpec.1
  have hRange : range f = X := by
    apply subset_antisymm
    · intro y hy
      rcases mem_range_iff.mp hy with ⟨β, hβy⟩
      have hβ : β ∈ α := by simpa [hDom] using mem_domain_of_kpair_mem hβy
      rw [(hSpec.2.2 β hβ y).mp hβy]
      exact (choiceEnumeration_fresh hChoice (hBefore β hβ)).1
    · exact hEx
  have hf : f ∈ X ^ α := by simpa [hRange, hDom] using IsFunction.mem_function f
  refine ⟨α, hα, f, hf, ?_, hRange⟩
  intro β γ y hβy hγy
  have hβ := (mem_of_mem_functions hf hβy).1
  have hγ := (mem_of_mem_functions hf hγy).1
  exact choiceEnumerationValue_injective_before hα hChoice hBefore β hβ γ hγ
    (((hSpec.2.2 β hβ y).mp hβy).symm.trans ((hSpec.2.2 γ hγ y).mp hγy))

lemma HasChoice.hasWellOrdering (hAC : HasChoice V) : HasWellOrdering V := by
  intro X
  rcases hAC.exists_power_choiceFunction X with ⟨c, _hcFunction, hc⟩
  rcases exists_ordinal_bijection_of_power_choiceFunction hc with ⟨α, hα, f, hf⟩
  exact isWellOrderable_of_cardLE_ordinal hα ⟨inverse f, hf.symm.mem_function, hf.symm.injective⟩

/-- The well-ordering theorem: over ZF, AC is equivalent to every set admitting
a well-ordering. Both directions are internal to the model. -/
theorem hasChoice_iff_hasWellOrdering : HasChoice V ↔ HasWellOrdering V :=
  ⟨HasChoice.hasWellOrdering, HasWellOrdering.hasChoice⟩

theorem models_choice_iff_wellOrdering : V ⊧ₘ Axiom.choice ↔ V ⊧ₘ Axiom.wellOrdering := by
  rw [models_choice_iff, models_wellOrdering_iff]
  exact hasChoice_iff_hasWellOrdering

lemma wellOrderable_of_choice [V ⊧ₘ* 𝗔𝗖] (X : V) : IsWellOrderable X :=
  ((models_AC_iff.mp inferInstance).hasWellOrdering) X

end TransfiniteChoice

theorem models_zfc_iff_zfwo : V ⊧ₘ* 𝗭𝗙𝗖 ↔ V ⊧ₘ* 𝗭𝗙𝗪𝗢 := by
  simp only [ZermeloFraenkelChoice, ZermeloFraenkelWellOrdering, ModelsTheory.add_iff,
    models_AC_iff, models_WO_iff]
  constructor
  · rintro ⟨hZF, hAC⟩
    letI : V ⊧ₘ* 𝗭𝗙 := hZF
    exact ⟨hZF, hAC.hasWellOrdering⟩
  · rintro ⟨hZF, hWO⟩
    exact ⟨hZF, hWO.hasChoice⟩

end LO.FirstOrder.SetTheory
