module

public import Foundation.FirstOrder.SetTheory.OrdinalDefinableFrom
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Ordinal Definable Sets over a Parameter Set and Its Elements (`OD(A)`)

We formalize the class `OD(A)` of sets ordinal-definable from a set `A` together with
finitely many elements (or an internal finite sequence of elements) of `A`, in pure ambient `ZF`:
1. For each ordinal `γ`, let
   `cumulativeStagesWithElements A γ = {V_β | β ∈ γ} ∪ {A} ∪ A`,
   and let `odOverStage A γ = godelClosure (cumulativeStagesWithElements A γ)`.
2. Every element of `odOverStage A γ` is supported by an internally finite subset `F ⊆ A`,
   equivalently by an internal finite sequence `s ∈ internalFiniteAssignments A` (`s ∈ A^n`, `n ∈ ω`):
   `X ∈ odOverStage A γ ↔ ∃ s ∈ internalFiniteAssignments A, X ∈ odFromStage ⟨A, s⟩ₖ γ`
   (`mem_odOverStage_iff_exists_internalFiniteAssignment`,
   `mem_odOverStage_iff_exists_finite_subset`).
3. Consequently, `IsOrdinalDefinableOver A X ↔ ∃ s ∈ internalFiniteAssignments A, IsOrdinalDefinableFrom ⟨A, s⟩ₖ X`
   (`isOrdinalDefinableOver_iff_exists_odFrom_kpair`), giving an exact equivalence with external
   first-order definability from ordinals, `A`, and a finite sequence `s ∈ internalFiniteAssignments A`
   (`isOrdinalDefinableOver_iff_externallyOrdinalDefinableOver`).
4. Because `A` need not be well-orderable in ambient `ZF`, `OD(A)` does not in general carry a
   definable well-ordering; instead, every `X ∈ OD(A)` is pinned down via the canonical ordinal
   index inside `OD_{⟨A, s⟩ₖ}` for its supporting finite sequence `s`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Generator Sets `{V_β | β ∈ γ} ∪ {A} ∪ A` and Gödel-Closure Stages `odOverStage A γ` -/

/-- The generator set `{V_β | β ∈ γ} ∪ {A} ∪ A` consisting of all cumulative stages strictly
below `γ`, the set `A` itself, and every element of `A`. -/
noncomputable def cumulativeStagesWithElements (A γ : V) : V :=
  cumulativeStagesWithParam A γ ∪ A

instance cumulativeStagesWithElements.definable (A : V) :
    ℒₛₑₜ-function₁[V] (cumulativeStagesWithElements A) := by
  unfold cumulativeStagesWithElements
  definability

theorem mem_cumulativeStagesWithElements {A γ Y : V} :
    Y ∈ cumulativeStagesWithElements A γ ↔
      (∃ β ∈ γ, Y = cumulativeHierarchy β) ∨ Y = A ∨ Y ∈ A := by
  simp only [cumulativeStagesWithElements, mem_union_iff, mem_cumulativeStagesWithParam]
  constructor
  · rintro ((rfl | h) | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | rfl | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h

theorem cumulativeStagesWithParam_subset_withElements (A γ : V) :
    cumulativeStagesWithParam A γ ⊆ cumulativeStagesWithElements A γ :=
  subset_union_left _ _

theorem self_subset_cumulativeStagesWithElements (A γ : V) :
    A ⊆ cumulativeStagesWithElements A γ :=
  subset_union_right _ _

theorem self_mem_cumulativeStagesWithElements (A γ : V) :
    A ∈ cumulativeStagesWithElements A γ :=
  cumulativeStagesWithParam_subset_withElements A γ _ (self_mem_cumulativeStagesWithParam A γ)

theorem cumulativeStagesWithElements_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    cumulativeStagesWithElements A α ⊆ cumulativeStagesWithElements A β := by
  intro Y hY
  rcases mem_union_iff.mp hY with hParam | hMem
  · exact mem_union_iff.mpr (Or.inl (cumulativeStagesWithParam_mono A hαβ _ hParam))
  · exact mem_union_iff.mpr (Or.inr hMem)

/-- The `γ`-th Gödel-closure stage `godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)`. -/
noncomputable def odOverStage (A γ : V) : V :=
  godelClosure (cumulativeStagesWithElements A γ)

instance odOverStage.definable (A : V) : ℒₛₑₜ-function₁[V] (odOverStage A) := by
  unfold odOverStage
  definability

theorem odOverStage_closed (A γ : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ odOverStage A γ) :=
  godelClosure_closed (cumulativeStagesWithElements A γ)

theorem odOverStage_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    odOverStage A α ⊆ odOverStage A β :=
  godelClosure_mono (cumulativeStagesWithElements_mono A hαβ)

theorem odFromStage_subset_odOverStage (A γ : V) :
    odFromStage A γ ⊆ odOverStage A γ :=
  godelClosure_mono (cumulativeStagesWithParam_subset_withElements A γ)

theorem odStage_subset_odOverStage (A γ : V) :
    odStage γ ⊆ odOverStage A γ :=
  subset_trans (odStage_subset_odFromStage A γ) (odFromStage_subset_odOverStage A γ)

theorem self_mem_odOverStage (A γ : V) : A ∈ odOverStage A γ :=
  subset_godelClosure _ _ (self_mem_cumulativeStagesWithElements A γ)

theorem mem_odOverStage_of_mem {A a : V} (ha : a ∈ A) (γ : V) : a ∈ odOverStage A γ :=
  subset_godelClosure _ _ (self_subset_cumulativeStagesWithElements A γ a ha)

theorem self_subset_odOverStage (A γ : V) : A ⊆ odOverStage A γ :=
  fun _ ha ↦ mem_odOverStage_of_mem ha γ

theorem empty_mem_odOverStage (A γ : V) : (∅ : V) ∈ odOverStage A γ :=
  (odOverStage_closed A γ).empty_of_nonempty ⟨A, self_mem_odOverStage A γ⟩

theorem cumulativeHierarchy_mem_odOverStage (A : V) {β γ : V} (hβγ : β ∈ γ) :
    cumulativeHierarchy β ∈ odOverStage A γ :=
  odFromStage_subset_odOverStage A γ _ (cumulativeHierarchy_mem_odFromStage A hβγ)

theorem ordinal_mem_odOverStage (A : V) {β γ : V} (hβ : IsOrdinal β) (hβγ : β ∈ γ) :
    β ∈ odOverStage A γ :=
  odFromStage_subset_odOverStage A γ _ (ordinal_mem_odFromStage A hβ hβγ)

/-- Every internal finite sequence of elements of `A` (`s ∈ A^n`, `n ∈ ω`) belongs to
`odOverStage A γ` for every `γ`. -/
theorem internalFiniteAssignment_mem_odOverStage {A s : V}
    (hs : s ∈ internalFiniteAssignments A) (γ : V) :
    s ∈ odOverStage A γ :=
  (odOverStage_closed A γ).assignment_mem (empty_mem_odOverStage A γ)
    (mem_internalFiniteAssignments_iff.mp hs) (self_subset_odOverStage A γ)

/-- For any internal finite sequence `s ∈ internalFiniteAssignments A`, the entire stage
`odFromStage ⟨A, s⟩ₖ γ` is contained in `odOverStage A γ`. -/
theorem odFromStage_kpair_subset_odOverStage {A s : V}
    (hs : s ∈ internalFiniteAssignments A) (γ : V) :
    odFromStage ⟨A, s⟩ₖ γ ⊆ odOverStage A γ := by
  apply godelClosure_minimal _ (odOverStage_closed A γ)
  intro Y hY
  rcases mem_cumulativeStagesWithParam.mp hY with rfl | ⟨β, hβγ, rfl⟩
  · exact (odOverStage_closed A γ).kpair (self_mem_odOverStage A γ)
      (internalFiniteAssignment_mem_odOverStage hs γ)
  · exact cumulativeHierarchy_mem_odOverStage A hβγ

/-! ### Extracting Coordinates and Finite Sequences Inside `odFromStage ⟨A, s⟩ₖ γ` -/

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem domain_singleton_kpair (a b : V) :
    domain ({(⟨a, b⟩ₖ : V)} : V) = ({a} : V) := by
  apply mem_ext; intro x
  simp only [mem_domain_iff, mem_singleton_iff, kpair_iff]
  constructor
  · rintro ⟨y, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨b, rfl, rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem inverse_singleton_kpair (a b : V) :
    inverse ({(⟨a, b⟩ₖ : V)} : V) = ({(⟨b, a⟩ₖ : V)} : V) := by
  apply mem_ext; intro p
  simp only [mem_inverse_iff, mem_singleton_iff, kpair_iff]
  constructor
  · rintro ⟨x, y, ⟨rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨a, b, ⟨rfl, rfl⟩, rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Any Gödel-closed set containing a Kuratowski pair `⟨a, b⟩ₖ` contains both `a` and `b`. -/
theorem IsClosedUnderGodelOperations.kpair_fst {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {a b : V} (hp : U ⟨a, b⟩ₖ) : U a := by
  have hDom : U ({a} : V) := by
    rw [← domain_singleton_kpair a b]
    exact hU.domain (hU.singleton hp)
  have hUn : ⋃ˢ ({a} : V) = a := by
    apply mem_ext; intro z; simp
  exact hUn ▸ hU.sUnion hDom

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsClosedUnderGodelOperations.kpair_snd {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {a b : V} (hp : U ⟨a, b⟩ₖ) : U b := by
  have hInv : U ({(⟨b, a⟩ₖ : V)} : V) := by
    rw [← inverse_singleton_kpair a b]
    exact hU.inverse (hU.singleton hp)
  have hDom : U ({b} : V) := by
    rw [← domain_singleton_kpair b a]
    exact hU.domain hInv
  have hUn : ⋃ˢ ({b} : V) = b := by
    apply mem_ext; intro z; simp
  exact hUn ▸ hU.sUnion hDom

theorem odFromStage_kpair_contains_fst (A s γ : V) : A ∈ odFromStage ⟨A, s⟩ₖ γ :=
  (odFromStage_closed ⟨A, s⟩ₖ γ).kpair_fst (self_mem_odFromStage ⟨A, s⟩ₖ γ)

theorem odFromStage_kpair_contains_snd (A s γ : V) : s ∈ odFromStage ⟨A, s⟩ₖ γ :=
  (odFromStage_closed ⟨A, s⟩ₖ γ).kpair_snd (self_mem_odFromStage ⟨A, s⟩ₖ γ)

/-- Every value `a ∈ range s` of an internal finite sequence `s ∈ internalFiniteAssignments A`
belongs to `odFromStage ⟨A, s⟩ₖ γ`. -/
theorem range_subset_odFromStage_kpair {A s : V}
    (hs : s ∈ internalFiniteAssignments A) (γ : V) :
    range s ⊆ odFromStage ⟨A, s⟩ₖ γ := by
  have hAssign := mem_internalFiniteAssignments_iff.mp hs
  have hClosed := odFromStage_closed ⟨A, s⟩ₖ γ
  have hEmpty : (∅ : V) ∈ odFromStage ⟨A, s⟩ₖ γ :=
    hClosed.empty_of_nonempty ⟨⟨A, s⟩ₖ, self_mem_odFromStage ⟨A, s⟩ₖ γ⟩
  have hsMem : s ∈ odFromStage ⟨A, s⟩ₖ γ := odFromStage_kpair_contains_snd A s γ
  have hRanMem : range s ∈ odFromStage ⟨A, s⟩ₖ γ := by
    rw [← domain_inverse s]
    exact hClosed.domain (hClosed.inverse hsMem)
  intro a ha
  obtain ⟨i, hia⟩ := mem_range_iff.mp ha
  have hiDom : i ∈ domain s := mem_domain_of_kpair_mem hia
  have hiω : i ∈ (ω : V) := IsOrdinal.ω.transitive _ hAssign.1 _ hiDom
  have hiMem : i ∈ odFromStage ⟨A, s⟩ₖ γ := hClosed.naturals_subset hEmpty i hiω
  have hInter : s ∩ (({i} : V) ×ˢ range s) ∈ odFromStage ⟨A, s⟩ₖ γ :=
    hClosed.inter hsMem (hClosed.prod (hClosed.singleton hiMem) hRanMem)
  have hInterEq : s ∩ (({i} : V) ×ˢ range s) = ({(⟨i, a⟩ₖ : V)} : V) := by
    apply mem_ext; intro p
    simp only [mem_inter_iff, mem_prod_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hp, x, rfl, y, _, rfl⟩
      have hya : y = a := by
        have h1 := value_eq_of_kpair_mem hAssign.2 hp
        have h2 := value_eq_of_kpair_mem hAssign.2 hia
        exact h1.symm.trans h2
      rw [hya]
    · rintro rfl
      exact ⟨hia, i, rfl, a, ha, rfl⟩
  rw [hInterEq] at hInter
  have hDom : ({a} : V) ∈ odFromStage ⟨A, s⟩ₖ γ := by
    rw [← domain_singleton_kpair a i, ← inverse_singleton_kpair i a]
    exact hClosed.domain (hClosed.inverse hInter)
  have hUn : ⋃ˢ ({a} : V) = a := by
    apply mem_ext; intro z; simp
  exact hUn ▸ hClosed.sUnion hDom

/-! ### Finite-Subset and Finite-Sequence Support of `odOverStage A γ` -/

/-- Every internally finite subset `F ⊆ A` is the range of an internal finite sequence
`s ∈ internalFiniteAssignments A`. -/
theorem exists_internalFiniteAssignment_range_eq {A F : V} (hFA : F ⊆ A) (hFin : IsFinite F) :
    ∃ s ∈ internalFiniteAssignments A, range s = F := by
  obtain ⟨n, hn, hFn⟩ := hFin
  obtain ⟨s, hsBij⟩ := CardEQ.exists_bijective (And.intro hFn.2 hFn.1)
  have hsAssign : IsInternalAssignment A n s :=
    ⟨hn, mem_function_of_mem_function_of_subset hsBij.mem_function hFA⟩
  exact ⟨s, hsAssign.mem_internalFiniteAssignments, hsBij.range_eq⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem empty_mem_internalFiniteAssignments (A : V) :
    (∅ : V) ∈ internalFiniteAssignments A := by
  apply IsInternalAssignment.mem_internalFiniteAssignments (n := (0 : V))
  refine ⟨zero_mem_ω, ?_⟩
  apply mem_function.intro
  · exact empty_subset _
  · intro x hx
    exact (not_mem_empty hx).elim

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem singleton_assignment_mem_internalFiniteAssignments {A a : V} (ha : a ∈ A) :
    ({(⟨(0 : V), a⟩ₖ : V)} : V) ∈ internalFiniteAssignments A := by
  apply IsInternalAssignment.mem_internalFiniteAssignments (n := (1 : V))
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply mem_function.intro
  · intro p hp
    rw [mem_singleton_iff.mp hp]
    exact kpair_mem_iff.mpr ⟨by simp [one_def], ha⟩
  · intro x hx
    have hx0 : x = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hx
    subst hx0
    refine ExistsUnique.intro a (mem_singleton_iff.mpr rfl) ?_
    intro y hy
    exact (kpair_inj (mem_singleton_iff.mp hy)).2

private noncomputable def odFromPairStage (A γ s : V) : V :=
  odFromStage ⟨A, s⟩ₖ γ

private instance odFromPairStage.definable (A γ : V) :
    ℒₛₑₜ-function₁[V] (odFromPairStage A γ) := by
  unfold odFromPairStage odFromStage cumulativeStagesWithParam
  definability

/-- **Finite-sequence support of `odOverStage A γ`**: a set belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` if and only if it belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {⟨A, s⟩ₖ})` for some internal finite sequence
`s ∈ internalFiniteAssignments A`. -/
theorem mem_odOverStage_iff_exists_internalFiniteAssignment {A γ X : V} :
    X ∈ odOverStage A γ ↔
      ∃ s ∈ internalFiniteAssignments A, X ∈ odFromStage ⟨A, s⟩ₖ γ := by
  constructor
  · intro hX
    let U : V → Prop := fun z ↦
      ∃ s ∈ internalFiniteAssignments A, z ∈ odFromStage ⟨A, s⟩ₖ γ
    have hUDef : ℒₛₑₜ-predicate[V] U := by
      change ℒₛₑₜ-predicate[V] (fun z ↦ ∃ s ∈ internalFiniteAssignments A, z ∈ odFromPairStage A γ s)
      definability
    have hSubStage {s₁ s₂ : V} (hs₁ : s₁ ∈ internalFiniteAssignments A)
        (hs₂ : s₂ ∈ internalFiniteAssignments A) (hRan : range s₁ ⊆ range s₂) :
        odFromStage ⟨A, s₁⟩ₖ γ ⊆ odFromStage ⟨A, s₂⟩ₖ γ := by
      apply godelClosure_minimal _ (odFromStage_closed ⟨A, s₂⟩ₖ γ)
      intro Y hY
      rcases mem_cumulativeStagesWithParam.mp hY with rfl | ⟨β, hβγ, rfl⟩
      · have hClosed := odFromStage_closed ⟨A, s₂⟩ₖ γ
        have hEmpty : (∅ : V) ∈ odFromStage ⟨A, s₂⟩ₖ γ :=
          hClosed.empty_of_nonempty ⟨⟨A, s₂⟩ₖ, self_mem_odFromStage ⟨A, s₂⟩ₖ γ⟩
        have hAssign₁ := mem_internalFiniteAssignments_iff.mp hs₁
        have hAssign₁Ran : IsInternalAssignment (range s₁) (domain s₁) s₁ :=
          ⟨hAssign₁.1, mem_function_range_of_mem_function hAssign₁.2⟩
        have hs₁Mem : s₁ ∈ odFromStage ⟨A, s₂⟩ₖ γ :=
          hClosed.assignment_mem hEmpty hAssign₁Ran
            (subset_trans hRan (range_subset_odFromStage_kpair hs₂ γ))
        exact hClosed.kpair (odFromStage_kpair_contains_fst A s₂ γ) hs₁Mem
      · exact cumulativeHierarchy_mem_odFromStage ⟨A, s₂⟩ₖ hβγ
    have hUClosed : IsClosedUnderGodelOperations U := by
      have hBin (i : Fin 5) {x y : V} (hx : U x) (hy : U y) : U (godelBinaryOperation i x y) := by
        obtain ⟨s₁, hs₁, hx₁⟩ := hx
        obtain ⟨s₂, hs₂, hy₂⟩ := hy
        have hFin₁ : IsFinite (range s₁) := (mem_internalFiniteAssignments_iff.mp hs₁).finite_range
        have hFin₂ : IsFinite (range s₂) := (mem_internalFiniteAssignments_iff.mp hs₂).finite_range
        have hSubA : range s₁ ∪ range s₂ ⊆ A := by
          intro z hz
          rcases mem_union_iff.mp hz with h1 | h2
          · exact range_subset_of_mem_function (mem_internalFiniteAssignments_iff.mp hs₁).2 z h1
          · exact range_subset_of_mem_function (mem_internalFiniteAssignments_iff.mp hs₂).2 z h2
        obtain ⟨s, hs, hsRan⟩ := exists_internalFiniteAssignment_range_eq hSubA (hFin₁.union hFin₂)
        refine ⟨s, hs, (odFromStage_closed ⟨A, s⟩ₖ γ).binaryOperation i ?_ ?_⟩
        · exact hSubStage hs₁ hs (hsRan.symm ▸ subset_union_left _ _) x hx₁
        · exact hSubStage hs₂ hs (hsRan.symm ▸ subset_union_right _ _) y hy₂
      have hUn (i : Fin 5) {x : V} (hx : U x) : U (godelUnaryOperation i x) := by
        obtain ⟨s, hs, hx⟩ := hx
        exact ⟨s, hs, (odFromStage_closed ⟨A, s⟩ₖ γ).unaryOperation i hx⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b ha hb; exact hBin 0 ha hb
      · intro a b ha hb; exact hBin 1 ha hb
      · intro a b ha hb; exact hBin 2 ha hb
      · intro a b ha hb; exact hBin 3 ha hb
      · intro a b ha hb; exact hBin 4 ha hb
      · intro a ha; exact hUn 0 ha
      · intro a ha; exact hUn 1 ha
      · intro a ha; exact hUn 2 ha
      · intro a ha; exact hUn 3 ha
      · intro a ha; exact hUn 4 ha
    apply godelClosure_mem_definableClosedClass hUDef hUClosed _ X hX
    intro g hg
    rcases mem_cumulativeStagesWithElements.mp hg with ⟨β, hβγ, rfl⟩ | hEqA | hgA
    · exact ⟨∅, empty_mem_internalFiniteAssignments A,
        cumulativeHierarchy_mem_odFromStage ⟨A, (∅ : V)⟩ₖ hβγ⟩
    · rw [hEqA]
      exact ⟨∅, empty_mem_internalFiniteAssignments A,
        odFromStage_kpair_contains_fst A (∅ : V) γ⟩
    · refine ⟨{(⟨(0 : V), g⟩ₖ : V)}, singleton_assignment_mem_internalFiniteAssignments hgA, ?_⟩
      apply range_subset_odFromStage_kpair (singleton_assignment_mem_internalFiniteAssignments hgA) γ
      exact mem_range_iff.mpr ⟨(0 : V), mem_singleton_iff.mpr rfl⟩
  · rintro ⟨s, hs, hXs⟩
    exact odFromStage_kpair_subset_odOverStage hs γ X hXs

/-- **Finite-subset support of `odOverStage A γ`**: a set belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` if and only if it belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ F)` for some internally finite subset `F ⊆ A`. -/
theorem mem_odOverStage_iff_exists_finite_subset {A γ X : V} :
    X ∈ odOverStage A γ ↔
      ∃ F : V, F ⊆ A ∧ IsFinite F ∧
        X ∈ godelClosure (cumulativeStagesWithParam A γ ∪ F) := by
  constructor
  · intro hX
    obtain ⟨s, hs, hXs⟩ := mem_odOverStage_iff_exists_internalFiniteAssignment.mp hX
    have hAssign := mem_internalFiniteAssignments_iff.mp hs
    refine ⟨range s, range_subset_of_mem_function hAssign.2, hAssign.finite_range, ?_⟩
    have hSub : odFromStage ⟨A, s⟩ₖ γ ⊆ godelClosure (cumulativeStagesWithParam A γ ∪ range s) := by
      apply godelClosure_minimal _ (godelClosure_closed _)
      intro Y hY
      have hClosed := godelClosure_closed (cumulativeStagesWithParam A γ ∪ range s)
      have hAMem : A ∈ godelClosure (cumulativeStagesWithParam A γ ∪ range s) :=
        subset_godelClosure _ _ (mem_union_iff.mpr (Or.inl (self_mem_cumulativeStagesWithParam A γ)))
      have hEmpty : (∅ : V) ∈ godelClosure (cumulativeStagesWithParam A γ ∪ range s) :=
        hClosed.empty_of_nonempty ⟨A, hAMem⟩
      rcases mem_cumulativeStagesWithParam.mp hY with rfl | ⟨β, hβγ, rfl⟩
      · have hAssignRan : IsInternalAssignment (range s) (domain s) s :=
          ⟨hAssign.1, mem_function_range_of_mem_function hAssign.2⟩
        have hsMem : s ∈ godelClosure (cumulativeStagesWithParam A γ ∪ range s) :=
          hClosed.assignment_mem hEmpty hAssignRan
            (subset_trans (subset_union_right _ _) (subset_godelClosure _))
        exact hClosed.kpair hAMem hsMem
      · exact subset_godelClosure _ _ (mem_union_iff.mpr
          (Or.inl (cumulativeStagesBelow_subset_withParam A γ _
            (mem_cumulativeStagesBelow.mpr ⟨β, hβγ, rfl⟩))))
    exact hSub X hXs
  · rintro ⟨F, hFA, _, hXF⟩
    refine godelClosure_mono ?_ X hXF
    intro Y hY
    rcases mem_union_iff.mp hY with hParam | hMemF
    · exact mem_union_iff.mpr (Or.inl hParam)
    · exact mem_union_iff.mpr (Or.inr (hFA Y hMemF))

/-! ### The Internal Class `OD(A)` (`IsOrdinalDefinableOver A`) -/

/-- Internal definition of the class `OD(A)`: sets belonging to the Gödel-operation closure
`odOverStage A γ = godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` for some ordinal `γ`. -/
def IsOrdinalDefinableOver (A x : V) : Prop :=
  ∃ γ : V, IsOrdinal γ ∧ x ∈ odOverStage A γ

instance IsOrdinalDefinableOver.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsOrdinalDefinableOver A) := by
  unfold IsOrdinalDefinableOver
  definability

theorem isOrdinalDefinableOver_iff_exists_odFrom_kpair {A X : V} :
    IsOrdinalDefinableOver A X ↔
      ∃ s ∈ internalFiniteAssignments A, IsOrdinalDefinableFrom ⟨A, s⟩ₖ X := by
  constructor
  · rintro ⟨γ, hγ, hX⟩
    obtain ⟨s, hs, hXs⟩ := mem_odOverStage_iff_exists_internalFiniteAssignment.mp hX
    exact ⟨s, hs, γ, hγ, hXs⟩
  · rintro ⟨s, hs, γ, hγ, hXs⟩
    exact ⟨γ, hγ, odFromStage_kpair_subset_odOverStage hs γ X hXs⟩

theorem isOrdinalDefinableOver_self (A : V) : IsOrdinalDefinableOver A A :=
  ⟨0, IsOrdinal.zero, self_mem_odOverStage A 0⟩

theorem isOrdinalDefinableOver_of_mem {A a : V} (ha : a ∈ A) : IsOrdinalDefinableOver A a :=
  ⟨0, IsOrdinal.zero, mem_odOverStage_of_mem ha 0⟩

theorem isOrdinalDefinableOver_of_isOrdinalDefinableFrom {A x : V}
    (hx : IsOrdinalDefinableFrom A x) : IsOrdinalDefinableOver A x := by
  obtain ⟨γ, hγ, hxγ⟩ := hx
  exact ⟨γ, hγ, odFromStage_subset_odOverStage A γ x hxγ⟩

theorem isOrdinalDefinableOver_of_isOrdinalDefinable (A : V) {x : V}
    (hx : IsOrdinalDefinable x) : IsOrdinalDefinableOver A x :=
  isOrdinalDefinableOver_of_isOrdinalDefinableFrom
    (isOrdinalDefinableFrom_of_isOrdinalDefinable A hx)

theorem isOrdinalDefinableOver_of_isOrdinal (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableOver A β :=
  isOrdinalDefinableOver_of_isOrdinalDefinable A (isOrdinalDefinable_of_isOrdinal hβ)

theorem isOrdinalDefinableOver_cumulativeHierarchy (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableOver A (cumulativeHierarchy β) :=
  isOrdinalDefinableOver_of_isOrdinalDefinable A (isOrdinalDefinable_cumulativeHierarchy hβ)

theorem isOrdinalDefinableOver_of_internalFiniteAssignment {A s : V}
    (hs : s ∈ internalFiniteAssignments A) : IsOrdinalDefinableOver A s :=
  ⟨0, IsOrdinal.zero, internalFiniteAssignment_mem_odOverStage hs 0⟩

/-- `OD(A)` is closed under all ten Gödel operations. -/
theorem isOrdinalDefinableOver_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsOrdinalDefinableOver A) := by
  have hBin (i : Fin 5) {a b : V}
      (ha : IsOrdinalDefinableOver A a) (hb : IsOrdinalDefinableOver A b) :
      IsOrdinalDefinableOver A (godelBinaryOperation i a b) := by
    obtain ⟨α, hα, haα⟩ := ha
    obtain ⟨β, hβ, hbβ⟩ := hb
    let γ := ordinalMax α β
    have hγ : IsOrdinal γ := ordinalMax_isOrdinal hα hβ
    refine ⟨γ, hγ, (odOverStage_closed A γ).binaryOperation i ?_ ?_⟩
    · exact odOverStage_mono A (subset_union_left α β) a haα
    · exact odOverStage_mono A (subset_union_right α β) b hbβ
  have hUn (i : Fin 5) {a : V} (ha : IsOrdinalDefinableOver A a) :
      IsOrdinalDefinableOver A (godelUnaryOperation i a) := by
    obtain ⟨α, hα, haα⟩ := ha
    exact ⟨α, hα, (odOverStage_closed A α).unaryOperation i haα⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact hBin 0 ha hb
  · intro a b ha hb; exact hBin 1 ha hb
  · intro a b ha hb; exact hBin 2 ha hb
  · intro a b ha hb; exact hBin 3 ha hb
  · intro a b ha hb; exact hBin 4 ha hb
  · intro a ha; exact hUn 0 ha
  · intro a ha; exact hUn 1 ha
  · intro a ha; exact hUn 2 ha
  · intro a ha; exact hUn 3 ha
  · intro a ha; exact hUn 4 ha

/-! ### Explicit Parameter-Free First-Order Formulas (`Semisentence ℒₛₑₜ`) for `OD(A)` -/

private instance godelClosure.definedOver :
    ℒₛₑₜ-function₁[V] godelClosure via godelClosureFormula :=
  ⟨fun v ↦ eval_godelClosureFormula v Empty.elim⟩

def IsCumulativeStagesWithElements (S A γ : V) : Prop :=
  IsOrdinal γ ∧ S = cumulativeStagesWithElements A γ

def IsCumulativeStagesWithElements.dfn : Semisentence ℒₛₑₜ 3 := f“S A γ.
  !IsOrdinal.dfn γ ∧ ∃ B, !IsCumulativeStagesWithParam.dfn B A γ ∧
    ∀ Y, Y ∈ S ↔ Y ∈ B ∨ Y ∈ A”

instance IsCumulativeStagesWithElements.defined :
    ℒₛₑₜ-relation₃[V] IsCumulativeStagesWithElements via IsCumulativeStagesWithElements.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalbm V v IsCumulativeStagesWithElements.dfn ↔
      IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesWithParam B (v 1) (v 2) ∧
        ∀ Y : V, Y ∈ v 0 ↔ Y ∈ B ∨ Y ∈ v 1 := by
    simp [IsCumulativeStagesWithElements.dfn]
  rw [hRaw]
  change (IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesWithParam B (v 1) (v 2) ∧
      ∀ Y : V, Y ∈ v 0 ↔ Y ∈ B ∨ Y ∈ v 1) ↔
    IsOrdinal (v 2) ∧ v 0 = cumulativeStagesWithElements (v 1) (v 2)
  refine and_congr_right fun hγ ↦ ?_
  constructor
  · rintro ⟨B, ⟨_, rfl⟩, hMem⟩
    apply mem_ext; intro Y
    rw [hMem Y, cumulativeStagesWithElements, mem_union_iff]
  · intro hEq
    refine ⟨cumulativeStagesWithParam (v 1) (v 2), ⟨hγ, rfl⟩, fun Y ↦ ?_⟩
    rw [hEq, cumulativeStagesWithElements, mem_union_iff]

def IsODOverStage (M A γ : V) : Prop :=
  IsOrdinal γ ∧ M = odOverStage A γ

def IsODOverStage.dfn : Semisentence ℒₛₑₜ 3 := f“M A γ.
  !IsOrdinal.dfn γ ∧ ∃ S, !IsCumulativeStagesWithElements.dfn S A γ ∧ !godelClosureFormula M S”

instance IsODOverStage.defined :
    ℒₛₑₜ-relation₃[V] IsODOverStage via IsODOverStage.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODOverStage.dfn, IsODOverStage, IsCumulativeStagesWithElements, odOverStage]

def IsOrdinalDefinableOver.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  ∃ γ, ∃ M, !IsODOverStage.dfn M A γ ∧ x ∈ M”

instance IsOrdinalDefinableOver.defined :
    ℒₛₑₜ-relation[V] IsOrdinalDefinableOver via IsOrdinalDefinableOver.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsOrdinalDefinableOver.dfn, IsOrdinalDefinableOver, IsODOverStage]

/-- The single parameter-free formula `x ∈ Z` where `Z` is the unique set in `OD_{⟨A, s⟩ₖ}`
with canonical ordinal index `ξ`. -/
def odOverMemberByOrdinal.dfn : Semisentence ℒₛₑₜ 4 := f“x A s ξ.
  !odFromMemberByOrdinal.dfn x (!kpair.dfn A s) ξ”

theorem eval_odOverMemberByOrdinal (x A s ξ : V) :
    (V ⊧/![x, A, s, ξ] odOverMemberByOrdinal.dfn) ↔
      ∃ Z : V, IsODFromOrdinalIndex ξ ⟨A, s⟩ₖ Z ∧ x ∈ Z := by
  simp [odOverMemberByOrdinal.dfn, odFromMemberByOrdinal.dfn]

/-! ### External Definability from Ordinals, `A`, and a Finite Sequence of Elements of `A` -/

/-- A set `X` is externally ordinal-definable over `A` if there exists a parameter-free
first-order formula `φ(x, A, s, α₁, …, αₖ)`, an internal finite sequence
`s ∈ internalFiniteAssignments A` of elements of `A`, and ordinals `α₁, …, αₖ` such that
`∀ x, x ∈ X ↔ V ⊧ φ(x, A, s, α₁, …, αₖ)`. -/
def IsExternallyOrdinalDefinableOver (A X : V) : Prop :=
  ∃ (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 3)) (s : V) (α : Fin k → V),
    s ∈ internalFiniteAssignments A ∧
    (∀ i, IsOrdinal (α i)) ∧
    ∀ x : V, x ∈ X ↔ V ⊧/(x :> A :> s :> α) φ

/-- Every element of `OD(A)` is externally definable from `A`, a supporting finite sequence
`s ∈ internalFiniteAssignments A`, and a single ordinal (`odFromOrdinalIndex ⟨A, s⟩ₖ X`) via
the fixed parameter-free formula `odOverMemberByOrdinal.dfn`. -/
theorem IsOrdinalDefinableOver.externallyOrdinalDefinableOver {A X : V}
    (hX : IsOrdinalDefinableOver A X) : IsExternallyOrdinalDefinableOver A X := by
  obtain ⟨s, hs, hXFrom⟩ := isOrdinalDefinableOver_iff_exists_odFrom_kpair.mp hX
  refine ⟨1, odOverMemberByOrdinal.dfn, s, ![odFromOrdinalIndex ⟨A, s⟩ₖ X], hs,
    Fin.cases (odFromOrdinalIndex_isOrdinal hXFrom) (fun i ↦ Fin.elim0 i), ?_⟩
  intro x
  have hVec : (x :> A :> s :> ![odFromOrdinalIndex ⟨A, s⟩ₖ X]) =
      ![x, A, s, odFromOrdinalIndex ⟨A, s⟩ₖ X] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ m =>
          cases m using Fin.cases with
          | zero => rfl
          | succ n => exact Fin.elim0 n
  rw [hVec, eval_odOverMemberByOrdinal]
  constructor
  · intro hxX
    exact ⟨X, ⟨hXFrom, rfl⟩, hxX⟩
  · rintro ⟨Z, ⟨hZ, hIdx⟩, hxZ⟩
    have hEq : Z = X := odFromOrdinalIndex_injective hZ hXFrom hIdx.symm
    exact hEq ▸ hxZ

/-- Every set externally definable from ordinals, `A`, and a finite sequence
`s ∈ internalFiniteAssignments A` belongs to `odOverStage A (succ δ)` for a reflecting
cumulative stage `V_δ` capturing `X`, `A`, `s`, and all ordinal parameters. -/
theorem IsExternallyOrdinalDefinableOver.ordinalDefinableOver {A X : V}
    (hX : IsExternallyOrdinalDefinableOver A X) : IsOrdinalDefinableOver A X := by
  obtain ⟨k, φ, s, α, hs, hα, hDef⟩ := hX
  have hBoundOrd : ∀ (m : ℕ) (β : Fin m → V), (∀ i, IsOrdinal (β i)) →
      ∃ γ : V, IsOrdinal γ ∧ ∀ i, β i ⊆ γ := by
    intro m β hβ
    induction m with
    | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨γ, hγ, hTail⟩ := ih (fun i ↦ β i.succ) (fun i ↦ hβ i.succ)
      have hMax := ordinalMax_isOrdinal (hβ 0) hγ
      refine ⟨ordinalMax (β 0) γ, hMax, fun i ↦ ?_⟩
      exact Fin.cases (subset_union_left (β 0) γ)
        (fun j ↦ subset_trans (hTail j) (subset_union_right (β 0) γ)) i
  obtain ⟨γ₀, hγ₀, hαSub⟩ := hBoundOrd k α hα
  let β₁ := ordinalMax (rank X) (rank A)
  have hβ₁ : IsOrdinal β₁ := ordinalMax_isOrdinal (rank_isOrdinal X) (rank_isOrdinal A)
  let β₂ := ordinalMax β₁ (rank s)
  have hβ₂ : IsOrdinal β₂ := ordinalMax_isOrdinal hβ₁ (rank_isOrdinal s)
  let β₀ := ordinalMax β₂ γ₀
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal hβ₂ hγ₀
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hLtOfSub {θ : V} (hθ : IsOrdinal θ) (hSub : θ ⊆ β₀) : θ ∈ δ := by
    letI := hθ
    letI := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ θ hLt
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans
        (subset_trans (subset_trans (subset_union_left (rank X) (rank A))
          (subset_union_left β₁ (rank s))) (subset_union_left β₂ γ₀))
        (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hAMemVδ : A ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal A)
      (subset_trans (subset_trans (subset_union_right (rank X) (rank A))
        (subset_union_left β₁ (rank s))) (subset_union_left β₂ γ₀))
  have hsMemVδ : s ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal s)
      (subset_trans (subset_union_right β₁ (rank s)) (subset_union_left β₂ γ₀))
  have hαMemδ (i : Fin k) : α i ∈ δ :=
    hLtOfSub (hα i) (subset_trans (hαSub i) (subset_union_right β₂ γ₀))
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hParamsOD : ∀ i : Fin (k + 2), (A :> s :> α) i ∈ odOverStage A (succ δ) :=
    Fin.cases (self_mem_odOverStage A (succ δ))
      (Fin.cases (internalFiniteAssignment_mem_odOverStage hs (succ δ))
        (fun i ↦ ordinal_mem_odOverStage A (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i)))))
  obtain ⟨B, hBMem, hBSpec⟩ := (odOverStage_closed A (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odOverStage A (mem_succ_self δ)) (A :> s :> α) hParamsOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> A :> s :> α)
        (Fin.cases hxV (Fin.cases hAMemVδ (Fin.cases hsMemVδ hαMemVδ)))
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> A :> s :> α)
        (Fin.cases hxV (Fin.cases hAMemVδ (Fin.cases hsMemVδ hαMemVδ)))
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

/-- **Myhill–Scott Theorem for `OD(A)`:** A set belongs to the Gödel-operation closure of
`{V_β | β ∈ γ} ∪ {A} ∪ A` for some ordinal `γ` if and only if it is definable by a first-order
formula from ordinals, `A`, and an internal finite sequence of elements of `A`. -/
theorem isOrdinalDefinableOver_iff_externallyOrdinalDefinableOver (A X : V) :
    IsOrdinalDefinableOver A X ↔ IsExternallyOrdinalDefinableOver A X :=
  ⟨IsOrdinalDefinableOver.externallyOrdinalDefinableOver,
   IsExternallyOrdinalDefinableOver.ordinalDefinableOver⟩

/-- Convenience criterion: any set whose membership is defined by a parameter-free ternary
formula `φ(x, A, α)` at parameter `A` and ordinal `α` belongs to `OD(A)`. -/
theorem isOrdinalDefinableOver_of_defined_with_param_ordinal {A X α : V} (hα : IsOrdinal α)
    (φ : Semisentence ℒₛₑₜ 3) (hSpec : ∀ x : V, x ∈ X ↔ V ⊧/![x, A, α] φ) :
    IsOrdinalDefinableOver A X :=
  isOrdinalDefinableOver_of_isOrdinalDefinableFrom
    (isOrdinalDefinableFrom_of_defined_with_param_ordinal hα φ hSpec)

/-- Any set definable by a parameter-free formula from `A`, any external finite tuple
`a₁, …, aₘ ∈ A`, and ordinals `α₁, …, αₖ` belongs to `OD(A)`. -/
theorem isOrdinalDefinableOver_of_external_tuple {A X : V} {m k : ℕ}
    (φ : Semisentence ℒₛₑₜ (k + m + 2))
    (a : Fin m → V) (ha : ∀ j, a j ∈ A)
    (α : Fin k → V) (hα : ∀ i, IsOrdinal (α i))
    (hDef : ∀ x : V, x ∈ X ↔ V ⊧/(x :> A :> Matrix.appendr a α) φ) :
    IsOrdinalDefinableOver A X := by
  have hBoundOrd : ∀ (n : ℕ) (β : Fin n → V), (∀ i, IsOrdinal (β i)) →
      ∃ γ : V, IsOrdinal γ ∧ ∀ i, β i ⊆ γ := by
    intro n β hβ
    induction n with
    | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨γ, hγ, hTail⟩ := ih (fun i ↦ β i.succ) (fun i ↦ hβ i.succ)
      have hMax := ordinalMax_isOrdinal (hβ 0) hγ
      refine ⟨ordinalMax (β 0) γ, hMax, fun i ↦ ?_⟩
      exact Fin.cases (subset_union_left (β 0) γ)
        (fun j ↦ subset_trans (hTail j) (subset_union_right (β 0) γ)) i
  have hAppendProp : ∀ {P : V → Prop} {n : ℕ} (u : Fin n → V) (w : Fin k → V),
      (∀ j, P (u j)) → (∀ i, P (w i)) → ∀ i : Fin (k + n), P (Matrix.appendr u w i) := by
    intro P n u w hu hw
    induction n with
    | zero =>
      intro i
      simpa only [Matrix.empty_eq, Matrix.appendr_nil] using hw i
    | succ n ih =>
      intro i
      rw [show u = u 0 :> (fun j ↦ u j.succ) from (Matrix.cons_head_tail u).symm,
        Matrix.appendr_cons]
      exact Fin.cases (hu 0) (fun j ↦ ih (fun r ↦ u r.succ) (fun r ↦ hu r.succ) j) i
  obtain ⟨γ₁, hγ₁, haSub⟩ := hBoundOrd m (fun j ↦ rank (a j)) (fun j ↦ rank_isOrdinal (a j))
  obtain ⟨γ₂, hγ₂, hαSub⟩ := hBoundOrd k α hα
  let β₁ := ordinalMax (rank X) (rank A)
  have hβ₁ : IsOrdinal β₁ := ordinalMax_isOrdinal (rank_isOrdinal X) (rank_isOrdinal A)
  let β₂ := ordinalMax γ₁ γ₂
  have hβ₂ : IsOrdinal β₂ := ordinalMax_isOrdinal hγ₁ hγ₂
  let β₀ := ordinalMax β₁ β₂
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal hβ₁ hβ₂
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hLtOfSub {θ : V} (hθ : IsOrdinal θ) (hSub : θ ⊆ β₀) : θ ∈ δ := by
    letI := hθ
    letI := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ θ hLt
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans (subset_trans (subset_union_left (rank X) (rank A)) (subset_union_left β₁ β₂))
        (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hAMemVδ : A ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal A)
      (subset_trans (subset_union_right (rank X) (rank A)) (subset_union_left β₁ β₂))
  have haMemVδ (j : Fin m) : a j ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal (a j))
      (subset_trans (subset_trans (haSub j) (subset_union_left γ₁ γ₂)) (subset_union_right β₁ β₂))
  have hαMemδ (i : Fin k) : α i ∈ δ :=
    hLtOfSub (hα i)
      (subset_trans (subset_trans (hαSub i) (subset_union_right γ₁ γ₂)) (subset_union_right β₁ β₂))
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hTupleVδ : ∀ i : Fin (k + m), Matrix.appendr a α i ∈ cumulativeHierarchy δ :=
    hAppendProp a α haMemVδ hαMemVδ
  have hTupleOD : ∀ i : Fin (k + m), Matrix.appendr a α i ∈ odOverStage A (succ δ) :=
    hAppendProp a α (fun j ↦ mem_odOverStage_of_mem (ha j) (succ δ))
      (fun i ↦ ordinal_mem_odOverStage A (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i))))
  have hParamsOD : ∀ i : Fin (k + m + 1), (A :> Matrix.appendr a α) i ∈ odOverStage A (succ δ) :=
    Fin.cases (self_mem_odOverStage A (succ δ)) hTupleOD
  obtain ⟨B, hBMem, hBSpec⟩ := (odOverStage_closed A (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odOverStage A (mem_succ_self δ)) (A :> Matrix.appendr a α) hParamsOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> A :> Matrix.appendr a α)
        (Fin.cases hxV (Fin.cases hAMemVδ hTupleVδ))
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> A :> Matrix.appendr a α)
        (Fin.cases hxV (Fin.cases hAMemVδ hTupleVδ))
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

end LO.FirstOrder.SetTheory
