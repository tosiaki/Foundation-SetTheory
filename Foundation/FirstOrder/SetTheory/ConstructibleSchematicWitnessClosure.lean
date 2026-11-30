module

public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicWitnessCollection
public import Foundation.FirstOrder.SetTheory.ExpandedSetZFOmegaIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- Every constructible witness required by an input from the new stage
can be found inside that very stage, not merely in its successor. The
strict lower bound and nonsuccessorship express a nonzero limit ordinal. -/
def expandedConstructibleWitnessClosureSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  let O := IsOrdinal.dfn.lMap (Language.toSetWithRelations E)
  let S := succ.dfn.lMap (Language.toSetWithRelations E)
  let C := isConstructibleFormula.lMap (Language.toSetWithRelations E)
  let H := constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)
  “∀ β, !O β → ∃ δ A, β ∈ δ ∧ (¬ ∃ γ, !S δ γ) ∧ !H A δ ∧
    ∀ x ∈ A, (∃ y, !C y ∧ !φ x y) → ∃ y ∈ A, !φ x y”

section Model
variable {V : Type*} [Nonempty V] [SetStructure V] [s : Structure L[E] V] [Structure.Eq L[E] V]
    [Structure.Mem L[E] V] [V ⊧ₘ* (expandedSetZFAxioms E).toTheory] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Structure.Mem L[E] V] [V ⊧ₘ* 𝗭𝗙] in
/-- Least ordinal choice for predicates in the expansion, with a fixed
default off the ordinals. It uses Separation only for traces on a set. -/
theorem expandedSetZF_ordinal_choice
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (P : V → V → Prop) (hP : L[E]-relation[V] P)
    (hOrd : ∀ α ζ, P α ζ → IsOrdinal ζ) (hEx : ∀ α, IsOrdinal α → ∃ ζ, P α ζ) :
    ∃ g : V → V, (L[E]-function₁[V] g) ∧ ∀ α, IsOrdinal α → P α (g α) := by
  classical
  letI := hP
  letI : L[E]-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  letI : L[E]-relation[V] (fun a b : V ↦ a ⊆ b) := definable_in_setExpansion hred (by definability)
  let Q (α ζ : V) := (IsOrdinal α ∧ P α ζ ∧ ∀ η, P α η → ζ ⊆ η) ∨ (¬ IsOrdinal α ∧ ζ = (∅ : V))
  have hQ : L[E]-relation[V] Q := by unfold Q; definability
  have hu (α : V) : ∃! ζ, Q α ζ := by
    by_cases hα : IsOrdinal α
    · obtain ⟨u,hu⟩ := hEx α hα
      obtain ⟨ζ,_,hp,hl⟩ := exists_least_ordinal_of_set_traces (P α)
        (fun β _ ↦ expandedSetZF_separation_definable hred (succ β) (P α) (by definability)) ⟨u,hOrd α u hu,hu⟩
      refine ⟨ζ,Or.inl ⟨hα,hp,fun η h ↦ hl η (hOrd α η h) h⟩,?_⟩
      rintro η (⟨_,h,hle⟩ | ⟨h,_⟩)
      · exact subset_antisymm (hle ζ hp) (hl η (hOrd α η h) h)
      · exact (h hα).elim
    · refine ⟨∅,Or.inr ⟨hα,rfl⟩,?_⟩
      rintro η (⟨h,_⟩ | ⟨_,h⟩)
      · exact (hα h).elim
      · exact h
  let g (α : V) := (hu α).choose
  have hg (α : V) : Q α (g α) := (hu α).choose_spec.1
  have hgDef : L[E]-function₁[V] g := by
    have hd : L[E]-relation[V] (fun ζ α ↦ Q α ζ) := by letI := hQ; definability
    apply hd.of_iff
    intro v
    exact ⟨fun h ↦ h.symm ▸ hg (v 1),fun h ↦ (hu (v 1)).choose_spec.2 _ h⟩
  refine ⟨g,hgDef,?_⟩
  intro α hα
  rcases hg α with ⟨_,h,_⟩ | ⟨h,_⟩
  · exact h
  · exact (h hα).elim

theorem expandedSetZF_constructible_witness_closure
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ x ∈ constructibleHierarchy δ, (∃ y : V, IsConstructible y ∧ R x y) →
        ∃ y ∈ constructibleHierarchy δ, R x y := by
  letI := hR
  letI : L[E]-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  letI : L[E]-predicate[V] IsConstructible := definable_in_setExpansion hred IsConstructible.definable
  letI : L[E]-function₁[V] constructibleHierarchy := definable_in_setExpansion hred constructibleHierarchy.definable
  let P (α ζ : V) := IsOrdinal ζ ∧ α ∈ ζ ∧ ∀ x ∈ constructibleHierarchy α,
    (∃ y : V, IsConstructible y ∧ R x y) → ∃ y ∈ constructibleHierarchy ζ, R x y
  have hP : L[E]-relation[V] P := by unfold P; definability
  have hEx (α : V) (hα : IsOrdinal α) : ∃ ζ : V, P α ζ := by
    obtain ⟨u,hu,h⟩ := expandedSetZF_constructible_witness_stage hred R hR (constructibleHierarchy α)
    let ζ := succ (ordinalMax α u)
    letI := hu
    letI := hα
    letI := ordinalMax_isOrdinal hα hu
    have huζ : u ∈ ζ := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right α u))
    have hζ : IsOrdinal ζ := (ordinalMax_isOrdinal hα hu).succ
    refine ⟨ζ,hζ,mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_left α u)),?_⟩
    intro x hx hxy
    obtain ⟨y,hy,hr⟩ := h x hx hxy
    exact ⟨y,constructibleHierarchy_mono hu hζ (hζ.transitive _ huζ) _ hy,hr⟩
  obtain ⟨g,hg,hgP⟩ := expandedSetZF_ordinal_choice hred P hP (fun _ _ h ↦ h.1) hEx
  obtain ⟨δ,hδ,hβδ,hcof⟩ := expandedSetZF_exists_limit_of_ordinal_step hred g hg
    (fun α hα ↦ ⟨(hgP α hα).1,(hgP α hα).2.1⟩) hβ
  refine ⟨δ,hδ,hβδ,?_⟩
  intro x hx hxy
  obtain ⟨α,hα,hxα⟩ := (mem_constructibleHierarchy_limit hδ).mp hx
  obtain ⟨ξ,hξ,hαξ,hgξ⟩ := hcof α hα
  have hh := hgP ξ (hδ.1.of_mem hξ)
  obtain ⟨y,hy,hr⟩ := hh.2.2 x (constructibleHierarchy_mono (hδ.1.of_mem hα) (hδ.1.of_mem hξ) hαξ _ hxα) hxy
  exact ⟨y,constructibleHierarchy_mono hh.1 hδ.1 (hδ.1.transitive _ hgξ) _ hy,hr⟩

end Model

theorem expandedZF_proves_constructibleWitnessClosure (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleWitnessClosureSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  let R (x y : M) : Prop := Semiformula.Evalbm M ![x,y] φ
  letI hR : L[E]-relation[M] R via φ := by
    refine ⟨fun e ↦ ?_⟩
    exact (congrArg (fun v ↦ Semiformula.Evalbm M v φ) (show e = ![e 0,e 1] from Matrix.fun_eq_vec_two)).to_iff
  letI : L[E]-predicate[M] IsOrdinal via (IsOrdinal.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact Defined.eval_iff (M := M) (φ := IsOrdinal.dfn) e)⟩
  letI : L[E]-function₁[M] succ via (succ.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact Defined.eval_iff (M := M) (φ := succ.dfn) e)⟩
  letI : L[E]-predicate[M] IsConstructible via (isConstructibleFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact eval_isConstructibleFormula e Empty.elim)⟩
  letI : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      (constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact eval_constructibleHierarchyFormula e Empty.elim)⟩
  simp [expandedConstructibleWitnessClosureSentence,models_iff]
  intro β hβ
  obtain ⟨δ,hδ,hβδ,h⟩ := expandedSetZF_constructible_witness_closure hred R hR.to_definable hβ
  refine ⟨δ,hβδ,?_,hδ.1,?_⟩
  · exact fun γ hg ↦ hδ.2.2 ⟨γ,hg⟩
  · exact fun x hx y hy hr ↦ h x hx ⟨y,hy,hr⟩

/-- Generate an actual native proof for the input predicate, even when its
logical depth is nonstandard. This is witness closure, not disquotation. -/
theorem nativeZFProvable_schematic_witness_closure {V : Type*} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (2 : V) p) :
    let I := nativeSetPredicateExpansion hp
    let P : Semisentence (Language.setWithRelations (Language.SingleSetRelation 2)) 2 :=
      .rel (Language.singleSetRelationSymbol 2) ![#0,#1]
    InternalSetZFProvable (I.value (expandedConstructibleWitnessClosureSentence P : SyntacticFormula _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleWitnessClosure _)

end LO.FirstOrder.SetTheory
