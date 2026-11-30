module

public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicWitnessClosure
public import Foundation.FirstOrder.SetTheory.FiniteAssignmentCapture
public import Foundation.FirstOrder.SetTheory.InternalSetSchematicReplaySentence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- Close one limit stage simultaneously under witnesses for every tag in a
set and every native finite tuple from the stage. The tags need not be
constructible. The arities need not be externally standard. -/
theorem expandedSetZF_constructible_family_witness_closure
    {V : Type*} [Nonempty V] [SetStructure V] [s : Structure L[E] V] [Structure.Eq L[E] V]
    [Structure.Mem L[E] V] [V ⊧ₘ* (expandedSetZFAxioms E).toTheory] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → V → Prop) (hR : L[E]-relation₃[V] R) (I : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ i ∈ I, ∀ n v : V,
      IsInternalAssignment (constructibleHierarchy δ) n v →
      (∃ w : V, IsConstructible w ∧ R i v w) → ∃ w ∈ constructibleHierarchy δ, R i v w := by
  letI := hR
  letI : L[E]-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  letI : L[E]-predicate[V] IsConstructible := definable_in_setExpansion hred IsConstructible.definable
  letI : L[E]-function₁[V] constructibleHierarchy := definable_in_setExpansion hred constructibleHierarchy.definable
  letI : L[E]-function₁[V] internalFiniteAssignments :=
    definable_in_setExpansion hred internalFiniteAssignments.definable
  letI : L[E]-function₁[V] kpair.π₁ := definable_in_setExpansion hred kpair.π₁.definable
  letI : L[E]-function₁[V] kpair.π₂ := definable_in_setExpansion hred kpair.π₂.definable
  let packed (k w : V) := R (kpair.π₁ k) (kpair.π₂ k) w
  have hPacked : L[E]-relation[V] packed := by unfold packed; definability
  let Bound (α ζ : V) := IsOrdinal ζ ∧ ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments (constructibleHierarchy α),
    (∃ w : V, IsConstructible w ∧ R i t w) → ∃ w ∈ constructibleHierarchy ζ, R i t w
  have hBound : L[E]-relation[V] Bound := by unfold Bound; definability
  have hGet (α : V) : ∃ ζ : V, IsConstructible ζ ∧ Bound α ζ := by
    obtain ⟨ζ,hζ,h⟩ := expandedSetZF_constructible_witness_stage hred packed hPacked
      (I ×ˢ internalFiniteAssignments (constructibleHierarchy α))
    refine ⟨ζ,isConstructible_of_isOrdinal hζ,hζ,?_⟩
    intro i hi t ht hEx
    simpa only [packed,kpair.π₁_kpair,kpair.π₂_kpair] using
      h ⟨i,t⟩ₖ (kpair_mem_iff.mpr ⟨hi,ht⟩) (by simpa only [packed,kpair.π₁_kpair,kpair.π₂_kpair] using hEx)
  obtain ⟨δ,hδ,hβδ,h⟩ := expandedSetZF_constructible_witness_closure hred Bound hBound hβ
  refine ⟨δ,hδ,hβδ,?_⟩
  intro i hi n v hv hEx
  obtain ⟨α,hα,hvα⟩ := constructibleHierarchy_isContinuousTransitiveChain.captures_assignment
    constructibleHierarchy.definable hδ hv.mem_internalFiniteAssignments
  obtain ⟨ζ,hζδ,hζ,hh⟩ := h α ((ordinal_mem_constructibleHierarchy_iff hδ.1 (hδ.1.of_mem hα)).mpr hα) (hGet α)
  obtain ⟨w,hw,hr⟩ := hh i hi v hvα hEx
  have hζlt := (ordinal_mem_constructibleHierarchy_iff hδ.1 hζ).mp hζδ
  exact ⟨w,constructibleHierarchy_mono hζ hδ.1 (hδ.1.transitive _ hζlt) _ hw,hr⟩

def IsInternalAssignment.nativeDfn : Semisentence ℒₛₑₜ 3 :=
  f“A n v. n ∈ !isω ∧ v ∈ !function.dfn A n”

instance IsInternalAssignment.nativeDefined {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] :
    ℒₛₑₜ-relation₃[V] IsInternalAssignment via IsInternalAssignment.nativeDfn :=
  ⟨fun e ↦ by simp [IsInternalAssignment.nativeDfn,IsInternalAssignment]⟩

/-- One object sentence quantifies over the entire index set and over internal
assignments; the formula supplied as the schema body has three arguments. -/
def expandedConstructibleFamilyWitnessClosureSentence (φ : Semisentence L[E] 3) : Sentence L[E] :=
  let O := IsOrdinal.dfn.lMap (Language.toSetWithRelations E)
  let S := succ.dfn.lMap (Language.toSetWithRelations E)
  let C := isConstructibleFormula.lMap (Language.toSetWithRelations E)
  let H := constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)
  let T := IsInternalAssignment.nativeDfn.lMap (Language.toSetWithRelations E)
  “∀ I β, !O β → ∃ δ A, β ∈ δ ∧ (¬ ∃ γ, !S δ γ) ∧ !H A δ ∧
    ∀ i ∈ I, ∀ n v, !T A n v → (∃ w, !C w ∧ !φ i v w) → ∃ w ∈ A, !φ i v w”

theorem expandedZF_proves_constructibleFamilyWitnessClosure (φ : Semisentence L[E] 3) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleFamilyWitnessClosureSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  let R (i v w : M) : Prop := Semiformula.Evalbm M ![i,v,w] φ
  letI hR : L[E]-relation₃[M] R via φ :=
    ⟨fun e ↦ (congrArg (fun v ↦ Semiformula.Evalbm M v φ) (show e = ![e 0,e 1,e 2] from Matrix.fun_eq_vec_three)).to_iff⟩
  letI : L[E]-predicate[M] IsOrdinal via (IsOrdinal.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact Defined.eval_iff (M := M) (φ := IsOrdinal.dfn) e)⟩
  letI : L[E]-function₁[M] succ via (succ.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact Defined.eval_iff (M := M) (φ := succ.dfn) e)⟩
  letI : L[E]-predicate[M] IsConstructible via (isConstructibleFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact eval_isConstructibleFormula e Empty.elim)⟩
  letI : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      (constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact eval_constructibleHierarchyFormula e Empty.elim)⟩
  letI : L[E]-relation₃[M] IsInternalAssignment via (IsInternalAssignment.nativeDfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hred]; exact Defined.eval_iff (M := M) (φ := IsInternalAssignment.nativeDfn) e)⟩
  simp [expandedConstructibleFamilyWitnessClosureSentence,models_iff]
  intro I β hβ
  obtain ⟨δ,hδ,hβδ,h⟩ := expandedSetZF_constructible_family_witness_closure hred R hR.to_definable I hβ
  refine ⟨δ,hβδ,?_,hδ.1,?_⟩
  · exact fun γ hg ↦ hδ.2.2 ⟨γ,hg⟩
  · exact fun i hi n v hv w hw hr ↦ h i hi n v hv ⟨w,hw,hr⟩

def schematicFamilyWitnessRelation : Semisentence (Language.setWithRelations (Language.SingleSetRelation 3)) 3 :=
  .rel (Language.singleSetRelationSymbol 3) ![#0,#1,#2]

theorem nativeZFProvable_schematic_family_witness_closure {V : Type*} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (3 : V) p) :
    let I := nativeSetPredicateExpansion hp
    InternalSetZFProvable (I.value (expandedConstructibleFamilyWitnessClosureSentence schematicFamilyWitnessRelation : SyntacticFormula _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleFamilyWitnessClosure _)

/-- A single ZF theorem, not a family indexed by external formula codes. -/
theorem zf_proves_schematicConstructibleFamilyWitnessClosure :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleFamilyWitnessClosureSentence schematicFamilyWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleFamilyWitnessClosure _)

end LO.FirstOrder.SetTheory
