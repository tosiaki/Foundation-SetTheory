module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaHoleProjection
public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaScope
public import Foundation.FirstOrder.SetTheory.InternalSetTemplateProjectionSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory.RankTaggedSchema
open InternalSetFormulaTemplate SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)

private theorem fromScopedComparisons {n : ℕ} (z : InternalSetFormulaTemplate n 0) (H : HoleFamily n V)
    {D Γ f r c ε A p : V} (hr : IsInternalSetFormula D (n : V) r)
    (hH : ∀ {m : ℕ} (σ : Fin n → Fin m), IsInternalSetFormula (ω : V) ((3+m : ℕ) : V) (H σ))
    (free : RowFreeReadbacks D Γ f ε) (hA : Term A) (hp : Term p) (name : RowHFNameIn Γ p c)
    (pointwise : ∀ {l : ℕ} {Δ B F C g : V} (σ : Fin n → Fin l) (_s : Scope D c l Δ B F C g),
      EqIn Δ (internalSetSubst (ω : V) 0 B F (H σ)) (internalSetSubst (ω : V) 0 C g (internalSetBoundRename σ r))) :
    EqIn Γ (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε,A,p]) internalSetFreeIdentityMap (guardedLayout G H z))
      (internalSetSubst (ω : V) 0 ∅ f (z.guardedValue G r)) := by
  let K : HoleFamily n V := fun σ ↦ internalSetBoundRename σ r
  have s0 := Scope.root free hA hp name
  have hD : D ⊆ (ω : V) := fun i hi ↦ (free.2.2 i hi).1
  have hK {m : ℕ} (σ : Fin n → Fin m) : IsInternalSetFormula D ((0+m : ℕ) : V) (K σ) := by
    simpa only [Nat.zero_add] using hr.boundRename_on hD σ
  have hs : HoleComparisons (internalSetZFAxioms : V) G H K z Γ _ _ _ _ := s0.holes z (H := H) (K := K) pointwise
  have hh := signed_of_holes (d := 3) (e := 0) (H := H) (K := K) z (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    (fun {m} ↦ @hH m) (fun {m} ↦ @hK m) s0.sequent s0.source s0.target s0.subst free.1 s0.read hs
  exact (congrArg (fun u ↦ EqIn Γ _ (internalSetSubst (ω : V) 0 ∅ f u)) (layout_boundRename z G r)).mp hh

private theorem unaryHoles_typed (I : NativeSetRelationAssignment (Language.setWithRelations (Language.SingleSetRelation 4)) V)
    {m : ℕ} (σ : Fin 1 → Fin m) : IsInternalSetFormula (ω : V) ((3+m : ℕ) : V) (unaryHoles I σ) := by
  unfold unaryHoles
  exact I.value_formula _

private theorem unaryScopePoint {D a q c : V} {l : ℕ} {Δ B F C g : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (1 : V) q) (hc : internalSetHFDecode c = q) (σ : Fin 1 → Fin l) (s : Scope D c l Δ B F C g) :
    EqIn Δ (internalSetSubst (ω : V) 0 B F (unaryHoles (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)) σ))
      (internalSetSubst (ω : V) 0 C g (internalSetBoundRename σ (internalSetRelativize G q))) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : D ⊆ (ω : V) := fun i hi ↦ (s.free.2.2 i hi).1
  have hRel := hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula)
  let w : Fin 1 → V := fun i ↦ B ‘ ((σ i).val : V)
  have htuple : (fun i ↦ C ‘ ((σ i).val : V)) = ![w 0] :=
    (funext (fun i ↦ (s.read (σ i)).symm) : (fun i ↦ C ‘ ((σ i).val : V)) = w).trans Matrix.fun_eq_vec_one
  have hL := unaryHoles_subst I σ s.source s.subst
  have hR := (internalSetSubst_boundRename_select σ hRel hD s.target s.free.1).trans
    (congrArg (fun e ↦ internalSetSubst (ω : V) 0 (quoteNativeTuple e) g (internalSetRelativize G q)) htuple)
  exact (congrArg₂ (EqIn Δ) hL hR).mpr (unary ha hr hq s.free (s.atSource (localSlot (σ 0)))
    (s.atSource (paramSlot l 2)) hc s.nameAt)

/-- Both directions of the complete guarded separation matrix, before
identifying the interpreted surface syntax with its template layout. -/
theorem separationScope {D Γ f a q c ε A p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (1 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hA : Term A) (hp : Term p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε,A,p]) internalSetFreeIdentityMap
      (guardedLayout G (unaryHoles (nativeSetPredicateExpansion (constructibleTruthRow_typed ha))) separationTemplate))
      (internalSetSubst (ω : V) 0 ∅ f (separationTemplate.guardedValue G (internalSetRelativize G q))) :=
  @fromScopedComparisons V _ _ _ _ 1 separationTemplate (@unaryHoles V _ _ _ _ (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)))
    D Γ f (internalSetRelativize G q) c ε A p
    (hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula))
    (fun {_m} σ ↦ unaryHoles_typed (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)) σ)
    free hA hp name (fun {l} {Δ B F C g} σ s ↦ @unaryScopePoint V _ _ _ _ D a q c l Δ B F C g ha hr hq hc σ s)

private theorem binaryHoles_typed (I : NativeSetRelationAssignment (Language.setWithRelations (Language.SingleSetRelation 4)) V)
    {m : ℕ} (σ : Fin 2 → Fin m) : IsInternalSetFormula (ω : V) ((3+m : ℕ) : V) (binaryHoles I σ) := by
  unfold binaryHoles
  exact I.value_formula _

private theorem binaryScopePoint {D a q c : V} {l : ℕ} {Δ B F C g : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (2 : V) q) (hc : internalSetHFDecode c = q) (σ : Fin 2 → Fin l) (s : Scope D c l Δ B F C g) :
    EqIn Δ (internalSetSubst (ω : V) 0 B F (binaryHoles (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)) σ))
      (internalSetSubst (ω : V) 0 C g (internalSetBoundRename σ (internalSetRelativize G q))) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : D ⊆ (ω : V) := fun i hi ↦ (s.free.2.2 i hi).1
  have hRel := hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula)
  let w : Fin 2 → V := fun i ↦ B ‘ ((σ i).val : V)
  have htuple : (fun i ↦ C ‘ ((σ i).val : V)) = ![w 0,w 1] :=
    (funext (fun i ↦ (s.read (σ i)).symm) : (fun i ↦ C ‘ ((σ i).val : V)) = w).trans Matrix.fun_eq_vec_two
  have hL := binaryHoles_subst I σ s.source s.subst
  have hR := (internalSetSubst_boundRename_select σ hRel hD s.target s.free.1).trans
    (congrArg (fun e ↦ internalSetSubst (ω : V) 0 (quoteNativeTuple e) g (internalSetRelativize G q)) htuple)
  exact (congrArg₂ (EqIn Δ) hL hR).mpr (binary ha hr hq s.free (s.atSource (localSlot (σ 0))) (s.atSource (localSlot (σ 1)))
    (s.atSource (paramSlot l 2)) hc s.nameAt)

/-- Both directions of the complete guarded replacement matrix, before
identifying the interpreted surface syntax with its template layout. -/
theorem replacementScope {D Γ f a q c ε A p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (2 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hA : Term A) (hp : Term p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε,A,p]) internalSetFreeIdentityMap
      (guardedLayout G (binaryHoles (nativeSetPredicateExpansion (constructibleTruthRow_typed ha))) replacementTemplate))
      (internalSetSubst (ω : V) 0 ∅ f (replacementTemplate.guardedValue G (internalSetRelativize G q))) :=
  @fromScopedComparisons V _ _ _ _ 2 replacementTemplate (@binaryHoles V _ _ _ _ (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)))
    D Γ f (internalSetRelativize G q) c ε A p
    (hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula))
    (fun {_m} σ ↦ binaryHoles_typed (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)) σ)
    free hA hp name (fun {l} {Δ B F C g} σ s ↦ @binaryScopePoint V _ _ _ _ D a q c l Δ B F C g ha hr hq hc σ s)

end LO.FirstOrder.SetTheory.RankTaggedSchema
