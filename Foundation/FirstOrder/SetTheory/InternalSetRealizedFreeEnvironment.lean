module

public import Foundation.FirstOrder.SetTheory.InternalSetRealizedAssignmentPrepend
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedSchemas

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
namespace RealizedAssignment

/-- Every named entry (including its domain check) remains valid. -/
def extendsEnvironment : Semisentence ℒₛₑₜ 2 :=
  f“v ε. ∀ i ∈ !domain.dfn v, i ∈ !domain.dfn ε ∧ !value.dfn ε i = !value.dfn v i”

def constructibleRange : Semisentence ℒₛₑₜ 1 :=
  f“v. ∀ z ∈ !range.dfn v, !isConstructibleFormula z”

/-- Fill the rest of ω with the empty set. This is a genuine, provable
existence of the environment required by the rank-tagged schemas. -/
theorem zf_totalEnvironment :
    𝗭𝗙 ⊢ ∀⁰* (finiteAssignment ➝ (constructibleRange ➝
      (∃⁰ (projectRuleFormula ![0] nativeSchemaEnvironmentFormula ⋏ projectRuleFormula ![1,0] extendsEnvironment)))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula := ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  have hp {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) (e : Fin m → M) :
    M ⊧/e (projectRuleFormula σ φ) ↔ M ⊧/(e ∘ σ) φ := Semiformula.eval_substs _ _
  have he (e : Fin 2 → M) : M ⊧/e extendsEnvironment ↔
      ∀ i ∈ domain (e 0), i ∈ domain (e 1) ∧ (e 1) ‘ i = (e 0) ‘ i := by simp [extendsEnvironment]
  simp [models_iff,hp,finiteAssignment,constructibleRange,he]
  intro e k hk hv hL
  let v := e 0
  obtain ⟨ε,hε,hd,hg⟩ := replacement_graph_exists_on_of_definableFunction (ω : M) (fun i ↦ v ‘ i)
    (Language.DefinableFunction₂.comp (F := value) (.const v) (.projection 0))
  letI := hε
  have hTotal := isFunction_iff.mp hε
  rw [hd] at hTotal
  have hDom : domain v = k := domain_eq_of_mem_function hv
  have read (i : M) (hi : i ∈ (ω : M)) : ε ‘ i = v ‘ i :=
    value_eq_of_kpair_mem hTotal ((hg i hi _).mpr rfl)
  refine ⟨ε,⟨hTotal,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hiz⟩ := mem_range_iff.mp hz
    have hi := (mem_of_mem_functions hTotal hiz).1
    rw [(hg i hi z).mp hiz]
    by_cases hi' : i ∈ k
    · exact hL _ (value_mem_range hv hi')
    · have hEmpty : v ‘ i = ∅ := by
        apply isEmpty_iff_eq_empty.mp
        intro t ht
        obtain ⟨_,y,_,hiy⟩ := mem_sep_iff.mp ht
        exact hi' (hDom ▸ mem_domain_iff.mpr ⟨y,hiy⟩)
      rw [hEmpty]; exact isConstructible_empty
  · intro i hi
    have hiω := IsOrdinal.ω.transitive _ hk _ (hDom ▸ hi)
    exact ⟨hd.symm ▸ hiω,read i hiω⟩

local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

private theorem expanded_extend :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀⁰*
      (proj (![1,2] : Fin 2 → Fin 3) (extendsEnvironment.lMap ι) ➝
        (proj ![0,1] (test rankMarkerNumeral) ➝ proj ![0,2] (test rankMarkerNumeral))) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have hp {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence L n) (e : Fin m → M) :
      Semiformula.Eval s e Empty.elim (proj σ φ) ↔ Semiformula.Eval s (e ∘ σ) Empty.elim φ := Semiformula.eval_substs _ _
  have he (e : Fin 2 → M) : M ⊧/e extendsEnvironment ↔
      ∀ i ∈ domain (e 0), i ∈ domain (e 1) ∧ (e 1) ‘ i = (e 0) ‘ i := by simp [extendsEnvironment]
  simp [models_iff,hp,eval_test hr,he,Semiformula.eval_lMap,hr]
  intro e hE hOld i hi
  obtain ⟨hD,hR⟩ := hOld i hi
  obtain ⟨hd,hRead⟩ := hE i hD
  exact ⟨hd,hR.trans hRead.symm⟩

end RealizedAssignment

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
namespace InternalSetRealizedAssignment
open RealizedAssignment

/-- A free assignment may have domain ω although the schema only mentions
a bounded finite prefix of variables. No proof on the unused tail is needed. -/
theorem extend_environment {Γ n b v ε : V} (h : InternalSetRealizedAssignment Γ n b v)
    (hε : IsInternalSetTerm (ω : V) 0 ε)
    (hE : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![v,ε]) extendsEnvironment) Γ)) :
    InternalSetRealizedAssignment Γ n b ε := by
  refine ⟨h.1,h.2.1,h.2.2.1,hε,?_⟩
  intro i hi
  let D := quoteSetSemisentence (V := V) (⊤ : Semisentence ℒₛₑₜ 2)
  have hD : IsInternalSetFormula (∅ : V) (2 : V) D := isInternalSetFormula_quoteSetSemisentence _ _
  let P := @rankMarkerBodies V D D (internalSetCodeName i)
  let typed {r : ℕ} (j : RankMarkerSlots r) := rankMarkerBodies_typed hD hD (internalSetCodeName_formula i) j
  let I := nativeSetExpansion P typed
  have hn : I.value (rankMarkerNumeral : SyntacticSemiformula (Language.setWithRelations RankMarkerSlots) 1) = internalSetCodeName i := by
    change internalSetPredicateCall (ω : V) (1 : V) (internalSetCodeName i) _ = _
    apply (congrArg (internalSetPredicateCall (ω : V) (1 : V) _) ?_).trans
      (internalSetPredicateCall_boundIdentity (internalSetCodeName_formula i))
    funext a; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) a
  let W : Fin 3 → V := ![b ‘ i,v,ε]
  have hW : ∀ j, IsInternalSetTerm (ω : V) 0 (W j) := by simpa [W,Fin.forall_fin_succ] using And.intro (h.term hi) (And.intro h.2.2.2.1 hε)
  have HH := expandedSetZFTheory_replay P typed expanded_extend
  have H := I.apply_ruleInstance _ (HH.weaken (h.1.insert (isInternalSetSequent_singleton_iff.mp HH.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))) (quoteNativeTuple_mem_function W (fun j ↦ mem_internalSetTerms.mpr (hW j)))
  rw [I.ruleInstance_imp,I.ruleInstance_imp] at H
  have pr (a d : Fin 3) (φ : Semisentence (Language.setWithRelations RankMarkerSlots) 2) :
      I.ruleInstance (quoteNativeTuple W) (proj ![a,d] φ) = I.ruleInstance (quoteNativeTuple ![W a,W d]) φ := by
    have hh : ∀ j, IsInternalSetTerm (ω : V) 0 ((![W a,W d] : Fin 2 → V) j) := by simpa [Fin.forall_fin_succ] using And.intro (hW a) (hW d)
    apply I.ruleInstance_project _ _ (quoteNativeTuple_mem_function _ (fun j ↦ mem_internalSetTerms.mpr (hW j)))
      (quoteNativeTuple_mem_function _ (fun j ↦ mem_internalSetTerms.mpr (hh j)))
    intro j; rw [quoteNativeTuple_value,quoteNativeTuple_value]; exact Fin.cases rfl (fun k ↦ Fin.cases rfl (fun l ↦ l.elim0) k) j
  rw [pr,pr,pr,nativeSetExpansion_ruleInstance_pure P typed,ruleInstance_test P typed _ hn,ruleInstance_test P typed _ hn] at H
  exact (H.modusPonens_context hE).modusPonens_context (h.2.2.2.2 i hi)

end InternalSetRealizedAssignment

namespace InternalSetRealizedAssignment
open RealizedAssignment

/-- Open an actual total constructible free environment for a realized
finite parameter prefix. Its value at the fresh eigenvariable is confined
to the premise; neither the original context nor the result has a name for it. -/
theorem with_free_environment {Γ n b v goal : V} (h : InternalSetRealizedAssignment Γ n b v)
    (hg : IsInternalSetOpenFormula goal)
    (finite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![v]) finiteAssignment) Γ))
    (constructible : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![v]) constructibleRange) Γ))
    (useEnv : ∀ Δ : V, IsInternalSetSequent Δ → internalSetShiftSequent Γ ⊆ Δ →
      InternalSetRealizedAssignment Δ n (internalSetFreeShiftTuple b) (internalSetFvar 0) →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert
        (nativeRuleInstance (quoteNativeTuple ![internalSetFvar 0]) nativeSchemaEnvironmentFormula) Δ) →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticShift goal) Δ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert goal Γ) := by
  let W : Fin 1 → V := ![v]
  have hv := h.2.2.2.1
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by simpa [W] using hv
  let φ := projectRuleFormula (![0] : Fin 1 → Fin 2) nativeSchemaEnvironmentFormula ⋏
    projectRuleFormula ![1,0] extendsEnvironment
  have hR := nativeZFRule_replay _ zf_totalEnvironment h.1 (quoteNativeTuple_mem_function W (fun i ↦ mem_internalSetTerms.mpr (hW i)))
  rw [nativeRuleInstance_imp,nativeRuleInstance_imp] at hR
  have hEx := (hR.modusPonens_context finite).modusPonens_context constructible
  change InternalSetTaitProvable _ (insert (nativeRuleInstance (quoteNativeTuple W) (∃⁰ φ)) Γ) at hEx
  rw [native_rule_at_eq W hW] at hEx
  apply elim_exists_at W hW φ h.1 hg hEx
  dsimp only []
  intro g
  let e := internalSetFvar (0 : V)
  let y := e :> fun i ↦ internalSetTermFreeShift (W i)
  let Δ := insert (internalSetNeg (nativeRuleAt y φ)) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := g.sequent.subset (show Δ ⊆ insert _ Δ by intro x hx; exact mem_insert.mpr (.inr hx))
  have hsub : internalSetShiftSequent Γ ⊆ Δ := fun x hx ↦ mem_insert.mpr (.inr hx)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hy : ∀ j, IsInternalSetTerm (ω : V) 0 (y j) := Fin.cases he (fun j ↦ (hW j).termFreeShift)
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Δ) at g
  rw [nativeRuleInstance_and] at g
  have H₁ := g.and_elim_left_context
  have H₂ := g.and_elim_right_context
  change InternalSetTaitProvable _ (insert (nativeRuleAt y (projectRuleFormula _ _)) Δ) at H₁ H₂
  rw [nativeRuleAt_project y hy] at H₁ H₂
  have h1 : y ∘ (![0] : Fin 1 → Fin 2) = ![e] := Matrix.fun_eq_vec_one
  have h2 : y ∘ (![1,0] : Fin 2 → Fin 2) = ![internalSetTermFreeShift v,e] := Matrix.fun_eq_vec_two
  rw [h1,← native_rule_at_eq _ (by simpa)] at H₁
  rw [h2,← native_rule_at_eq _ (by simpa [Fin.forall_fin_succ] using And.intro hv.termFreeShift he)] at H₂
  exact useEnv Δ hΔ hsub ((h.shift.weaken hΔ hsub).extend_environment he H₂) H₁

end InternalSetRealizedAssignment
end LO.FirstOrder.SetTheory
