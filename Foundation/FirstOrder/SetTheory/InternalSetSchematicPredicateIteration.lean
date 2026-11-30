module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicReplaySentence
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionAgreement
public import Foundation.FirstOrder.SetTheory.OmegaClassIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A native predicate call is independent of the *target* name set as
long as each argument is well typed in both targets. -/
theorem internalSetPredicateCall_eq_of_typed {r : ℕ} {X Y n p : V} {v : Fin r → V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hn : n ∈ (ω : V))
    (hX : ∀ i, IsInternalSetTerm X n (v i)) (hY : ∀ i, IsInternalSetTerm Y n (v i)) :
    internalSetPredicateCall X n p v = internalSetPredicateCall Y n p v := by
  have hx i := mem_internalSetTerms.mpr (hX i)
  have hy i := mem_internalSetTerms.mpr (hY i)
  apply internalSetSubst_eq_of_agree hp hn hn
    (quoteInternalAssignment_valid v hx).2 (quoteInternalAssignment_valid v hy).2
    (IsInternalAssignment.empty _).2 (IsInternalAssignment.empty _).2 (subset_refl _) (subset_refl _)
  · intro j hj
    obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin r j).mp hj
    exact (quoteInternalAssignment_value v hx i).trans (quoteInternalAssignment_value v hy i).symm
  · exact fun _ h ↦ (not_mem_empty h).elim

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem closedTerm_typed {L : Language} [L.Relational] {n : ℕ} (X : V) (t : ClosedSemiterm L n) :
    IsInternalSetTerm X (n : V) (quoteTerm setFuncCode (natCode (V := V))
      (setVariableTerm (Rew.emb (ξ := ℕ) t))) := by
  cases t with
  | bvar i =>
    exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n,(mem_natCast_iff_exists_fin n _).mpr ⟨i,rfl⟩⟩
  | fvar x => exact x.elim
  | func f _ => exact isEmptyElim f

/-- On a parameter-free template the ordinary proof-replay interpreter
produces a parameter-free formula, not just a formula over ω. Its
bound arity is preserved. The input relation bodies can be nonstandard. -/
theorem NativeSetRelationAssignment.value_semisentence_formula {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n : ℕ} (φ : Semisentence L n) :
    IsInternalSetFormula (∅ : V) (n : V) (I.value (φ : SyntacticSemiformula L n)) := by
  have atom {m k : ℕ} (a : L.Rel k) (v : Fin k → ClosedSemiterm L m) :
      IsInternalSetFormula (∅ : V) (m : V) (I.value ((Semiformula.rel a v : Semisentence L m) : SyntacticSemiformula L m)) := by
    change IsInternalSetFormula _ _ (internalSetPredicateCall (ω : V) _ _ _)
    simp only [Function.comp_apply]
    rw [internalSetPredicateCall_eq_of_typed (I.typed a) (ofNat_mem_ω m)
      (fun i ↦ closedTerm_typed (ω : V) (v i)) (fun i ↦ closedTerm_typed (∅ : V) (v i))]
    exact (I.typed a).predicateCall (ofNat_mem_ω m) (fun i ↦ closedTerm_typed (∅ : V) (v i))
  induction φ with
  | rel a v => exact atom a v
  | nrel a v => exact (atom a v).neg
  | verum => exact isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω _)
  | falsum => exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω _)
  | and p q hp hq => exact isInternalSetFormula_and_iff.mpr ⟨hp,hq⟩
  | or p q hp hq => exact isInternalSetFormula_or_iff.mpr ⟨hp,hq⟩
  | all p hp =>
    change IsInternalSetFormula _ _ (I.value (Rew.emb ▹ (∀⁰ p)))
    rw [Rewriting.app_all,Rew.q_emb]
    exact isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω _,hp⟩
  | exs p hp =>
    change IsInternalSetFormula _ _ (I.value (Rew.emb ▹ (∃⁰ p)))
    rw [Rewriting.app_exs,Rew.q_emb]
    exact isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω _,hp⟩

variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- Totalized outside well-formed inputs, so the fixed graph can drive
native ω-recursion without making any choices of output codes. -/
noncomputable def schematicPredicateStep (φ : Semisentence S[r] n) (p : V) : V := by
  classical
  exact if hp : IsInternalSetFormula (∅ : V) (r : V) p then
    (nativeSetPredicateExpansion hp).value (φ : SyntacticSemiformula S[r] n) else ∅

theorem schematicPredicateStep_eq (φ : Semisentence S[r] n) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    schematicPredicateStep φ p = (nativeSetPredicateExpansion hp).value (φ : SyntacticSemiformula S[r] n) := by
  simp [schematicPredicateStep,hp]

theorem schematicPredicateStep_typed (φ : Semisentence S[r] n) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    IsInternalSetFormula (∅ : V) (n : V) (schematicPredicateStep φ p) :=
  schematicPredicateStep_eq φ hp ▸ (nativeSetPredicateExpansion hp).value_semisentence_formula φ

def schematicPredicateStep.dfn (φ : Semisentence S[r] n) : Semisentence ℒₛₑₜ 2 :=
  let G := schematicFormulaGraph (φ : SyntacticSemiformula S[r] n)
  f“q p. (!IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p ∧ !G q p) ∨
    (¬ !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p ∧ q = !isEmpty)”

instance schematicPredicateStep.defined (φ : Semisentence S[r] n) :
    ℒₛₑₜ-function₁[V] (schematicPredicateStep φ) via schematicPredicateStep.dfn φ := by
  refine ⟨fun e ↦ ?_⟩
  have he : e = ![e 0,e 1] := Matrix.fun_eq_vec_two
  rw [he]
  by_cases hp : IsInternalSetFormula (∅ : V) (r : V) (e 1)
  · simp [schematicPredicateStep.dfn,hp,eval_schematicFormulaGraph hp,schematicPredicateStep_eq φ hp]
  · simp [schematicPredicateStep.dfn,hp,schematicPredicateStep]

instance schematicPredicateStep.definable (φ : Semisentence S[r] n) :
    ℒₛₑₜ-function₁[V] (schematicPredicateStep φ) := (schematicPredicateStep.defined φ).to_definable

/-- One graph inside the model, including all its nonstandard natural
indices. Every row is a closed-in-free-names predicate with r arguments. -/
noncomputable def schematicPredicateIteration (φ : Semisentence S[r] r) (p : V) : V :=
  omegaClassIteration (schematicPredicateStep φ) (schematicPredicateStep.definable φ) p

theorem schematicPredicateIteration_spec (φ : Semisentence S[r] r) (p : V) :
    IsOmegaClassIteration (schematicPredicateStep φ) p (schematicPredicateIteration φ p) :=
  omegaClassIteration_spec _ _ _

theorem schematicPredicateIteration_typed (φ : Semisentence S[r] r) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    ∀ k ∈ (ω : V), IsInternalSetFormula (∅ : V) (r : V) (value (schematicPredicateIteration φ p) k) := by
  let g := schematicPredicateIteration φ p
  have hg := schematicPredicateIteration_spec φ p
  change ∀ k ∈ (ω : V), IsInternalSetFormula (∅ : V) (r : V) (g ‘ k)
  apply naturalNumber_induction (P := fun k ↦ IsInternalSetFormula (∅ : V) (r : V) (g ‘ k)) (by definability)
  · simpa only [g,hg.2.2.1] using hp
  · intro k hk ih
    change IsInternalSetFormula _ _ (value (schematicPredicateIteration φ p) (succ k))
    rw [hg.2.2.2 k hk]
    exact schematicPredicateStep_typed φ ih

theorem schematicPredicateIteration_succ (φ : Semisentence S[r] r) {p k : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hk : k ∈ (ω : V)) :
    value (schematicPredicateIteration φ p) (succ k) =
      (nativeSetPredicateExpansion (schematicPredicateIteration_typed φ hp k hk)).value
        (φ : SyntacticSemiformula S[r] r) :=
  ((schematicPredicateIteration_spec φ p).2.2.2 k hk).trans
    (schematicPredicateStep_eq _ (schematicPredicateIteration_typed φ hp k hk))

/-- A parameter-free name for the iteration graph. The graph covers
the actual ω of the model, rather than only codes named by numerals. -/
def schematicPredicateIteration.dfn (φ : Semisentence S[r] r) : Semisentence ℒₛₑₜ 2 := f“g p.
  !IsFunction.dfn g ∧ !domain.dfn g = !isω ∧ !value.dfn g (!isEmpty) = p ∧
  ∀ k ∈ !isω, !(schematicPredicateStep.dfn φ) (!value.dfn g (!succ.dfn k)) (!value.dfn g k)”

instance schematicPredicateIteration.defined (φ : Semisentence S[r] r) :
    ℒₛₑₜ-function₁[V] (schematicPredicateIteration φ) via schematicPredicateIteration.dfn φ := by
  refine ⟨fun e ↦ ?_⟩
  have heval : V ⊧/e (schematicPredicateIteration.dfn φ) ↔
      IsOmegaClassIteration (schematicPredicateStep φ) (e 1) (e 0) := by
    simp [schematicPredicateIteration.dfn,IsOmegaClassIteration,show (∅ : V) = 0 from rfl]
  rw [heval]
  exact ⟨fun h ↦ h.unique (schematicPredicateIteration_spec φ (e 1)),
    fun h ↦ h ▸ schematicPredicateIteration_spec φ (e 1)⟩

instance schematicPredicateIteration.definable (φ : Semisentence S[r] r) :
    ℒₛₑₜ-function₁[V] (schematicPredicateIteration φ) := (schematicPredicateIteration.defined φ).to_definable

/-- Actual object-level ZF uniformity, available to proof replay. All
inputs and every index of the iteration are native (not metatheoretic). -/
def schematicPredicateIterationSentence (φ : Semisentence S[r] r) : Sentence ℒₛₑₜ :=
  let G := schematicFormulaGraph (φ : SyntacticSemiformula S[r] r)
  f“∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p →
    ∃ g, !(schematicPredicateIteration.dfn φ) g p ∧ ∀ k ∈ !isω,
      !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) (!value.dfn g k) ∧
      !G (!value.dfn g (!succ.dfn k)) (!value.dfn g k)”

theorem zf_proves_schematicPredicateIterationSentence (φ : Semisentence S[r] r) :
    𝗭𝗙 ⊢ schematicPredicateIterationSentence φ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,schematicPredicateIterationSentence]
  intro p hp k hk
  have h := schematicPredicateIteration_typed φ hp k hk
  exact ⟨h,(eval_schematicFormulaGraph h _ _).mpr (schematicPredicateIteration_succ φ hp hk)⟩

theorem nativeZFProvable_schematicPredicateIterationSentence (φ : Semisentence S[r] r) :
    InternalSetZFProvable (quoteSetSentence (V := V) (schematicPredicateIterationSentence φ)) :=
  internalSetZFProvable_of_provable (zf_proves_schematicPredicateIterationSentence φ)

end LO.FirstOrder.SetTheory
