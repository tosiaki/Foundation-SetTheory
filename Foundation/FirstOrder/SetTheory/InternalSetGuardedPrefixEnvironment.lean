module

public import Foundation.FirstOrder.SetTheory.InternalSetConstructiblePrefixStep
public import Foundation.FirstOrder.SetTheory.ConstructibleGuardedMatrixConsistency

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
namespace GuardedPrefix
open RealizedAssignment
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def slotProof (φ : Semisentence ℒₛₑₜ 1) (Γ v : V) : Prop :=
  InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst v (quoteSetSemisentence φ)) Γ)

instance slotProof.definable (φ : Semisentence ℒₛₑₜ 1) : ℒₛₑₜ-relation[V] (slotProof φ) :=
  Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const internalSetZFAxioms)
    (Language.DefinableFunction₂.comp (F := insert) (Language.DefinableFunction₂.comp (F := internalSetSyntacticSubst)
      (.projection 1) (.const (quoteSetSemisentence φ))) (.projection 0))

theorem slotProof_iff {Γ v : V} (φ : Semisentence ℒₛₑₜ 1) (hv : IsInternalSetTerm (ω : V) 0 v) :
    slotProof φ Γ v ↔ InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v] φ) Γ) := by
  unfold slotProof
  rw [internalSetSyntacticSubst_eq_quoteAssignment hv]
  rfl

def termGuards (Γ n b : V) : Prop := ∀ i ∈ n, slotProof isConstructibleFormula Γ (b ‘ i)

instance termGuards.definable : ℒₛₑₜ-relation₃[V] termGuards := by unfold termGuards; definability

/-- A conservative eigencontext in which a finite tuple is realized by a single open term. -/
def Assembled (Γ n b : V) : Prop :=
  ∃ Δ σ v : V, IsConservativeEigenContext Γ Δ σ ∧ InternalSetRealizedAssignment Δ n (nativeOpenTupleAction σ b) v ∧
    slotProof finiteAssignment Δ v ∧ slotProof constructibleRange Δ v

instance Assembled.definable : ℒₛₑₜ-relation₃[V] Assembled := by
  unfold Assembled
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (P := IsConservativeEigenContext) (.projection 3) (.projection 2) (.projection 1)
  apply Language.Definable.and
  · exact Language.DefinableRel₄.comp (P := InternalSetRealizedAssignment) (.projection 2) (.projection 4)
      (Language.DefinableFunction₃.comp (F := internalSetTermSubstMap) (.const ∅) (.projection 1) (.projection 5)) (.projection 0)
  apply Language.Definable.and <;> exact Language.DefinableRel.comp (.projection 2) (.projection 0)

private theorem base {Γ b : V} (hΓ : IsInternalSetSequent Γ) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (0 : V)) :
    Assembled Γ 0 b := by
  let W : Fin 0 → V := ![]
  have hw : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := fun i ↦ i.elim0
  have H : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt W (∃⁰ prefixSeed)) Γ) :=
    nativeZFRule_replay _ zf_prefixSeed hΓ (quoteInternalAssignment_valid W (fun i ↦ mem_internalSetTerms.mpr (hw i))).2
  let e := internalSetFvar (0 : V)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  obtain ⟨ctx,hp⟩ := (IsConservativeEigenContext.refl hΓ).open_exists W hw prefixSeed H
  let Δ := insert (internalSetNeg (nativeRuleAt (e :> fun i ↦ internalSetTermFreeShift (W i)) prefixSeed)) (internalSetShiftSequent Γ)
  have ey : (e :> fun i ↦ internalSetTermFreeShift (W i)) = ![e] := Matrix.fun_eq_vec_one
  change InternalSetTaitProvable _ (insert (nativeRuleAt (e :> fun i ↦ internalSetTermFreeShift (W i)) prefixSeed) Δ) at hp
  rw [ey] at hp
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Δ) at hp
  rw [nativeRuleInstance_and] at hp
  exact ⟨_,_,e,ctx,⟨ctx.2.1,zero_mem_ω,ctx.tuple_typed hb,he,fun _ hi ↦ (not_mem_empty hi).elim⟩,
    (slotProof_iff _ he).mpr hp.and_elim_left_context,(slotProof_iff _ he).mpr hp.and_elim_right_context⟩

private theorem step {Γ n b t : V} (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm (ω : V) 0 t)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hc : slotProof isConstructibleFormula Γ t)
    (a : Assembled Γ n b) : Assembled Γ (succ n) (internalSetBoundCons n t b) := by
  obtain ⟨Δ,σ,v,ctx,hOld,hF,hR⟩ := a
  let t' := nativeOpenTermAction σ t
  have ht' := ctx.term_typed ht
  have hv := hOld.2.2.2.1
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  have hC := (ctx.2.2.2 _ ((hG.mono_free (empty_subset _)).syntacticSubst ht)).mp hc
  rw [ctx.action_unary hG ht] at hC
  have hf := (slotProof_iff _ hv).mp hF
  have hr := (slotProof_iff _ hv).mp hR
  have hEx := native_prefixStep ht' hv ctx.2.1 hC hf hr
  let W : Fin 2 → V := ![t',v]
  have hW : ∀ j, IsInternalSetTerm (ω : V) 0 (W j) := by simpa [W,Fin.forall_fin_succ] using And.intro ht' hv
  let e := internalSetFvar (0 : V)
  let y := e :> fun i ↦ internalSetTermFreeShift (W i)
  let Θ := insert (internalSetNeg (nativeRuleAt y prefixStep)) (internalSetShiftSequent Δ)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  obtain ⟨ctx',H⟩ := ctx.open_exists W hW prefixStep hEx
  have hΘ : IsInternalSetSequent Θ := ctx'.2.1
  have sub : internalSetShiftSequent Δ ⊆ Θ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  have hs := hOld.shift.weaken hΘ sub
  have hf' := ctx_shift_at ![v] (by simpa) finiteAssignment hΘ sub hf
  have ev : (fun j ↦ internalSetTermFreeShift ((![v] : Fin 1 → V) j)) = ![internalSetTermFreeShift v] := Matrix.fun_eq_vec_one
  rw [ev,← native_rule_at_eq _ (by simpa using hv.termFreeShift)] at hf'
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Θ) at H
  rw [nativeRuleInstance_and] at H
  have graph := H.and_elim_left_context
  have rangeProof := H.and_elim_right_context
  have hy : ∀ j, IsInternalSetTerm (ω : V) 0 (y j) := Fin.cases he (fun i ↦ (hW i).termFreeShift)
  have ey : y = ![e,internalSetTermFreeShift t',internalSetTermFreeShift v] := Matrix.fun_eq_vec_three
  change InternalSetTaitProvable _ (insert (nativeRuleAt y internalSetIntrinsicPrepend.dfn) Θ) at graph
  rw [← native_rule_at_eq y hy,ey] at graph
  obtain ⟨next,hnF⟩ := hs.prepend_graph ht'.termFreeShift he hf' graph
  change InternalSetTaitProvable _ (insert (nativeRuleAt y (projectRuleFormula _ constructibleRange)) Θ) at rangeProof
  rw [nativeRuleAt_project y hy,show y ∘ (![0] : Fin 1 → Fin 3) = ![e] from Matrix.fun_eq_vec_one] at rangeProof
  rw [native_rule_at_eq _ (by simpa)] at hnF
  refine ⟨Θ,_,e,ctx',?_,(slotProof_iff _ he).mpr hnF,(slotProof_iff _ he).mpr rangeProof⟩
  rw [ctx.shifted_cons hn ht hb]
  exact next

/-- Native-length assembly; b need not be a quotation and there is no external
enumeration of its free labels or of the contextual constructibility proofs. -/
theorem assemble {Γ n b : V} (hΓ : IsInternalSetSequent Γ) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hGuards : termGuards Γ n b) : Assembled Γ n b := by
  let R := fun k : V ↦ ∀ a : V, a ∈ internalSetTerms (ω : V) (0 : V) ^ k → termGuards Γ k a → Assembled Γ k a
  have hR : ℒₛₑₜ-predicate[V] R := by unfold R; definability
  have H : ∀ k ∈ (ω : V), R k := by
    apply naturalNumber_induction (P := R) hR
    · exact fun a ha _ ↦ base hΓ ha
    · intro k hk ih a ha hG
      letI := IsOrdinal.nat hk
      obtain ⟨t,ht,b,hb,rfl⟩ := (show IsInternalAssignment (internalSetTerms (ω : V) 0) (succ k) a from ⟨ω_succ_closed hk,ha⟩).exists_prepend hk
      have h0 := hG (0 : V) (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k,mem_succ_self k⟩)
      rw [assignmentPrepend_zero hb ht] at h0
      apply step hk (mem_internalSetTerms.mp ht) hb.2 h0
      apply ih b hb.2
      intro i hi
      letI := IsOrdinal.of_mem hi
      have hh := hG (succ i) (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi)))
      rwa [assignmentPrepend_succ hb ht hi] at hh
  exact H n hn b hb hGuards

/-- Exactly the negative guard-prefix assumptions in the native schema matrix.
A term can occur more than once; only the named free variables must lie below k. -/
theorem assemble_in_guardPrefix {k n b : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hs : ∀ i ∈ n, ∃ j ∈ k, b ‘ i = internalSetFvar j) :
    Assembled (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k) n b := by
  let G := quoteSetSemisentence (V := V) isConstructibleFormula
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  have hΓ := internalSetGuardPrefix_sequent hG hk
  apply assemble hΓ hn hb
  intro i hi
  obtain ⟨j,hj,he⟩ := hs i hi
  rw [he]
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar j) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,IsOrdinal.ω.transitive _ hk _ hj⟩
  exact internalSetTaitProvable_closed (p := internalSetSyntacticSubst (internalSetFvar j) G)
    (hΓ.insert ((hG.mono_free (empty_subset _)).syntacticSubst ht))
    (mem_insert.mpr (.inl rfl)) (mem_insert.mpr (.inr (internalSetGuardAt_mem_guardPrefix G hj)))

end GuardedPrefix

namespace GuardedPrefix
open RealizedAssignment
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A genuine total free environment in a conservative extension of the
original guarded context. Reads match *all* members of the internal tuple;
every proof about transported old formulas can be taken back to Γ. -/
theorem Assembled.total {Γ n b : V} (a : Assembled Γ n b) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    ∃ Θ τ e : V, IsConservativeEigenContext Γ Θ τ ∧ InternalSetRealizedAssignment Θ n (nativeOpenTupleAction τ b) e ∧
      slotProof nativeSchemaEnvironmentFormula Θ e := by
  obtain ⟨Δ,σ,v,ctx,h,hF,hR⟩ := a
  let W : Fin 1 → V := ![v]
  have hv := h.2.2.2.1
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by simpa [W] using hv
  let φ := projectRuleFormula (![0] : Fin 1 → Fin 2) nativeSchemaEnvironmentFormula ⋏ projectRuleFormula ![1,0] extendsEnvironment
  have H := nativeZFRule_replay _ zf_totalEnvironment h.1 (quoteInternalAssignment_valid W (fun i ↦ mem_internalSetTerms.mpr (hW i))).2
  rw [nativeRuleInstance_imp,nativeRuleInstance_imp] at H
  have hEx := (H.modusPonens_context ((slotProof_iff _ hv).mp hF)).modusPonens_context ((slotProof_iff _ hv).mp hR)
  let e := internalSetFvar (0 : V)
  let y := e :> fun i ↦ internalSetTermFreeShift (W i)
  let Θ := insert (internalSetNeg (nativeRuleAt y φ)) (internalSetShiftSequent Δ)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) := Fin.cases he (fun j ↦ (hW j).termFreeShift)
  obtain ⟨ctx',g⟩ := ctx.open_exists W hW φ hEx
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Θ) at g
  rw [nativeRuleInstance_and] at g
  have hEnv := g.and_elim_left_context
  have hExt := g.and_elim_right_context
  change InternalSetTaitProvable _ (insert (nativeRuleAt y (projectRuleFormula _ _)) Θ) at hEnv hExt
  rw [nativeRuleAt_project y hy,show y ∘ (![0] : Fin 1 → Fin 2) = ![e] from Matrix.fun_eq_vec_one] at hEnv
  rw [nativeRuleAt_project y hy,show y ∘ (![1,0] : Fin 2 → Fin 2) = ![internalSetTermFreeShift v,e] from Matrix.fun_eq_vec_two,
    ← native_rule_at_eq _ (by simpa [Fin.forall_fin_succ] using And.intro hv.termFreeShift he)] at hExt
  have hs : internalSetShiftSequent Δ ⊆ Θ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  have hr := (h.shift.weaken ctx'.2.1 hs).extend_environment he hExt
  refine ⟨Θ,_,e,ctx',?_,(slotProof_iff _ he).mpr hEnv⟩
  have eqTuples : nativeOpenTupleAction (internalSetFreeShiftTuple σ) b = internalSetFreeShiftTuple (nativeOpenTupleAction σ b) := by
    apply nativeFunction_eq_of_values (ctx'.tuple_typed hb) (internalSetFreeShiftTuple_mem_function (ctx.tuple_typed hb))
    intro i hi
    have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
    rw [IsConservativeEigenContext.tuple_value hb hi,internalSetFreeShiftTuple_value (ctx.tuple_typed hb) hi,
      IsConservativeEigenContext.tuple_value hb hi,ctx.shift_term ht]
  rwa [eqTuples]

/-- In the actual guard-prefix context, the resulting environment realizes
the old free names on their entire native initial segment. Thus the tuple in
the conclusion is literally the restriction of the context's renaming map. -/
theorem total_in_guardPrefix {k : V} (hk : k ∈ (ω : V)) :
    let Γ := internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k
    ∃ Θ τ e : V, IsConservativeEigenContext Γ Θ τ ∧ InternalSetRealizedAssignment Θ k (τ ↾ k) e ∧
      slotProof nativeSchemaEnvironmentFormula Θ e := by
  let B := (internalSetFreeIdentityMap : V) ↾ k
  have hs : k ⊆ (ω : V) := fun i hi ↦ IsOrdinal.ω.transitive _ hk i hi
  have res {f A : V} (hf : f ∈ A ^ (ω : V)) {i : V} (hi : i ∈ k) : (f ↾ k) ‘ i = f ‘ i := by
    obtain ⟨y,_,hiy⟩ := exists_of_mem_function hf i (hs i hi)
    exact (value_eq_of_kpair_mem (restrict_mem_function_of_subset hf hs) (kpair_mem_restrict_iff.mpr ⟨hiy,hi⟩)).trans
      (value_eq_of_kpair_mem hf hiy).symm
  have hb := restrict_mem_function_of_subset (internalSetFreeIdentityMap_mem_function (V := V)) hs
  have read (i : V) (hi : i ∈ k) : B ‘ i = internalSetFvar i :=
    (res internalSetFreeIdentityMap_mem_function hi).trans (internalSetFreeIdentityMap_value (hs i hi))
  obtain ⟨Θ,τ,e,ctx,hE,hF⟩ := (assemble_in_guardPrefix hk hk hb (fun i hi ↦ ⟨i,hi,read i hi⟩)).total hb
  refine ⟨Θ,τ,e,ctx,?_,hF⟩
  have heq : nativeOpenTupleAction τ B = τ ↾ k := by
    apply nativeFunction_eq_of_values (ctx.tuple_typed hb) (restrict_mem_function_of_subset ctx.2.2.1 hs)
    intro i hi
    rw [IsConservativeEigenContext.tuple_value hb hi,read i hi,res ctx.2.2.1 hi]
    exact internalSetTermSubst_fvar ∅ τ i
  exact heq ▸ hE

/-- Discharge the auxiliary environment and all auxiliary eigenvariables,
returning an actual native proof of the original guarded open goal. -/
theorem prove_from_total {k p : V} (hk : k ∈ (ω : V)) (hp : IsInternalSetOpenFormula p)
    (h : ∀ Θ τ e : V, IsConservativeEigenContext (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k) Θ τ →
      InternalSetRealizedAssignment Θ k (τ ↾ k) e → slotProof nativeSchemaEnvironmentFormula Θ e →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeOpenAction τ p) Θ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert p (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k)) := by
  obtain ⟨Θ,τ,e,ctx,real,env⟩ := total_in_guardPrefix hk
  exact (ctx.2.2.2 p hp).mpr (h Θ τ e ctx real env)

end GuardedPrefix
end LO.FirstOrder.SetTheory
