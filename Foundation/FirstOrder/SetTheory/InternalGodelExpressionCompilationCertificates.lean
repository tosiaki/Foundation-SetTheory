module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionRowsBounded
public import Foundation.FirstOrder.SetTheory.NativeFiniteCertificateBounds
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The literal bounded matrix with one witness W for the actual request
X,c,n,t,p,y. Each child row and primitive execution is checked. -/
def boundedInternalGodelBodyCompileWitness : Semisentence ℒₛₑₜ 7 :=
  boundedInternalGodelHistoryWitness boundedInternalGodelCompilationCallCertificate

theorem boundedInternalGodelBodyCompileWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelBodyCompileWitness :=
  boundedInternalGodelHistoryWitness_membershipBounded
    boundedInternalGodelCompilationCallCertificate_membershipBounded

def internalGodelBodyCompileVerifier : Semisentence ℒₛₑₜ 6 :=
  internalGodelHistoryVerifier boundedInternalGodelCompilationCallCertificate

theorem internalGodelBodyCompileVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelBodyCompileVerifier :=
  internalGodelHistoryVerifier_sigmaOne boundedInternalGodelCompilationCallCertificate_membershipBounded

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The output is the result of the actual reference compiler, not just
some equivalent formula. No typed-input premise is needed for soundness. -/
theorem boundedInternalGodelBodyCompileWitness_sound {X c n t p y W : V}
    (h : V ⊧/![X,c,n,t,p,y,W] boundedInternalGodelBodyCompileWitness) :
    y = internalGodelBodyCompile X c n t p := by
  obtain ⟨H,hH,C,hRoot,hRows⟩ :=
    boundedInternalGodelHistoryWitness_unpack boundedInternalGodelCompilationCallCertificate h
  have hHist : IsInternalGodelExpressionCallHistory X H := by
    intro r hr
    obtain ⟨a,m,u,q,z,he,hStored⟩ := hRows r hr
    obtain ⟨L,_hL,hLocal⟩ :=
      (eval_boundedInternalGodelCompilationCallCertificate_iff ![X,H,a,m,u,q,z,C]).mp hStored
    have hmem : internalGodelExpressionCall a m u q z ∈ H := by
      rw [show internalGodelExpressionCall a m u q z = r from he.symm]
      exact hr
    exact ⟨a,m,u,q,z,he,boundedInternalGodelCompilationCallRow_sound hH hmem hLocal⟩
  exact internalGodelExpressionCallHistory_value_eq hHist hRoot

private def CompileRowSupport (φ : Semisentence ℒₛₑₜ 8) (X H r C : V) : Prop :=
  ∃ c n t p y, r = internalGodelExpressionCall c n t p y ∧
    V ⊧/![X,H,c,n,t,p,y,C] φ

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem compile_row_support_definable (φ : Semisentence ℒₛₑₜ 8) (X H : V) :
    ℒₛₑₜ-relation[V] (CompileRowSupport φ X H) := by
  unfold CompileRowSupport
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Eq) (.projection 5)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
  · have h : Defined (fun v : Fin 8 → V ↦ V ⊧/v φ) φ := ⟨fun _ ↦ Iff.rfl⟩
    let f : Fin 8 → (Fin 7 → V) → V :=
      ![(fun _ ↦ X),(fun _ ↦ H),(fun v ↦ v 4),(fun v ↦ v 3),
        (fun v ↦ v 2),(fun v ↦ v 1),(fun v ↦ v 0),(fun v ↦ v 6)]
    have hSub := Language.Definable.substitution (f := f)
      h.to_definable (by
        intro i
        exact Fin.cases (.const X) (fun i ↦ Fin.cases (.const H) (fun i ↦
          Fin.cases (.projection 4) (fun i ↦ Fin.cases (.projection 3) (fun i ↦
            Fin.cases (.projection 2) (fun i ↦ Fin.cases (.projection 1) (fun i ↦
              Fin.cases (.projection 0) (fun i ↦ Fin.cases (.projection 6)
                (fun j ↦ Fin.elim0 j) i) i) i) i) i) i) i) i)
    apply hSub.of_iff
    intro v
    change (V ⊧/![X,H,v 4,v 3,v 2,v 1,v 0,v 6] φ) ↔ (V ⊧/(fun i ↦ f i v) φ)
    have hEnv : (fun i ↦ f i v) = ![X,H,v 4,v 3,v 2,v 1,v 0,v 6] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

private theorem compile_row_support_complete {k X H : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hH : H ∈ cumulativeHierarchy (ω : V))
    (hHist : IsInternalGodelExpressionTypedCallHistory k X H) :
    ∀ r ∈ H, ∃ C ∈ cumulativeHierarchy (ω : V),
      CompileRowSupport boundedInternalGodelCompilationCallRow X H r C := by
  intro r hr
  obtain ⟨c,n,t,p,y,he,⟨_hState,hCases⟩,hc,ht,hp⟩ := hHist r hr
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  suffices ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,H,c,n,t,p,y,C] boundedInternalGodelCompilationCallRow by
    obtain ⟨C,hC,hLocal⟩ := this
    exact ⟨C,hC,c,n,t,p,y,he,hLocal⟩
  rcases hCases with ⟨i,rfl,rfl⟩ | ⟨o,a,b,Q,ho,rfl,hB,hA⟩ | ⟨o,a,ho,rfl,hA⟩
  · have hi : i ∈ k := (isInternalGodelExpression_var_iff.mp hc).2
    have hiHF := mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive k hc.arity_mem_omega i hi)
    have hTerm : IsInternalSetTerm X n (t ‘ i) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    obtain ⟨C,hC,hV⟩ := exists_hf_boundedInternalGodelVariableCallRow hX hH hiHF hTerm hp
    exact ⟨C,hC,(eval_boundedInternalGodelCompilationCallRow_iff _).mpr (.inl hV)⟩
  · obtain ⟨C,hC,hV⟩ := exists_hf_boundedInternalGodelBinaryCallRow ho hX hn hp hH hB hA
    exact ⟨C,hC,(eval_boundedInternalGodelCompilationCallRow_iff _).mpr (.inr (.inl hV))⟩
  · obtain ⟨C,hC,hV⟩ := exists_hf_boundedInternalGodelUnaryCallRow ho hX hn hp hH hA
    exact ⟨C,hC,(eval_boundedInternalGodelCompilationCallRow_iff _).mpr (.inr (.inr hV))⟩

private theorem compile_row_shared_support {k X H : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hH : H ∈ cumulativeHierarchy (ω : V))
    (hHist : IsInternalGodelExpressionTypedCallHistory k X H) :
    ∃ C ∈ cumulativeHierarchy (ω : V), IsTransitive C ∧ H ∈ C ∧
      V ⊧/![X,H,C] (boundedInternalGodelHistoryRows boundedInternalGodelCompilationCallCertificate) := by
  obtain ⟨L,hL,hAll⟩ := exists_hf_certificate_bound
    (CompileRowSupport boundedInternalGodelCompilationCallRow X H)
    (compile_row_support_definable boundedInternalGodelCompilationCallRow X H)
    (isFinite_of_mem_cumulativeHierarchy_omega hH)
    (compile_row_support_complete hX hH hHist)
  obtain ⟨C,hC,hTrans,hHC,hLC⟩ := exists_hf_expressionCallSupport ![L]
    (Fin.cases hL (fun i ↦ Fin.elim0 i)) hH
  have hSub : L ⊆ C := hTrans.transitive L (hLC 0)
  refine ⟨C,hC,hTrans,hHC,(eval_boundedInternalGodelHistoryRows_iff _ _).mpr ?_⟩
  intro r hr
  obtain ⟨W,hWL,c,n,t,p,y,rfl,hLocal⟩ := hAll r hr
  have hPair {a b : V} (h : (⟨a,b⟩ₖ : V) ∈ C) : a ∈ C ∧ b ∈ C :=
    kpair_components_mem_of_mem_transitive (U := fun x : V ↦ x ∈ C)
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) h
  obtain ⟨hc,hTail⟩ := hPair (hTrans.transitive H hHC _ hr :
    (⟨c,⟨internalGodelBodyCompileState n t p,y⟩ₖ⟩ₖ : V) ∈ C)
  obtain ⟨hs,hy⟩ := hPair hTail
  obtain ⟨hn,hRest⟩ := hPair (show (⟨n,⟨t,p⟩ₖ⟩ₖ : V) ∈ C from hs)
  obtain ⟨ht,hp⟩ := hPair hRest
  exact ⟨c,hc,n,hn,t,ht,p,hp,y,hy,(eval_boundedInternalGodelCallGraph_iff _).mpr
    ⟨hRest,hs,hTail,rfl⟩,
    (eval_boundedInternalGodelCompilationCallCertificate_iff ![X,H,c,n,t,p,y,C]).mpr
      ⟨W,hSub W hWL,hLocal⟩⟩

/-- Every typed request has a literal certificate with one HF checking
object. The history stores only actual calls, including dependent binary
continuations, not a table over syntax states. -/
theorem internalGodelBodyCompile_complete {k X c n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,c,n,t,p,internalGodelBodyCompile X c n t p,W]
        boundedInternalGodelBodyCompileWitness := by
  obtain ⟨H,hH,hHist,hRoot⟩ := exists_hf_internalGodelExpressionTypedCallHistory hc hX ht hp
  obtain ⟨C,hC,hTrans,hHC,hRows⟩ := compile_row_shared_support hX hH hHist
  exact exists_hf_boundedInternalGodelHistoryWitness boundedInternalGodelCompilationCallCertificate hH hC
    hRows (eval_boundedInternalGodelCallIn_of_transitive hTrans hHC hRoot)

theorem internalGodelBodyCompile_eq_iff_hf_bounded_certificate {k X c n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelBodyCompile X c n t p ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X,c,n,t,p,y,W] boundedInternalGodelBodyCompileWitness := by
  constructor
  · rintro rfl
    exact internalGodelBodyCompile_complete hc hX ht hp
  · rintro ⟨W,_hW,h⟩
    exact boundedInternalGodelBodyCompileWitness_sound h

theorem evalInSet_internalGodelBodyCompileVerifier_sound
    {M : V} (hM : IsTransitive M) (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelBodyCompileVerifier →
      e 5 = internalGodelBodyCompile (e 0) (e 1) (e 2) (e 3) (e 4) := by
  intro h
  obtain ⟨W,_hW,hAccept⟩ := (evalInSet_internalGodelHistoryVerifier_iff
    boundedInternalGodelCompilationCallCertificate_membershipBounded hM e he).mp h
  exact boundedInternalGodelBodyCompileWitness_sound hAccept

theorem evalInSet_internalGodelBodyCompileVerifier_of_hf_subset {M k : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 6 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression k (e 1))
    (hX : e 0 ∈ cumulativeHierarchy (ω : V)) (ht : e 3 ∈ internalSetTerms (e 0) (e 2) ^ k)
    (hp : IsInternalBoundedFormula (e 0) (succ (e 2)) (e 4)) :
    evalInSet M e Empty.elim internalGodelBodyCompileVerifier ↔
      e 5 = internalGodelBodyCompile (e 0) (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · exact evalInSet_internalGodelBodyCompileVerifier_sound hM e he
  · intro h
    obtain ⟨W,hW,hAccept⟩ := (internalGodelBodyCompile_eq_iff_hf_bounded_certificate hc hX ht hp _).mp h
    exact (evalInSet_internalGodelHistoryVerifier_iff
      boundedInternalGodelCompilationCallCertificate_membershipBounded hM e he).mpr
      ⟨W,hHF W hW,hAccept⟩

end LO.FirstOrder.SetTheory
