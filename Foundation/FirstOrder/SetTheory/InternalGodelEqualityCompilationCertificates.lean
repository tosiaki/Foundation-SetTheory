module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionCompilationCertificates
public import Foundation.FirstOrder.SetTheory.InternalGodelParameterInputCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetCarrierTranslationCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorGraphCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetPairEnumerationCertificates
import Mathlib.Tactic.FinCases

/- Actual finite request histories certify each recursive body call;
no HF bound on the reference compiler's whole syntax-state table is used. -/

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Registers z,o,X,N,b0,b1,r,t,s,inner,CT,CS,WD,WC followed by q,n,c,d,W.
Every source-building step is literal. CT/CS/WD/WC are retained inner
witnesses, not enlarged when the outer container W grows. -/
def boundedInternalGodelEqualityCompileCore : Semisentence ℒₛₑₜ 19 :=
  boundedNumeralGraph 0 #0 ⋏ boundedNumeralGraph 1 #1 ⋏
    boundedInsertGraph #2 #0 #0 ⋏ boundedInsertGraph #3 #15 #15 ⋏
    boundedTaggedKPairGraph 0 #4 #0 ⋏ boundedTaggedKPairGraph 0 #5 #1 ⋏
    boundedInternalSetRelGraph #6 #0 #5 #4 ⋏
    boundedInternalGodelParameterInputTermsWitness.subst ![#7,#15,#10] ⋏
    boundedInternalSetShiftMapContainerWitness.subst ![#8,#2,#15,#7,#11] ⋏
    boundedInternalGodelBodyCompileWitness.subst ![#2,#17,#3,#8,#6,#9,#12] ⋏
    boundedInternalGodelBodyCompileWitness.subst ![#2,#16,#15,#7,#9,#14,#13]

theorem boundedInternalGodelEqualityCompileCore_membershipBounded :
    IsMembershipBounded boundedInternalGodelEqualityCompileCore :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
              (.and (boundedInternalSetRelGraph_membershipBounded _ _ _ _)
                (.and (boundedInternalGodelParameterInputTermsWitness_membershipBounded.subst _)
                  (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
                    (.and (boundedInternalGodelBodyCompileWitness_membershipBounded.subst _)
                      (boundedInternalGodelBodyCompileWitness_membershipBounded.subst _))))))))))

/-- Named full ambient-output equality syntax production.
Arguments q,n,c,d,W. This is not carrier-relative trace comparison. -/
def boundedInternalGodelEqualityCompileWitness : Semisentence ℒₛₑₜ 5 :=
  boundedWitnessBlock 14 #4 boundedInternalGodelEqualityCompileCore

theorem boundedInternalGodelEqualityCompileWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelEqualityCompileWitness :=
  boundedWitnessBlock_membershipBounded _
    boundedInternalGodelEqualityCompileCore_membershipBounded

variable {V : Type*} [SetStructure V]

@[simp] private theorem equality_cert_val_cons {ξ : Type*} {m j : ℕ}
    (t : Semiterm ℒₛₑₜ ξ m) (v : Fin j → Semiterm ℒₛₑₜ ξ m)
    (e : Fin m → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] private theorem equality_cert_val_empty {ξ : Type*} {m : ℕ}
    (e : Fin m → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ m) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalGodelEqualityCompileWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalGodelEqualityCompileWitness ↔
      ∃ w : Fin 14 → V, (∀ i, w i ∈ e 4) ∧
        w 0 = (0 : V) ∧ w 1 = (1 : V) ∧
        w 2 = insert (w 0) (w 0) ∧ w 3 = succ (e 1) ∧
        w 4 = internalSetBvar (w 0) ∧ w 5 = internalSetBvar (w 1) ∧
        w 6 = internalSetRel (w 0) (w 5) (w 4) ∧
        (V ⊧/![w 7,e 1,w 10] boundedInternalGodelParameterInputTermsWitness) ∧
        (V ⊧/![w 8,w 2,e 1,w 7,w 11] boundedInternalSetShiftMapContainerWitness) ∧
        (V ⊧/![w 2,e 3,w 3,w 8,w 6,w 9,w 12] boundedInternalGodelBodyCompileWitness) ∧
        V ⊧/![w 2,e 2,e 1,w 7,w 9,e 0,w 13] boundedInternalGodelBodyCompileWitness := by
  simp only [boundedInternalGodelEqualityCompileWitness,eval_boundedWitnessBlock,
    boundedInternalGodelEqualityCompileCore,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff,eval_boundedTaggedKPairGraph_iff,
    eval_boundedInternalSetRelGraph_iff,Semiformula.eval_substs,
    equality_cert_val_cons,equality_cert_val_empty,Semiterm.val_bvar,
    internalSetBvar,succ]
  rfl

theorem boundedInternalGodelEqualityCompileWitness_mono_support {q n c d C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![q,n,c,d,C] boundedInternalGodelEqualityCompileWitness) :
    V ⊧/![q,n,c,d,D] boundedInternalGodelEqualityCompileWitness := by
  obtain ⟨w,hw,hRest⟩ := (eval_boundedInternalGodelEqualityCompileWitness_iff _).mp h
  exact (eval_boundedInternalGodelEqualityCompileWitness_iff _).mpr
    ⟨w,fun i ↦ hCD _ (hw i),hRest⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Raw soundness checks every emitted syntax object; it assumes no
expression validity, typing, input HF, or semantic equality premise. -/
theorem boundedInternalGodelEqualityCompileWitness_sound {q n c d W : V}
    (h : V ⊧/![q,n,c,d,W] boundedInternalGodelEqualityCompileWitness) :
    q = internalGodelEqualityCompile n c d := by
  obtain ⟨w,_hw,h0,h1,hX,hN,hb0,hb1,hr,ht,hS,hD,hC⟩ :=
    (eval_boundedInternalGodelEqualityCompileWitness_iff _).mp h
  obtain ⟨_hn,htEq⟩ := boundedInternalGodelParameterInputTermsWitness_sound ht
  have hsEq := boundedInternalSetShiftMapContainerWitness_sound hS
  have hdEq := boundedInternalGodelBodyCompileWitness_sound hD
  have hcEq := boundedInternalGodelBodyCompileWitness_sound hC
  have hXEq : w 2 = ({0} : V) := by rw [hX,h0]; ext x; simp [zero_def]
  simp only [h0,h1] at hb0 hb1 hr
  simp only [hb0,hb1] at hr
  simp only [hXEq,hN,htEq,hsEq,hdEq,hr] at hcEq
  simpa only [internalGodelEqualityCompile,internalSetNativeMapLift,
    internalSetNativeContext] using hcEq

/-- HF witnesses are obtained for the actual two recursive body calls.
No finite-table or externally standard arity hypothesis occurs. -/
theorem exists_hf_boundedInternalGodelEqualityCompileWitness {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelEqualityCompile n c d,n,c,d,W]
        boundedInternalGodelEqualityCompileWitness := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hN := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have h0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have h1 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 1)
  have hX : ({0} : V) ∈ cumulativeHierarchy (ω : V) := by
    rw [← one_def]
    exact h1
  let t := internalGodelParameterInputTerms n
  let s := internalSetShiftMap ({0} : V) n t
  let atom := internalSetRel (0 : V) (internalSetBvar (1 : V)) (internalSetBvar (0 : V))
  have ht : t ∈ internalSetTerms ({0} : V) n ^ succ n :=
    internalGodelParameterInputTerms_mem_function hn
  have htHF : t ∈ cumulativeHierarchy (ω : V) :=
    internalGodelParameterInputTerms_mem_cumulativeHierarchy_omega hn
  have hs : s ∈ internalSetTerms ({0} : V) (succ n) ^ succ n :=
    internalSetShiftMap_mem_function ht
  have hsHF : s ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hB0 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have hB1 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hAtom : IsInternalBoundedFormula ({0} : V) (succ (succ n)) atom :=
    .rel (by simp) hB1 hB0
  have hNames : ({0} : V) ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ h0
  have hAtomHF : atom ∈ cumulativeHierarchy (ω : V) :=
    hAtom.formula.mem_cumulativeHierarchy_omega_of_free_codes hNames
  let inner := internalGodelBodyCompile ({0} : V) d (succ n) s atom
  have hInner : IsInternalBoundedFormula ({0} : V) (succ n) inner :=
    internalGodelBodyCompile_bounded hd hX hs hAtom
  have hInnerHF : inner ∈ cumulativeHierarchy (ω : V) :=
    internalGodelBodyCompile_mem_cumulativeHierarchy_omega hd hX hs hAtom
  obtain ⟨CT,hCT,hT⟩ := exists_hf_boundedInternalGodelParameterInputTermsWitness hn
  obtain ⟨CS,hCS,hS⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨WD,hWD,hD⟩ := internalGodelBodyCompile_complete hd hX hs hAtom
  obtain ⟨WC,hWC,hC⟩ := internalGodelBodyCompile_complete hc hX ht hInner
  let values : Fin 14 → V :=
    ![0,1,({0} : V),succ n,internalSetBvar 0,internalSetBvar 1,atom,t,s,inner,CT,CS,WD,WC]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0,h1,hX,hN,internalSetBvar_mem_cumulativeHierarchy_omega h0,
      internalSetBvar_mem_cumulativeHierarchy_omega h1,hAtomHF,htHF,hsHF,hInnerHF,
      hCT,hCS,hWD,hWC,fun i ↦ Fin.elim0 i⟩
  obtain ⟨W,hW,hMem,_hSub⟩ := exists_hf_pairEnumerationContainer values
    (![] : Fin 0 → V) hValues (fun i ↦ Fin.elim0 i)
  refine ⟨W,hW,(eval_boundedInternalGodelEqualityCompileWitness_iff _).mpr ?_⟩
  refine ⟨values,hMem,rfl,rfl,?_,rfl,rfl,rfl,rfl,hT,hS,hD,?_⟩
  · ext x
    simp [values,zero_def]
  · simpa only [internalGodelEqualityCompile,internalSetNativeMapLift,
      internalSetNativeContext,t,s,atom,inner] using hC

theorem internalGodelEqualityCompile_eq_iff_hf_bounded_certificate {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) (q : V) :
    q = internalGodelEqualityCompile n c d ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q,n,c,d,W] boundedInternalGodelEqualityCompileWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelEqualityCompileWitness hc hd
  · rintro ⟨W,_hW,h⟩
    exact boundedInternalGodelEqualityCompileWitness_sound h

/-- Registers raw,CE,z,F,C,U,H,T followed by q,n,c,d,W.
The final four objects are the existing carrier-translation certificate,
not a semantic equality test. -/
def boundedInternalGodelSetEqualityCompileCore : Semisentence ℒₛₑₜ 13 :=
  boundedNumeralGraph 0 #2 ⋏ boundedInsertGraph #3 #2 #2 ⋏
    boundedInternalGodelEqualityCompileWitness.subst ![#0,#9,#10,#11,#1] ⋏
    boundedInternalSetCarrierTranslationRoot.subst ![#8,#2,#3,#9,#0,#4,#5,#6,#7]

theorem boundedInternalGodelSetEqualityCompileCore_membershipBounded :
    IsMembershipBounded boundedInternalGodelSetEqualityCompileCore :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedInternalGodelEqualityCompileWitness_membershipBounded.subst _)
        (boundedInternalSetCarrierTranslationRoot_membershipBounded.subst _)))

/-- Carrier-free named full-output equality production, arguments q,n,c,d,W.
No expression value is required to lie in the eventual semantic carrier. -/
def boundedInternalGodelSetEqualityCompileWitness : Semisentence ℒₛₑₜ 5 :=
  boundedWitnessBlock 8 #4 boundedInternalGodelSetEqualityCompileCore

theorem boundedInternalGodelSetEqualityCompileWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSetEqualityCompileWitness :=
  boundedWitnessBlock_membershipBounded _
    boundedInternalGodelSetEqualityCompileCore_membershipBounded

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalGodelSetEqualityCompileWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalGodelSetEqualityCompileWitness ↔
      ∃ w : Fin 8 → V, (∀ i, w i ∈ e 4) ∧
        w 2 = (0 : V) ∧ w 3 = insert (w 2) (w 2) ∧
        (V ⊧/![w 0,e 1,e 2,e 3,w 1] boundedInternalGodelEqualityCompileWitness) ∧
        V ⊧/![e 0,w 2,w 3,e 1,w 0,w 4,w 5,w 6,w 7]
          boundedInternalSetCarrierTranslationRoot := by
  simp only [boundedInternalGodelSetEqualityCompileWitness,eval_boundedWitnessBlock,
    boundedInternalGodelSetEqualityCompileCore,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff,Semiformula.eval_substs,
    equality_cert_val_cons,equality_cert_val_empty,Semiterm.val_bvar]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalGodelSetEqualityCompileWitness_mono_support {q n c d C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![q,n,c,d,C] boundedInternalGodelSetEqualityCompileWitness) :
    V ⊧/![q,n,c,d,D] boundedInternalGodelSetEqualityCompileWitness := by
  obtain ⟨w,hw,hRest⟩ := (eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mp h
  exact (eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mpr
    ⟨w,fun i ↦ hCD _ (hw i),hRest⟩

theorem boundedInternalGodelSetEqualityCompileWitness_sound {q n c d W : V}
    (h : V ⊧/![q,n,c,d,W] boundedInternalGodelSetEqualityCompileWitness) :
    q = internalGodelSetEqualityCompile n c d := by
  obtain ⟨w,_hw,h0,_hF,hEq,hCarrier⟩ :=
    (eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mp h
  have hRaw := boundedInternalGodelEqualityCompileWitness_sound hEq
  obtain ⟨hCert,hLookup⟩ :=
    (eval_boundedInternalSetCarrierTranslationRoot_iff _).mp hCarrier
  have hOut := hCert.correct hLookup
  simpa only [h0,hRaw,internalGodelSetEqualityCompile] using hOut

theorem exists_hf_boundedInternalGodelSetEqualityCompileWitness {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelSetEqualityCompile n c d,n,c,d,W]
        boundedInternalGodelSetEqualityCompileWitness := by
  have h0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have hF : ({0} : V) ∈ cumulativeHierarchy (ω : V) := by
    rw [← one_def]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hNames : ({0} : V) ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ h0
  let raw := internalGodelEqualityCompile n c d
  have hRawFormula : IsInternalSetFormula ({0} : V) n raw :=
    (internalGodelEqualityCompile_isEqualityFormula hc hd).1.formula
  have hRawHF : raw ∈ cumulativeHierarchy (ω : V) :=
    hRawFormula.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨CE,hCE,hEq⟩ := exists_hf_boundedInternalGodelEqualityCompileWitness hc hd
  obtain ⟨C,hC,U,hU,H,hH,T,hT,hCarrier⟩ :=
    hRawFormula.exists_hf_carrierTranslationRoot (k := (0 : V)) hNames
  let values : Fin 8 → V := ![raw,CE,0,({0} : V),C,U,H,T]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hRawHF,hCE,h0,hF,hC,hU,hH,hT,fun i ↦ Fin.elim0 i⟩
  obtain ⟨W,hW,hMem,_hSub⟩ := exists_hf_pairEnumerationContainer values
    (![] : Fin 0 → V) hValues (fun i ↦ Fin.elim0 i)
  refine ⟨W,hW,(eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mpr ?_⟩
  refine ⟨values,hMem,rfl,?_,hEq,?_⟩
  · ext x
    simp [values,zero_def]
  · simpa only [internalGodelSetEqualityCompile,raw] using hCarrier

theorem internalGodelSetEqualityCompile_eq_iff_hf_bounded_certificate {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) (q : V) :
    q = internalGodelSetEqualityCompile n c d ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q,n,c,d,W] boundedInternalGodelSetEqualityCompileWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelSetEqualityCompileWitness hc hd
  · rintro ⟨W,_hW,h⟩
    exact boundedInternalGodelSetEqualityCompileWitness_sound h

/-- The one unbounded existential supplies an actual HF checking object
under typed-expression hypotheses; the entire checking matrix is bounded. -/
def internalGodelSetEqualityCompileVerifier : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ boundedInternalGodelSetEqualityCompileWitness.subst ![#1,#2,#3,#4,#0]

theorem internalGodelSetEqualityCompileVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelSetEqualityCompileVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalGodelSetEqualityCompileWitness_membershipBounded.subst _)).sigma

theorem evalInSet_internalGodelSetEqualityCompileVerifier_sound
    {M : V} (hM : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelSetEqualityCompileVerifier →
      e 0 = internalGodelSetEqualityCompile (e 1) (e 2) (e 3) := by
  intro h
  obtain ⟨W,hW,hLocal⟩ :=
    (evalInSet_exs_iff M e Empty.elim
      (boundedInternalGodelSetEqualityCompileWitness.subst ![#1,#2,#3,#4,#0])).mp h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hActual := ((boundedInternalGodelSetEqualityCompileWitness_membershipBounded.subst
    (![#1,#2,#3,#4,#0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mp hLocal
  apply boundedInternalGodelSetEqualityCompileWitness_sound (W := W)
  simpa only [Semiformula.eval_substs,equality_cert_val_cons,equality_cert_val_empty,
    Semiterm.val_bvar,Matrix.cons_val] using hActual

theorem evalInSet_internalGodelSetEqualityCompileVerifier_of_hf_subset
    {M : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression (succ (e 1)) (e 2))
    (hd : IsInternalGodelExpression (succ (e 1)) (e 3)) :
    evalInSet M e Empty.elim internalGodelSetEqualityCompileVerifier ↔
      e 0 = internalGodelSetEqualityCompile (e 1) (e 2) (e 3) := by
  constructor
  · exact evalInSet_internalGodelSetEqualityCompileVerifier_sound hM e he
  · intro hq
    obtain ⟨W,hW,hAccept⟩ :=
      (internalGodelSetEqualityCompile_eq_iff_hf_bounded_certificate hc hd (e 0)).mp hq
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    apply (evalInSet_exs_iff M e Empty.elim
      (boundedInternalGodelSetEqualityCompileWitness.subst ![#1,#2,#3,#4,#0])).mpr
    refine ⟨W,hHF _ hW,?_⟩
    apply ((boundedInternalGodelSetEqualityCompileWitness_membershipBounded.subst
      (![#1,#2,#3,#4,#0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
        (fun i ↦ nomatch i)).mpr
    simpa only [Semiformula.eval_substs,equality_cert_val_cons,equality_cert_val_empty,
      Semiterm.val_bvar,Matrix.cons_val] using hAccept

end LO.FirstOrder.SetTheory
