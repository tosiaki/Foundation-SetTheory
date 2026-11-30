module

public import Foundation.FirstOrder.SetTheory.OmegaClassIteration
public import Foundation.FirstOrder.SetTheory.LevyGodelClosureComplexity

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe u v
variable {ξ : Type u}

/-- A whole native-omega history, with explicit domain and value bounds.
The supplied operation graph has output-first argument order. All indices,
including internally nonstandard naturals, are checked by native quantifiers. -/
def levyOmegaIterationHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (f X W R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph f W R ⋏
    (membershipBex W (boundedNumeralGraph 0 #0 ⋏
      boundedValueGraph (Rew.bShift X) (Rew.bShift f) #0) ⋏
    membershipBall W (membershipBex (Rew.bShift W)
      (boundedInsertGraph #0 #1 #1 ⋏
        membershipBex (boundedLiftTerm 2 R)
          (boundedValueGraph #0 (boundedLiftTerm 3 f) #2 ⋏
            membershipBex (boundedLiftTerm 3 R)
              (boundedValueGraph #0 (boundedLiftTerm 4 f) #2 ⋏
                step.subst ![#0,#1])))))

/-- Two native set witnesses suffice: omega itself and the actual range
of the displayed output history. A definable total single-valued supplied
operation yields a total single-valued iteration graph. -/
def levyOmegaIterationFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃⁰ (∃⁰ (boundedOmegaGraph #1 ⋏
    (boundedRangeGraph #0 #2 ⋏ levyOmegaIterationHistoryFormula step #2 #3 #1 #0)))

theorem levyOmegaIterationHistoryFormula_membershipBounded
    {step : Semiformula ℒₛₑₜ ξ 2} (hStep : IsMembershipBounded step)
    (f X W R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (levyOmegaIterationHistoryFormula step f X W R) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.and (.bex W (.and (boundedNumeralGraph_membershipBounded 0 #0)
      (boundedValueGraph_membershipBounded _ _ _)))
      (.ball W (.bex _ (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
          (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
            (hStep.rew (Rew.subst ![#0,#1]))))))))))

namespace IsLevyFormula

/-- The bounded history skeleton preserves either uniform Levy class. -/
theorem omegaIterationHistory {Γ : Polarity} {s : ℕ}
    {step : Semiformula ℒₛₑₜ ξ 2} (hStep : IsLevyFormula.{u,v} Γ s step)
    (f X W R : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u,v} Γ s (levyOmegaIterationHistoryFormula step f X W R) := by
  have hBound {k : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} (h : IsMembershipBounded φ) :
      IsLevyFormula.{u,v} Γ s φ := (of_bounded Γ h).of_zero
  have hRow : IsLevyFormula.{u,v} Γ s
      (boundedValueGraph #0 (boundedLiftTerm 4 f) #2 ⋏
        step.subst (![#0,#1] : Fin 2 → Semiterm ℒₛₑₜ ξ (n+4))) :=
    (hBound (boundedValueGraph_membershipBounded _ _ _)).and
      (hStep.rew (Rew.subst ![#0,#1]))
  have hPrev : IsLevyFormula.{u,v} Γ s
      (boundedValueGraph #0 (boundedLiftTerm 3 f) #2 ⋏
        membershipBex (boundedLiftTerm 3 R) _) :=
    (hBound (boundedValueGraph_membershipBounded _ _ _)).and
      (hRow.bex (boundedLiftTerm 3 R))
  have hNext : IsLevyFormula.{u,v} Γ s
      (boundedInsertGraph #0 #1 #1 ⋏ membershipBex (boundedLiftTerm 2 R) _) :=
    (hBound (boundedInsertGraph_membershipBounded _ _ _)).and
      (hPrev.bex (boundedLiftTerm 2 R))
  exact (hBound (boundedFunctionGraph_membershipBounded _ _ _)).and
    ((((hBound (boundedNumeralGraph_membershipBounded 0 #0)).and
      (hBound (boundedValueGraph_membershipBounded _ _ _))).bex W).and
      ((hNext.bex (Rew.bShift W)).ball W))

/-- Whole native-omega iteration preserves every positive uniform Sigma
level. Collection accounts for the bounded universal history check. -/
theorem omegaIteration {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyOmegaIterationFormula step) := by
  have hOmega : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedOmegaGraph (#1 : Semiterm ℒₛₑₜ ξ 4)) :=
    (of_bounded 𝚺 (boundedOmegaGraph_membershipBounded _)).of_zero
  have hRange : IsLevyFormula.{u,v} 𝚺 (s + 1)
      (boundedRangeGraph (#0 : Semiterm ℒₛₑₜ ξ 4) #2) :=
    (of_bounded 𝚺 (boundedRangeGraph_membershipBounded _ _)).of_zero
  exact (hOmega.and (hRange.and (hStep.omegaIterationHistory #2 #3 #1 #0))).exs.exs

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem omegaStep_subst (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (t r : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) :
    Semiformula.Evalm V e ε (step.subst ![t,r]) ↔
      t.valm V e ε = F (r.valm V e ε) := by
  rw [Semiformula.eval_substs,hStep]
  rfl

theorem eval_levyOmegaIterationHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (f X W R : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V)
    (hW : W.valm V e ε = (ω : V)) :
    Semiformula.Evalm V e ε (levyOmegaIterationHistoryFormula step f X W R) ↔
      f.valm V e ε ∈ R.valm V e ε ^ (ω : V) ∧
        (f.valm V e ε) ‘ (0 : V) = X.valm V e ε ∧
        ∀ m ∈ (ω : V), (f.valm V e ε) ‘ (succ m) = F ((f.valm V e ε) ‘ m) := by
  have hLift2 (a b : V) :
      (boundedLiftTerm 2 R).valm V (b :> a :> e) ε = R.valm V e ε :=
    eval_boundedLiftTerm 2 ![b,a] e ε R
  have hLift3 (a b c : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).valm V (c :> b :> a :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 3 ![c,b,a] e ε t
  have hLift4 (a b c d : V) :
      (boundedLiftTerm 4 f).valm V (d :> c :> b :> a :> e) ε = f.valm V e ε :=
    eval_boundedLiftTerm 4 ![d,c,b,a] e ε f
  have hRaw : Semiformula.Evalm V e ε (levyOmegaIterationHistoryFormula step f X W R) ↔
      f.valm V e ε ∈ R.valm V e ε ^ W.valm V e ε ∧
      (∃ z ∈ W.valm V e ε, z = (0 : V) ∧ X.valm V e ε = (f.valm V e ε) ‘ z) ∧
      ∀ m ∈ W.valm V e ε, ∃ s ∈ W.valm V e ε, s = succ m ∧
        ∃ a ∈ R.valm V e ε, a = (f.valm V e ε) ‘ m ∧
          ∃ b ∈ R.valm V e ε, b = (f.valm V e ε) ‘ s ∧ b = F a := by
    simp only [levyOmegaIterationHistoryFormula,LogicalConnective.HomClass.map_and,
      eval_boundedFunctionGraph_iff,eval_membershipBex,eval_membershipBall,
      eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
      eval_boundedInsertGraph_iff,omegaStep_subst step F ε hStep,
      Semiterm.val_bShift,Semiterm.val_bvar,hLift2,hLift3,hLift4]
    rfl
  rw [hRaw,hW]
  constructor
  · rintro ⟨hf,⟨z,hz,rfl,hZero⟩,hNext⟩
    refine ⟨hf,hZero.symm,?_⟩
    intro m hm
    obtain ⟨s,hs,rfl,a,ha,rfl,b,hb,rfl,hStep⟩ := hNext m hm
    exact hStep
  · rintro ⟨hf,hZero,hNext⟩
    refine ⟨hf,⟨0,zero_mem_ω,rfl,hZero.symm⟩,?_⟩
    intro m hm
    exact ⟨succ m,ω_succ_closed hm,rfl,
      (f.valm V e ε) ‘ m,range_subset_of_mem_function hf _ (value_mem_range hf hm),rfl,
      (f.valm V e ε) ‘ (succ m),
        range_subset_of_mem_function hf _ (value_mem_range hf (ω_succ_closed hm)),rfl,hNext m hm⟩

/-- Exact certificate semantics requires only ambient Z and makes no
external-standardness assumption about native omega. -/
theorem eval_levyOmegaIterationFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levyOmegaIterationFormula step) ↔
      IsOmegaClassIteration F (e 1) (e 0) := by
  have hRaw : Semiformula.Evalm V e ε (levyOmegaIterationFormula step) ↔
      ∃ W R : V, W = (ω : V) ∧ R = range (e 0) ∧
        (e 0 ∈ R ^ (ω : V) ∧ (e 0) ‘ (0 : V) = e 1 ∧
          ∀ m ∈ (ω : V), (e 0) ‘ (succ m) = F ((e 0) ‘ m)) := by
    simp only [levyOmegaIterationFormula,Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and,eval_boundedOmegaGraph,
      eval_boundedRangeGraph_iff,Semiterm.val_bvar]
    apply exists_congr
    intro W
    apply exists_congr
    intro R
    apply and_congr_right
    intro hW
    apply and_congr_right
    intro _hR
    exact eval_levyOmegaIterationHistoryFormula step F ε hStep #2 #3 #1 #0 (R :> W :> e) hW
  rw [hRaw]
  constructor
  · rintro ⟨W,R,_hW,_hR,hf,hZero,hNext⟩
    exact ⟨IsFunction.of_mem hf,domain_eq_of_mem_function hf,hZero,hNext⟩
  · intro h
    letI := h.1
    have hf : e 0 ∈ range (e 0) ^ (ω : V) := by
      rw [← h.2.1]
      exact IsFunction.mem_function (e 0)
    exact ⟨ω,range (e 0),rfl,rfl,hf,h.2.2.1,h.2.2.2⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem eval_levyOmegaIterationFormula_eq (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Evalm V e ε (levyOmegaIterationFormula step) ↔
      e 0 = omegaClassIteration F hF (e 1) := by
  rw [eval_levyOmegaIterationFormula step F ε hStep]
  exact ⟨fun h ↦ h.unique (omegaClassIteration_spec F hF (e 1)),
    fun h ↦ h ▸ omegaClassIteration_spec F hF (e 1)⟩

end Semantics

private theorem omega_uniform_step_function (step : Semiformula ℒₛₑₜ ξ 2)
    (hUnique : ZFFormulaSingleValued.{u,v} step) (hTotal : ZFFormulaTotal.{u,v} step)
    (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ F : V → V, (ℒₛₑₜ-function₁[V] F) ∧
      ∀ e, Semiformula.Evalm V e ε step ↔ e 0 = F (e 1) := by
  classical
  let F : V → V := fun x ↦ Classical.choose (hTotal V ![x] ε)
  have hF (x : V) : Semiformula.Evalm V (F x :> ![x]) ε step :=
    Classical.choose_spec (hTotal V ![x] ε)
  have hEval (e : Fin 2 → V) : Semiformula.Evalm V e ε step ↔ e 0 = F (e 1) := by
    have he : (e 0 :> ![e 1]) = e := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    constructor
    · intro h
      exact hUnique V ![e 1] ε (e 0) (F (e 1)) (he.symm ▸ h) (hF (e 1))
    · intro h
      exact he ▸ (h.symm ▸ hF (e 1))
  refine ⟨F,?_,hEval⟩
  refine ⟨Rew.rewriteMap ε ▹ step,?_⟩
  intro e
  simpa only [Semiformula.eval_rewriteMap,id_eq] using hEval e

theorem levyOmegaIterationFormula_singleValued {step : Semiformula ℒₛₑₜ ξ 2}
    (hUnique : ZFFormulaSingleValued.{u,v} step) (hTotal : ZFFormulaTotal.{u,v} step) :
    ZFFormulaSingleValued.{u,v} (levyOmegaIterationFormula step) := by
  intro V _ _ _ _ e ε y z hy hz
  obtain ⟨F,hF,hEval⟩ := omega_uniform_step_function step hUnique hTotal V ε
  have hy' := (eval_levyOmegaIterationFormula step F ε hEval (y :> e)).mp hy
  have hz' := (eval_levyOmegaIterationFormula step F ε hEval (z :> e)).mp hz
  exact hy'.unique hz'

theorem levyOmegaIterationFormula_total {step : Semiformula ℒₛₑₜ ξ 2}
    (hUnique : ZFFormulaSingleValued.{u,v} step) (hTotal : ZFFormulaTotal.{u,v} step) :
    ZFFormulaTotal.{u,v} (levyOmegaIterationFormula step) := by
  intro V _ _ _ _ e ε
  obtain ⟨F,hF,hEval⟩ := omega_uniform_step_function step hUnique hTotal V ε
  refine ⟨omegaClassIteration F hF (e 0),?_⟩
  exact (eval_levyOmegaIterationFormula_eq step F hF ε hEval _).mpr rfl

namespace IsLevyFormula

/-- Total single-valued positive Sigma operations have total native-omega
iteration graphs of the same uniform Delta level. This is a global ZF
classification, not witness availability inside arbitrary transitive sets. -/
theorem omegaIteration_delta {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 (s + 1) step)
    (hUnique : ZFFormulaSingleValued.{u,v} step) (hTotal : ZFFormulaTotal.{u,v} step) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (levyOmegaIterationFormula step) ∧
      IsLevyFormula.{u,v} 𝚷 (s + 1) (levyOmegaIterationFormula step) :=
  hStep.omegaIteration.graph_isDelta
    (levyOmegaIterationFormula_singleValued hUnique hTotal)
    (levyOmegaIterationFormula_total hUnique hTotal)

end IsLevyFormula
end LO.FirstOrder.SetTheory
