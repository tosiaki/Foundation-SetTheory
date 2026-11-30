module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundValues
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Slots p,P,k,H. Only actual components of p and its key, and actual
pair rows of H, are quantified. The queried depth is bounded by its row,
not by an unbounded existential or a closure assumption. -/
def godelRoundPresentationFormula : Semisentence ℒₛₑₜ 4 :=
  .rel Language.Set.Rel.mem ![#0,#1] ⋏
    boundedPairComponents #0 (boundedPairComponents #0
      (boundedPairRows #7 (.rel Language.Set.Rel.eq ![#1,#3] ⋏
        membershipBall #0 (.rel Language.Set.Rel.mem ![#0,#9]))))

theorem godelRoundPresentationFormula_membershipBounded :
    IsMembershipBounded godelRoundPresentationFormula :=
  .and (.rel _ _)
    (boundedPairComponents_membershipBounded #0
      (boundedPairComponents_membershipBounded #0
        (boundedPairRows_membershipBounded #7
          (.and (.rel _ _) (.ball #0 (.rel _ _))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem godelRoundPresentationFormula_eval (e : Fin 4 → V) :
    V ⊧/e godelRoundPresentationFormula ↔
      e 0 ∈ e 1 ∧ ∃ n c v : V, e 0 = internalGodelPresentationCode n c v ∧
        ∃ d : V, (⟨d,c⟩ₖ : V) ∈ e 3 ∧ d ⊆ e 2 := by
  have hRaw : V ⊧/e godelRoundPresentationFormula ↔
      e 0 ∈ e 1 ∧ ∃ key v : V, e 0 = ⟨key,v⟩ₖ ∧
        ∃ n c : V, key = ⟨n,c⟩ₖ ∧
          ∃ d b : V, (⟨d,b⟩ₖ : V) ∈ e 3 ∧ b = c ∧ d ⊆ e 2 := by
    simp only [godelRoundPresentationFormula,LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq,Semiformula.eval_rel₂,
      eval_boundedPairComponents,eval_boundedPairRows,eval_membershipBall,
      Semiterm.val_bvar,Matrix.cons_val]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hp,key,v,hCode,n,c,hKey,d,b,hRow,hBC,hSub⟩
    have hRow' : (⟨d,c⟩ₖ : V) ∈ e 3 := by simpa only [hBC] using hRow
    refine ⟨hp,n,c,v,?_,d,hRow',hSub⟩
    simpa only [hKey,internalGodelPresentationCode,internalGodelSubsetQuery] using hCode
  · rintro ⟨hp,n,c,v,hCode,d,hRow,hSub⟩
    exact ⟨hp,⟨n,c⟩ₖ,v,hCode,n,c,rfl,d,c,hRow,rfl,hSub⟩

/-- Exact bounded local test relative to an actual presentation pool and
a supplied depth table. Correctness of H is required only on typed-code
fibers; no functionhood/domain guard for H or HF closure of M is needed.
The depth bound k may be an arbitrary set. -/
theorem evalInSet_godelRoundPresentationFormula_iff {A M : V}
    (hM : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (hP : e 1 = internalGodelPresentationPool A)
    (hH : ∀ n c, IsInternalGodelExpression n c → ∀ d,
      (⟨d,c⟩ₖ : V) ∈ e 3 ↔ d = internalGodelExpressionDepth c) :
    evalInSet M e Empty.elim godelRoundPresentationFormula ↔
      IsGodelRoundPresentation A (e 2) (e 0) := by
  rw [godelRoundPresentationFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i),
    godelRoundPresentationFormula_eval,IsGodelRoundPresentation,hP]
  apply and_congr_right
  intro hp
  obtain ⟨B,n,c,v,hCode,hc,_hv,_hB⟩ := mem_internalGodelPresentationPool_iff.mp hp
  have hRead : kpair.π₂ (kpair.π₁ (e 0)) = c := by
    simp only [hCode,internalGodelPresentationCode,internalGodelSubsetQuery,
      kpair.π₁_kpair,kpair.π₂_kpair]
  rw [hRead]
  constructor
  · rintro ⟨m,b,w,hCode',d,hRow,hSub⟩
    obtain ⟨_hNM,hCB,_hVW⟩ := internalGodelPresentationCode_eq_iff.mp (hCode.symm.trans hCode')
    have hRow' : (⟨d,c⟩ₖ : V) ∈ e 3 := by simpa only [← hCB] using hRow
    have hDepth := (hH (succ n) c hc d).mp hRow'
    simpa only [hDepth] using hSub
  · intro hSub
    exact ⟨n,c,v,hCode,internalGodelExpressionDepth c,(hH (succ n) c hc _).mpr rfl,hSub⟩

end LO.FirstOrder.SetTheory
