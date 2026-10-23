module

public import Foundation.FirstOrder.SetTheory.RankRecursionHF

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed local-recursion verifier built from a predecessor relation
and an output-first step graph. The verifier itself contains no rank or
hierarchy construction. No syntactic boundedness is asserted here. -/
def IsLocalRecursionGraph.dfn (ρ : Semisentence ℒₛₑₜ 2)
    (φ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 1 := f“f.
  !IsFunction.dfn f ∧
    (∀ p ∈ !domain.dfn f, ∀ q, !ρ q p → q ∈ !domain.dfn f) ∧
    ∀ p ∈ !domain.dfn f, !kpair.dfn p (!φ p f) ∈ f”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The step reads only the specified predecessor values of a function
graph. It may otherwise depend on the current native input. -/
def IsPredecessorLocal (R : V → V → Prop) (F : V → V → V) : Prop :=
  ∀ p f g, IsFunction f → IsFunction g →
    (∀ q, R q p → f ‘ q = g ‘ q) → F p f = F p g

/-- A native function graph is closed under its actual dependencies and
obeys the recurrence on the entire graph. Rank appears only in the later
correctness assumptions, not in this certificate predicate. -/
def IsLocalRecursionGraph (R : V → V → Prop) (F : V → V → V) (f : V) : Prop :=
  IsFunction f ∧
    (∀ p ∈ domain f, ∀ q, R q p → q ∈ domain f) ∧
    ∀ p ∈ domain f, ⟨p,F p f⟩ₖ ∈ f

instance IsLocalRecursionGraph.defined (R : V → V → Prop) (F : V → V → V)
    (ρ : Semisentence ℒₛₑₜ 2) (φ : Semisentence ℒₛₑₜ 3)
    [hR : ℒₛₑₜ-relation[V] R via ρ] [hF : ℒₛₑₜ-function₂[V] F via φ] :
    ℒₛₑₜ-predicate[V] (IsLocalRecursionGraph R F) via IsLocalRecursionGraph.dfn ρ φ :=
  ⟨fun v ↦ by simp [IsLocalRecursionGraph.dfn, IsLocalRecursionGraph]⟩

instance IsLocalRecursionGraph.definable (R : V → V → Prop) (F : V → V → V)
    [hR : ℒₛₑₜ-relation[V] R] [hF : ℒₛₑₜ-function₂[V] F] :
    ℒₛₑₜ-predicate[V] (IsLocalRecursionGraph R F) := by
  unfold IsLocalRecursionGraph
  definability

variable [V ⊧ₘ* 𝗭𝗙]

/-- Rank closure of the certificate domain implies ordinary membership
transitivity. No definability or locality assumption on the step is needed. -/
theorem IsRankRecursionGraph.domain_isTransitive
    {F : V → V → V} {f : V} (hf : IsRankRecursionGraph F f) :
    IsTransitive (domain f) := by
  refine ⟨?_⟩
  intro p hp q hq
  exact hf.2.1 p hp q
    ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (rank_lt_of_mem hq))

/-- Every locally certified lookup agrees with the unchanged global
rank-recursive solution. The proof uses native definable rank induction,
not external well-foundedness or standardness of the certificate. -/
theorem IsLocalRecursionGraph.value_eq_rankRecursion
    {R : V → V → Prop} {F : V → V → V} {f p : V}
    (hf : IsLocalRecursionGraph R F f)
    (hR : ℒₛₑₜ-relation[V] R) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hp : p ∈ domain f) : f ‘ p = rankRecursion F hF p := by
  letI := hR
  letI := hF
  have hAll : ∀ p : V, True → ∀ f, IsLocalRecursionGraph R F f →
      p ∈ domain f → f ‘ p = rankRecursion F hF p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ f, IsLocalRecursionGraph R F f →
        p ∈ domain f → f ‘ p = rankRecursion F hF p) (by definability)
    intro p _ ih f hf hp
    let history := classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank p))
    have hAgree : F p f = F p history := by
      apply hLocal p f history hf.1 (classFunctionRestriction.isFunction _ _ _)
      intro q hqp
      exact (ih q trivial (hRank q p hqp) f hf (hf.2.1 p hp q hqp)).trans
        (rankRecursion_history_value F hF (hRank q p hqp)).symm
    calc
      f ‘ p = F p f := value_eq_of_kpair_mem hf.1.mem_function (hf.2.2 p hp)
      _ = F p history := hAgree
      _ = rankRecursion F hF p := (rankRecursion_eq F hF p).symm
  exact hAll p trivial f hf hp

theorem IsLocalRecursionGraph.pair_eq_rankRecursion
    {R : V → V → Prop} {F : V → V → V} {f p y : V}
    (hf : IsLocalRecursionGraph R F f)
    (hR : ℒₛₑₜ-relation[V] R) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hpy : ⟨p,y⟩ₖ ∈ f) : y = rankRecursion F hF p :=
  (value_eq_of_kpair_mem hf.1.mem_function hpy).symm.trans
    (hf.value_eq_rankRecursion hR hF hRank hLocal (mem_domain_of_kpair_mem hpy))

/-- A rank-closed certificate is also a local certificate whenever the
step reads only rank-decreasing dependencies. The local verifier forgets
the stronger rank-closure information rather than checking rank itself. -/
theorem IsRankRecursionGraph.to_local
    {R : V → V → Prop} {F : V → V → V} {f : V} (hf : IsRankRecursionGraph F f)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F) :
    IsLocalRecursionGraph R F f := by
  letI := hf.1
  refine ⟨hf.1,?_,?_⟩
  · intro p hp q hqp
    exact hf.2.1 p hp q ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank q p hqp))
  · intro p hp
    have hAgree : F p f = F p (f ↾ (cumulativeHierarchy (rank p))) := by
      apply hLocal p f _ hf.1 (IsFunction.restrict _ _)
      intro q hqp
      have hq : q ∈ cumulativeHierarchy (rank p) :=
        (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank q p hqp)
      obtain ⟨y,hqy⟩ := mem_domain_iff.mp (hf.2.1 p hp q hq)
      exact (value_eq_of_kpair_mem hf.1.mem_function hqy).trans
        (value_eq_of_kpair_mem (IsFunction.restrict f (cumulativeHierarchy (rank p))).mem_function
          (kpair_mem_restrict_iff.mpr ⟨hqy,hq⟩)).symm
    rw [hAgree]
    exact hf.2.2 p hp

/-- The actual solution may be restricted to a sparse dependency-closed
domain. Unlike a rank certificate, this domain need not contain unrelated
objects of lower rank. -/
theorem rankRecursion_restriction_isLocalRecursionGraph (R : V → V → Prop)
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (A : V) (hA : ∀ p ∈ A, ∀ q, R q p → q ∈ A) :
    IsLocalRecursionGraph R F
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A) := by
  let f := classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A
  refine ⟨classFunctionRestriction.isFunction _ _ _,?_,?_⟩
  · simpa only [domain_classFunctionRestriction] using hA
  · intro p hp
    have hpA : p ∈ A := by simpa only [domain_classFunctionRestriction] using hp
    have hAgree : F p f = F p
        (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
          (cumulativeHierarchy (rank p))) := by
      apply hLocal p f _ (classFunctionRestriction.isFunction _ _ _)
        (classFunctionRestriction.isFunction _ _ _)
      intro q hqp
      have hValue : f ‘ q = rankRecursion F hF q :=
        value_eq_of_kpair_mem (IsFunction.mem_function f)
          (kpair_mem_classFunctionRestriction.mpr ⟨hA p hpA q hqp,rfl⟩)
      exact hValue.trans (rankRecursion_history_value F hF (hRank q p hqp)).symm
    apply kpair_mem_classFunctionRestriction.mpr
    exact ⟨hpA,hAgree.trans (rankRecursion_eq F hF p).symm⟩

theorem exists_localRecursionGraph (R : V → V → Prop) (F : V → V → V)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    ∃ f, IsLocalRecursionGraph R F f ∧ ⟨x,rankRecursion F hF x⟩ₖ ∈ f :=
  ⟨_,(rankRecursion_stage_isRankRecursionGraph F hF x).to_local hRank hLocal,
    rankRecursion_stage_pair F hF x⟩

theorem rankRecursion_eq_iff_local (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R)
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F) (x y : V) :
    y = rankRecursion F hF x ↔ ∃ f, IsLocalRecursionGraph R F f ∧ ⟨x,y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    exact exists_localRecursionGraph R F hRank hLocal hF x
  · rintro ⟨f,hf,hxy⟩
    exact hf.pair_eq_rankRecursion hR hF hRank hLocal hxy

/-- HF inputs and HF solution values supply actual HF local certificates.
This statement does not require the raw total step to preserve HF for
every malformed history, and makes no syntactic boundedness claim. -/
theorem exists_hf_localRecursionGraph_of_values (R : V → V → Prop) (F : V → V → V)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V), rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsLocalRecursionGraph R F f ∧
      ⟨x,rankRecursion F hF x⟩ₖ ∈ f := by
  obtain ⟨f,hfHF,hf,hxg⟩ := exists_hf_rankRecursionGraph_of_values F hF hValues hx
  exact ⟨f,hfHF,hf.to_local hRank hLocal,hxg⟩

theorem rankRecursion_eq_iff_hf_local (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R)
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V), rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = rankRecursion F hF x ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsLocalRecursionGraph R F f ∧ ⟨x,y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    exact exists_hf_localRecursionGraph_of_values R F hRank hLocal hF hValues hx
  · rintro ⟨f,_hfHF,hf,hxy⟩
    exact hf.pair_eq_rankRecursion hR hF hRank hLocal hxy

end LO.FirstOrder.SetTheory
