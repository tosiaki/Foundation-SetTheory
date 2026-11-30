module

public import Foundation.FirstOrder.SetTheory.BoundedClubFormulas
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.ConstructibleClassOrderAtEveryLimit
public import Foundation.FirstOrder.SetTheory.ConstructibleClassWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Membership-bounded disagreement test: every `ξ ∈ c` has some graph row
`⟨ξ, y⟩ₖ ∈ f` with `a ∩ ξ ≠ y`. -/
def boundedDiamondDisagreesGraph {ξ : Type*} {n : ℕ}
    (f a c : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall c
    (membershipBex (Rew.bShift f)
      (membershipBex #0
        (membershipBex #0
          (boundedKPairGraph #2 #3 #0 ⋏
            boundedInterNeqGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift a)))) #3 #0))))

/-- Membership-bounded bad-pair graph for an ordinal `γ`, function graph `f`,
and Kuratowski pair `p = ⟨a, c⟩ₖ`. -/
def boundedDiamondBadPairGraph {ξ : Type*} {n : ℕ}
    (γ f p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex p (membershipBex #0
    (membershipBex (Rew.bShift (Rew.bShift p)) (membershipBex #0
      (boundedKPairGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p)))) #2 #0 ⋏
        (membershipBall #2
          (Semiformula.rel Language.Set.Rel.mem
            ![#0, Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift γ))))]) ⋏
        (boundedClubInOrdinalGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift γ)))) ⋏
          boundedDiamondDisagreesGraph
            (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift f)))) #2 #0))))))

def boundedDiamondBadPairFormula : Semisentence ℒₛₑₜ 3 :=
  boundedDiamondBadPairGraph #0 #1 #2

/-- Local formula expressing that `p` is the `<_L`-least bad pair for `(γ, f)`. -/
def localDiamondLeastBadPairFormula : Semisentence ℒₛₑₜ 3 :=
  boundedDiamondBadPairFormula ⋏
    (∀⁰ (boundedDiamondBadPairFormula.subst ![#1, #2, #0] ➝
      (Semiformula.rel Language.Eq.eq ![#0, #3] ⋎
        localConstructibleLessFormula.subst ![#3, #0])))

theorem boundedDiamondDisagreesGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (f a c : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDiamondDisagreesGraph f a c) :=
  .ball c (.bex _ (.bex #0 (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (boundedInterNeqGraph_membershipBounded _ _ _)))))

theorem boundedDiamondBadPairGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (γ f p : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDiamondBadPairGraph γ f p) :=
  .bex p (.bex #0 (.bex _ (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (.ball #2 (.rel _ _))
        (.and (boundedClubInOrdinalGraph_membershipBounded _ _)
          (boundedDiamondDisagreesGraph_membershipBounded _ _ _)))))))

theorem boundedDiamondBadPairFormula_membershipBounded :
    IsMembershipBounded boundedDiamondBadPairFormula :=
  boundedDiamondBadPairGraph_membershipBounded #0 #1 #2

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Relational form of a counterexample pair `(a, c)` to a diamond sequence `f` on `γ`. -/
def IsDiamondBadPairRel (γ f p : V) : Prop :=
  ∃ a c : V, p = ⟨a, c⟩ₖ ∧ a ⊆ γ ∧ IsClubInOrdinal c γ ∧
    ∀ ξ ∈ c, ∃ y : V, ⟨ξ, y⟩ₖ ∈ f ∧ a ∩ ξ ≠ y

/-- Functional form of a counterexample pair `(a, c)` to a diamond sequence `f` on `γ`. -/
def IsDiamondBadPair (γ f p : V) : Prop :=
  ∃ a c : V, p = ⟨a, c⟩ₖ ∧ a ⊆ γ ∧ IsClubInOrdinal c γ ∧
    ∀ ξ ∈ c, a ∩ ξ ≠ f ‘ ξ

instance IsDiamondBadPair.definable : ℒₛₑₜ-relation₃[V] IsDiamondBadPair := by
  unfold IsDiamondBadPair
  definability

theorem isDiamondBadPairRel_iff_of_function {γ f p : V}
    (hf : IsFunction f) (hdom : domain f = γ) :
    IsDiamondBadPairRel γ f p ↔ IsDiamondBadPair γ f p := by
  unfold IsDiamondBadPairRel IsDiamondBadPair
  refine exists_congr fun a ↦ exists_congr fun c ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hClub ↦
      forall_congr' fun ξ ↦ imp_congr_right fun hξc ↦ ?_
  have hξDom : ξ ∈ domain f := hdom.symm ▸ hClub.1.2.1 ξ hξc
  constructor
  · rintro ⟨y, hRow, hNe⟩
    rw [(hf.value_eq_iff_kpair_mem hξDom).mpr hRow]
    exact hNe
  · intro hNe
    exact ⟨f ‘ ξ, (hf.value_eq_iff_kpair_mem hξDom).mp rfl, hNe⟩

theorem eval_boundedDiamondDisagreesGraph_iff {ξ : Type*} {n : ℕ}
    (f a c : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDiamondDisagreesGraph f a c) ↔
      ∀ x ∈ c.valm V e ε, ∃ y : V, ⟨x, y⟩ₖ ∈ f.valm V e ε ∧ a.valm V e ε ∩ x ≠ y := by
  have hEval : Semiformula.Evalm V e ε (boundedDiamondDisagreesGraph f a c) ↔
      ∀ x ∈ c.valm V e ε, ∃ r ∈ f.valm V e ε, ∃ w ∈ r, ∃ y ∈ w,
        r = ⟨x, y⟩ₖ ∧ a.valm V e ε ∩ x ≠ y := by
    simp [boundedDiamondDisagreesGraph, eval_boundedKPairGraph_iff, eval_boundedInterNeqGraph_iff]
  rw [hEval]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨r, hr, _, _, y, _, rfl, hNe⟩
    exact ⟨y, hr, hNe⟩
  · rintro ⟨y, hRow, hNe⟩
    exact ⟨⟨x, y⟩ₖ, hRow, {x, y}, by simp [kpair], y, by simp, rfl, hNe⟩

theorem eval_boundedDiamondBadPairGraph_iff {ξ : Type*} {n : ℕ}
    (γ f p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedDiamondBadPairGraph γ f p) ↔
      IsDiamondBadPairRel (γ.valm V e ε) (f.valm V e ε) (p.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedDiamondBadPairGraph γ f p) ↔
      ∃ u ∈ p.valm V e ε, ∃ a ∈ u, ∃ v ∈ p.valm V e ε, ∃ c ∈ v,
        p.valm V e ε = ⟨a, c⟩ₖ ∧ a ⊆ γ.valm V e ε ∧ IsClubInOrdinal c (γ.valm V e ε) ∧
          ∀ x ∈ c, ∃ y : V, ⟨x, y⟩ₖ ∈ f.valm V e ε ∧ a ∩ x ≠ y := by
    simp [boundedDiamondBadPairGraph, eval_boundedKPairGraph_iff,
      eval_boundedClubInOrdinalGraph_iff, eval_boundedDiamondDisagreesGraph_iff, subset_def]
    rfl
  rw [hEval, IsDiamondBadPairRel]
  constructor
  · rintro ⟨_, _, a, _, _, _, c, _, hPair, ha, hClub, hDis⟩
    exact ⟨a, c, hPair, ha, hClub, hDis⟩
  · rintro ⟨a, c, hPair, ha, hClub, hDis⟩
    exact ⟨{a}, by simp [hPair, kpair], a, by simp,
      {a, c}, by simp [hPair, kpair], c, by simp, hPair, ha, hClub, hDis⟩

@[simp] theorem eval_boundedDiamondBadPairFormula_iff (e : Fin 3 → V) :
    V ⊧/e boundedDiamondBadPairFormula ↔ IsDiamondBadPairRel (e 0) (e 1) (e 2) :=
  eval_boundedDiamondBadPairGraph_iff #0 #1 #2 e Empty.elim

variable [V ⊧ₘ* 𝗭𝗙]

/-- The `<_L`-least constructible bad pair for `(γ, f)`. -/
def IsDiamondLeastBadPair (γ f p : V) : Prop :=
  IsConstructible p ∧ IsDiamondBadPair γ f p ∧
    ∀ q : V, IsConstructible q → IsDiamondBadPair γ f q → q = p ∨ constructibleLess p q

instance IsDiamondLeastBadPair.definable : ℒₛₑₜ-relation₃[V] IsDiamondLeastBadPair := by
  unfold IsDiamondLeastBadPair
  definability

theorem IsDiamondLeastBadPair.unique {γ f p₁ p₂ : V}
    (h₁ : IsDiamondLeastBadPair γ f p₁) (h₂ : IsDiamondLeastBadPair γ f p₂) : p₁ = p₂ := by
  rcases h₁.2.2 p₂ h₂.1 h₂.2.1 with hEq | hLt₁
  · exact hEq.symm
  · rcases h₂.2.2 p₁ h₁.1 h₁.2.1 with hEq | hLt₂
    · exact hEq
    · exact (constructibleLess_asymm hLt₁ hLt₂).elim

theorem exists_isDiamondLeastBadPair {γ f : V}
    (hEx : ∃ p : V, IsConstructible p ∧ IsDiamondBadPair γ f p) :
    ∃ p : V, IsDiamondLeastBadPair γ f p := by
  obtain ⟨p, ⟨hpC, hpBad⟩, hLeast⟩ := exists_constructibleLess_least_definable_subclass
    (fun q : V ↦ IsConstructible q ∧ IsDiamondBadPair γ f q)
    (by definability) (fun _ h ↦ h.1) hEx
  exact ⟨p, hpC, hpBad, fun q hqC hqBad ↦ hLeast q ⟨hqC, hqBad⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem evalInSet_boundedDiamondBadPairFormula_iff {M γ f p : V}
    (hM : IsTransitive M) (hγ : γ ∈ M) (hf : f ∈ M) (hp : p ∈ M) :
    evalInSet M ![γ, f, p] Empty.elim boundedDiamondBadPairFormula ↔
      IsDiamondBadPairRel γ f p := by
  have hBound := boundedDiamondBadPairFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) ![γ, f, p] Empty.elim
    (Fin.cases hγ (Fin.cases hf (Fin.cases hp (fun i ↦ Fin.elim0 i)))) (fun i ↦ nomatch i)
  exact hBound.trans (eval_boundedDiamondBadPairFormula_iff ![γ, f, p])

/-- In every limit stage `L_δ`, `localDiamondLeastBadPairFormula` checks badness
and `<_L`-minimality among bad pairs in `L_δ`. -/
theorem evalInSet_localDiamondLeastBadPairFormula_limit {δ γ f p : V}
    (hδ : IsLimitOrdinal δ) (hγ : γ ∈ constructibleHierarchy δ)
    (hfM : f ∈ constructibleHierarchy δ) (hp : p ∈ constructibleHierarchy δ)
    (hf : IsFunction f) (hdom : domain f = γ) :
    evalInSet (constructibleHierarchy δ) ![γ, f, p] Empty.elim localDiamondLeastBadPairFormula ↔
      IsDiamondBadPair γ f p ∧
        ∀ q ∈ constructibleHierarchy δ, IsDiamondBadPair γ f q →
          q = p ∨ constructibleLess p q := by
  have hTrans := constructibleHierarchy_isTransitive hδ.1
  rw [localDiamondLeastBadPairFormula, evalInSet_and_iff,
    evalInSet_boundedDiamondBadPairFormula_iff hTrans hγ hfM hp,
    isDiamondBadPairRel_iff_of_function hf hdom]
  refine and_congr_right fun _ ↦ ?_
  rw [evalInSet_all_iff]
  refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
  let v : Fin 4 → V := q :> ![γ, f, p]
  have hv : ∀ i, v i ∈ constructibleHierarchy δ :=
    Fin.cases hq (Fin.cases hγ (Fin.cases hfM (Fin.cases hp (fun i ↦ Fin.elim0 i))))
  change evalInSet (constructibleHierarchy δ) v Empty.elim
    (boundedDiamondBadPairFormula.subst ![#1, #2, #0] ➝
      (Semiformula.rel Language.Eq.eq ![#0, #3] ⋎
        localConstructibleLessFormula.subst ![#3, #0])) ↔ _
  rw [Semiformula.imp_eq, evalInSet_or_iff, evalInSet_or_iff, evalInSet_rel_iff]
  have hNotBad : evalInSet (constructibleHierarchy δ) v Empty.elim
      (∼ boundedDiamondBadPairFormula.subst ![#1, #2, #0]) ↔ ¬ IsDiamondBadPair γ f q := by
    have hNeg := (boundedDiamondBadPairFormula_membershipBounded.subst
      (![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 4)).neg.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) v Empty.elim hv (fun i ↦ nomatch i)
    rw [hNeg, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq,
      Semiformula.eval_substs]
    have hEnv : (fun i : Fin 3 ↦
        ((![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).valm V v Empty.elim) =
        ![γ, f, q] := by
      funext i; fin_cases i <;> rfl
    change ¬ (V ⊧/(fun i : Fin 3 ↦
        ((![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).valm V v Empty.elim)
        boundedDiamondBadPairFormula) ↔ _
    rw [hEnv, eval_boundedDiamondBadPairFormula_iff]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      not_congr (isDiamondBadPairRel_iff_of_function hf hdom)
  have hLess : evalInSet (constructibleHierarchy δ) v Empty.elim
      (localConstructibleLessFormula.subst ![#3, #0]) ↔ constructibleLess p q := by
    rw [evalInSet_closed_subst _ _ _ v hv]
    have hEnv : (fun i : Fin 2 ↦
        ((![#3, #0] : Fin 2 → Semiterm ℒₛₑₜ Empty 4) i).valm V v Empty.elim) =
        ![p, q] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
    exact evalInSet_localConstructibleLessFormula_every_limit hδ ![p, q]
      (Fin.cases hp (Fin.cases hq (fun i ↦ Fin.elim0 i)))
  rw [hNotBad, hLess, ← imp_iff_not_or]
  rfl

/-- Downward transfer: a global `<_L`-least bad pair satisfies the local formula
in every limit stage containing `(γ, f, p)`. -/
theorem evalInSet_localDiamondLeastBadPairFormula_of_isDiamondLeastBadPair {δ γ f p : V}
    (hδ : IsLimitOrdinal δ) (hγ : γ ∈ constructibleHierarchy δ)
    (hfM : f ∈ constructibleHierarchy δ) (hp : p ∈ constructibleHierarchy δ)
    (hf : IsFunction f) (hdom : domain f = γ) (hLeast : IsDiamondLeastBadPair γ f p) :
    evalInSet (constructibleHierarchy δ) ![γ, f, p] Empty.elim localDiamondLeastBadPairFormula :=
  (evalInSet_localDiamondLeastBadPairFormula_limit hδ hγ hfM hp hf hdom).mpr
    ⟨hLeast.2.1, fun q hq hqBad ↦ hLeast.2.2 q ⟨δ, hδ.1, hq⟩ hqBad⟩

/-- Upward absoluteness under `V = L`: because `constructibleWellOrder` is an
end-extension, every `<_L`-predecessor of `p ∈ L_β` already belongs to `L_β`,
so local `<_L`-minimality in `L_β` implies global `<_L`-minimality in `L`. -/
theorem isDiamondLeastBadPair_of_evalInSet_localDiamondLeastBadPairFormula
    {β γ f p : V} (hβ : IsLimitOrdinal β) (hγ : γ ∈ constructibleHierarchy β)
    (hfM : f ∈ constructibleHierarchy β) (hp : p ∈ constructibleHierarchy β)
    (hf : IsFunction f) (hdom : domain f = γ)
    (hLocal : evalInSet (constructibleHierarchy β) ![γ, f, p] Empty.elim
      localDiamondLeastBadPairFormula) :
    IsDiamondLeastBadPair γ f p := by
  obtain ⟨hpBad, hMin⟩ :=
    (evalInSet_localDiamondLeastBadPairFormula_limit hβ hγ hfM hp hf hdom).mp hLocal
  refine ⟨⟨β, hβ.1, hp⟩, hpBad, fun q hqC hqBad ↦ ?_⟩
  rcases constructibleLess_trichotomy ⟨β, hβ.1, hp⟩ hqC with hLt | hEq | hGt
  · exact Or.inr hLt
  · exact Or.inl hEq.symm
  · have hqβ : q ∈ constructibleHierarchy β :=
      ((constructibleLess_predecessor_iff hβ.1 hp).mp hGt).1
    rcases hMin q hqβ hqBad with hEq | hLt
    · exact (constructibleLess_irrefl p (hEq ▸ hGt)).elim
    · exact (constructibleLess_asymm hLt hGt).elim

end LO.FirstOrder.SetTheory
