module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedOperationPresentation
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationContext
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedNativeLifts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The common carrier condition is first-order definable. Closure is
not an implicit enlargement by syntax codes or semantic data. -/
instance godelClosedCarrier_definable : ℒₛₑₜ-predicate[V]
    (fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun M : V ↦
      (∀ x ∈ M, ∀ y ∈ M, doubleton x y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ×ˢ y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, membershipRestriction x y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, x \ y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ∩ y ∈ M) ∧
      (∀ x ∈ M, ⋃ˢ x ∈ M) ∧ (∀ x ∈ M, domain x ∈ M) ∧
      (∀ x ∈ M, inverse x ∈ M) ∧ (∀ x ∈ M, tripleCycle x ∈ M) ∧
      (∀ x ∈ M, tripleSwap x ∈ M)) := by definability
  apply hd.of_iff
  intro v
  constructor
  · intro h
    exact ⟨fun _ hx _ hy ↦ h.doubleton hx hy,fun _ hx _ hy ↦ h.prod hx hy,
      fun _ hx _ hy ↦ h.membershipRestriction hx hy,fun _ hx _ hy ↦ h.diff hx hy,
      fun _ hx _ hy ↦ h.inter hx hy,fun _ hx ↦ h.sUnion hx,fun _ hx ↦ h.domain hx,
      fun _ hx ↦ h.inverse hx,fun _ hx ↦ h.tripleCycle hx,fun _ hx ↦ h.tripleSwap hx⟩
  · rintro ⟨hd,hp,hm,hs,hi,hu,hdom,hinv,hcyc,hswap⟩
    exact ⟨fun hx hy ↦ hd _ hx _ hy,fun hx hy ↦ hp _ hx _ hy,
      fun hx hy ↦ hm _ hx _ hy,fun hx hy ↦ hs _ hx _ hy,
      fun hx hy ↦ hi _ hx _ hy,fun hx ↦ hu _ hx,fun hx ↦ hdom _ hx,
      fun hx ↦ hinv _ hx,fun hx ↦ hcyc _ hx,fun hx ↦ hswap _ hx⟩

/-- A native operation-elimination result with one distinguished free
hole. The source free assignment is raw; its hole read and agreement on
ordinary names are the exact semantic hypotheses. -/
def IsInternalSetOperationElimination (F : V → V) (s X n t p q : V) : Prop :=
  IsInternalBoundedFormula X n q ∧
    ∀ M ε η v : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      ε ∈ M ^ X → IsInternalAssignment M n v →
      η ‘ s = F (internalSetSubstitutionValues M ε v t) →
      (∀ i ∈ X, η ‘ i = ε ‘ i) →
      (InternalSetEval M X ε v q ↔ InternalSetEval M (insert s X) η v p)

instance IsInternalSetOperationElimination.definable (F : V → V)
    [ℒₛₑₜ-function₁[V] F] : Language.DefinableRel₆ ℒₛₑₜ (IsInternalSetOperationElimination F) := by
  unfold IsInternalSetOperationElimination
  apply Language.Definable.and
  · definability
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · exact Language.DefinablePred.comp
          (P := fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
          (Language.DefinableFunction.projection 3)
      · apply Language.Definable.imp
        · definability
        · apply Language.Definable.imp
          · definability
          · apply Language.Definable.imp
            · change Language.Definable ℒₛₑₜ (fun v : Fin 10 → V ↦
                (v 1) ‘ (v 4) = F (internalSetSubstitutionValues (v 3) (v 2) (v 0) (v 7)))
              exact Language.Definable.substitution
                (f := ![(fun v : Fin 10 → V ↦ (v 1) ‘ (v 4)),
                  (fun v ↦ F (internalSetSubstitutionValues (v 3) (v 2) (v 0) (v 7)))])
                Language.Definable.eq (by
                  intro i
                  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ Fin.elim0 l) j) i
                  · exact Language.DefinableFunction₂.comp (F := value) (.projection 1) (.projection 4)
                  · exact Language.DefinableFunction₁.comp (F := F)
                      (Language.DefinableFunction₄.comp (F := internalSetSubstitutionValues)
                        (.projection 3) (.projection 2) (.projection 0) (.projection 7)))
            · apply Language.Definable.imp
              · definability
              · apply Language.Definable.biconditional
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 3)
                    (Language.DefinableFunction.projection 5)
                    (Language.DefinableFunction.projection 2)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 9)
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 3)
                    (Language.DefinableFunction₂.comp (F := insert)
                      (Language.DefinableFunction.projection 4)
                      (Language.DefinableFunction.projection 5))
                    (Language.DefinableFunction.projection 1)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 8)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_without_hole {X s n z : V}
    (hz : IsInternalSetTerm (insert s X) n z) (hs : z ≠ internalSetFvar s) :
    IsInternalSetTerm X n z := by
  refine ⟨hz.1,?_⟩
  rcases hz.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact Or.inl ⟨i,hi,rfl⟩
  · rcases (show i = s ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hs rfl).elim
    · exact Or.inr ⟨i,hi,rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

namespace InternalSetBoundedOperationPresentation
variable {k : V} {F : V → V}

private theorem atom (P : InternalSetBoundedOperationPresentation k F)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε η v : V, IsTransitive M →
        IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        η ‘ s = F (internalSetSubstitutionValues M ε v t) →
        (∀ i ∈ X, η ‘ i = ε ‘ i) →
        (InternalSetEval M X ε v q ↔ InternalSetAtomicTruth η v r z u) := by
  by_cases hzS : z = internalSetFvar s
  · subst z
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · refine ⟨internalSetVerum,.verum hz.1,?_⟩
        intro M ε η v _hM _hC _hε hv _hHole _hAgree
        rw [internalSetAtomicTruth_eq]
        exact iff_of_true (internalSetEval_verum hv) rfl
      · refine ⟨internalSetFalsum,.falsum hz.1,?_⟩
        intro M ε η v _hM _hC _hε _hv _hHole _hAgree
        rw [internalSetAtomicTruth_mem]
        exact iff_of_false (internalSetEval_falsum _ _ _ _) (mem_irrefl _)
    · have hu' := term_without_hole hu huS
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · obtain ⟨q,hq,hEval⟩ := P.graph hu' ht
        refine ⟨q,hq,?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv,internalSetAtomicTruth_eq,
          internalSetTermValue_fvar,hHole,hu'.value_eq_of_free_agree (v := v) hAgree]
        exact eq_comm
      · have h0 := bound_zero (X := X) hu'.1
        obtain ⟨q,hq,hEval⟩ := P.graph h0 (internalSetShiftMap_mem_function ht)
        refine ⟨internalSetMembershipBex u q,hq.bex hu',?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBex hv hu' hq.formula,
          internalSetAtomicTruth_mem,internalSetTermValue_fvar,hHole,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        have he (a : V) (ha : a ∈ M) :
            InternalSetEval M X ε (assignmentPrepend M n a v) q ↔
              a = F (internalSetSubstitutionValues M ε v t) := by
          rw [hEval M ε _ hM hC hε (hv.prepend ha),internalSetTermValue_bvar,
            assignmentPrepend_zero hv ha,internalSetSubstitutionValues_shiftMap ht hε hv ha]
        constructor
        · rintro ⟨a,ha,hau,hq⟩
          exact (he a ha).mp hq ▸ hau
        · intro hF
          have hFM := P.value_mem M _ hM hC
            (internalSetSubstitutionValues_mem_function ht hε hv)
          exact ⟨_,hFM,hF,(he _ hFM).mpr rfl⟩
  · have hz' := term_without_hole hz hzS
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · obtain ⟨q,hq,hEval⟩ := P.graph hz' ht
        refine ⟨q,hq,?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv,internalSetAtomicTruth_eq,
          internalSetTermValue_fvar,hHole,hz'.value_eq_of_free_agree (v := v) hAgree]
      · obtain ⟨q,hq,hEval⟩ := P.mem hz' ht
        refine ⟨q,hq,?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv,internalSetAtomicTruth_mem,
          internalSetTermValue_fvar,hHole,hz'.value_eq_of_free_agree (v := v) hAgree]
    · have hu' := term_without_hole hu huS
      refine ⟨internalSetRel r z u,.rel hr hz' hu',?_⟩
      intro M ε η v _hM _hC _hε hv _hHole hAgree
      rw [internalSetEval_rel hv hr hz' hu']
      unfold InternalSetAtomicTruth
      rw [hz'.value_eq_of_free_agree (v := v) hAgree,
        hu'.value_eq_of_free_agree (v := v) hAgree]

/-- Eliminate a distinguished native free name from every native
membership-bounded formula. This is a definable native structural
induction, not induction on quotations of external formulas. -/
theorem exists_free_elimination (P : InternalSetBoundedOperationPresentation k F)
    [ℒₛₑₜ-function₁[V] F] {s X n p : V}
    (hp : IsInternalBoundedFormula (insert s X) n p)
    {t : V} (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ q, IsInternalSetOperationElimination F s X n t p q := by
  have hAll : ∀ t ∈ internalSetTerms X n ^ k,
      ∃ q, IsInternalSetOperationElimination F s X n t p q := by
    apply hp.induction
      (fun n p ↦ ∀ t ∈ internalSetTerms X n ^ k,
        ∃ q, IsInternalSetOperationElimination F s X n t p q) (by
          apply Language.Definable.all
          apply Language.Definable.imp
          · definability
          · apply Language.Definable.exs
            exact Language.Definable.substitution
              (f := ![(fun _ : Fin 4 → V ↦ s),(fun _ ↦ X),(fun v ↦ v 2),
                (fun v ↦ v 1),(fun v ↦ v 3),(fun v ↦ v 0)])
              (IsInternalSetOperationElimination.definable F) (by
                intro i
                refine Fin.cases (.const s) (fun i ↦ Fin.cases (.const X) (fun i ↦
                  Fin.cases (.projection 2) (fun i ↦ Fin.cases (.projection 1) (fun i ↦
                    Fin.cases (.projection 3) (fun i ↦ Fin.cases (.projection 0)
                      (fun j ↦ Fin.elim0 j) i) i) i) i) i) i))
    · intro n r z u _hn hr hz hu t ht
      obtain ⟨q,hq,hEval⟩ := P.atom hr hz hu ht
      refine ⟨q,hq,?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_rel hv hr hz hu]
      exact hEval M ε η v hM hC hε hv hHole hAgree
    · intro n r z u _hn hr hz hu t ht
      obtain ⟨q,hq,hEval⟩ := P.atom hr hz hu ht
      refine ⟨internalSetNeg q,hq.neg,?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_neg hv hq.formula,internalSetEval_nrel hv hr hz hu]
      exact not_congr (hEval M ε η v hM hC hε hv hHole hAgree)
    · intro n hn t _ht
      refine ⟨internalSetVerum,.verum hn,?_⟩
      intro M ε η v _hM _hC _hε hv _hHole _hAgree
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hv)
    · intro n hn t _ht
      refine ⟨internalSetFalsum,.falsum hn,?_⟩
      intro M ε η v _hM _hC _hε _hv _hHole _hAgree
      exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
    · intro n p q hp hq ihp ihq t ht
      obtain ⟨a,ha⟩ := ihp t ht
      obtain ⟨b,hb⟩ := ihq t ht
      refine ⟨internalSetAnd a b,ha.1.and hb.1,?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_and hv ha.1.formula hb.1.formula,
        internalSetEval_and hv hp.formula hq.formula]
      exact and_congr (ha.2 M ε η v hM hC hε hv hHole hAgree)
        (hb.2 M ε η v hM hC hε hv hHole hAgree)
    · intro n p q hp hq ihp ihq t ht
      obtain ⟨a,ha⟩ := ihp t ht
      obtain ⟨b,hb⟩ := ihq t ht
      refine ⟨internalSetOr a b,ha.1.or hb.1,?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_or hv ha.1.formula hb.1.formula,
        internalSetEval_or hv hp.formula hq.formula]
      exact or_congr (ha.2 M ε η v hM hC hε hv hHole hAgree)
        (hb.2 M ε η v hM hC hε hv hHole hAgree)
    · intro n u p hu hp ih t ht
      obtain ⟨q,hq⟩ := ih (internalSetShiftMap X n t) (internalSetShiftMap_mem_function ht)
      by_cases huS : u = internalSetFvar s
      · subst u
        obtain ⟨r,hr,hEval⟩ := P.ball ht hq.1
        refine ⟨r,hr,?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv,
          internalSetEval_membershipBall hv hu hp.formula,
          internalSetTermValue_fvar,hHole]
        apply forall_congr'
        intro a
        apply imp_congr_right
        intro ha
        apply imp_congr_right
        intro _hF
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
      · have hu' := term_without_hole hu huS
        refine ⟨internalSetMembershipBall u q,hq.1.ball hu',?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBall hv hu' hq.1.formula,
          internalSetEval_membershipBall hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply forall_congr'
        intro a
        apply imp_congr_right
        intro ha
        apply imp_congr_right
        intro _hU
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
    · intro n u p hu hp ih t ht
      obtain ⟨q,hq⟩ := ih (internalSetShiftMap X n t) (internalSetShiftMap_mem_function ht)
      by_cases huS : u = internalSetFvar s
      · subst u
        obtain ⟨r,hr,hEval⟩ := P.bex ht hq.1
        refine ⟨r,hr,?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv,
          internalSetEval_membershipBex hv hu hp.formula,
          internalSetTermValue_fvar,hHole]
        apply exists_congr
        intro a
        apply and_congr_right
        intro ha
        apply and_congr_right
        intro _hF
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
      · have hu' := term_without_hole hu huS
        refine ⟨internalSetMembershipBex u q,hq.1.bex hu',?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBex hv hu' hq.1.formula,
          internalSetEval_membershipBex hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply exists_congr
        intro a
        apply and_congr_right
        intro ha
        apply and_congr_right
        intro _hU
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
  exact hAll t ht

end InternalSetBoundedOperationPresentation
/-- The semantic contract for one actual native body transformer.
Only term values, not their syntax codes, are placed in the carrier. -/
def IsInternalSetBoundedFunctionElimination (F : V → V) (X n t p q : V) : Prop :=
  IsInternalBoundedFormula X n q ∧
    ∀ M ε v : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      ε ∈ M ^ X → IsInternalAssignment M n v →
      (InternalSetEval M X ε v q ↔
        InternalSetEval M X ε
          (assignmentPrepend M n (F (internalSetSubstitutionValues M ε v t)) v) p)

/-- Full native bounded substitution for a function. Unlike a bounded
graph, this contract handles arbitrary native bodies and binder depths. -/
def IsInternalSetBoundedFunctionCertificate (k : V) (F : V → V) : Prop :=
  (∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M) ∧
  ∀ X n t p : V, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    ∃ q, IsInternalSetBoundedFunctionElimination F X n t p q

namespace InternalSetBoundedOperationPresentation
variable {k : V} {F : V → V}

/-- Bounded enumeration gives a full native substitution certificate.
The free hole is the context set X itself, fresh by Foundation. Its
temporary assignment is a graph over M, never an additional member of M. -/
theorem certificate (P : InternalSetBoundedOperationPresentation k F)
    [ℒₛₑₜ-function₁[V] F] : IsInternalSetBoundedFunctionCertificate k F := by
  classical
  refine ⟨P.value_mem,?_⟩
  intro X n t p ht hp
  have hXY : X ⊆ insert X X := by intro i hi; simp [hi]
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hHoleTerm : IsInternalSetTerm (insert X X) n (internalSetFvar X) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn,by simp⟩
  have hp' := hp.mono_free hXY
  have hBody := internalSetBoundedInstantiateBody_bounded hHoleTerm hp'
  obtain ⟨q,hq⟩ := P.exists_free_elimination hBody ht
  refine ⟨q,hq.1,?_⟩
  intro M ε v hM hC hε hv
  let a := F (internalSetSubstitutionValues M ε v t)
  have ha : a ∈ M := P.value_mem M _ hM hC
    (internalSetSubstitutionValues_mem_function ht hε hv)
  let G : V → V := fun i ↦ if i = X then a else ε ‘ i
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : ℒₛₑₜ-relation[V] (fun z i : V ↦
        (i = X ∧ z = a) ∨ (i ≠ X ∧ z = ε ‘ i)) := by
      apply Language.Definable.or
      · apply Language.Definable.and
        · definability
        · exact Language.Definable.substitution
            (f := ![(fun v : Fin 2 → V ↦ v 0),(fun _ ↦ a)]) Language.Definable.eq
            (by
              intro i
              exact Fin.cases (.projection 0)
                (fun j ↦ Fin.cases (.const a) (fun l ↦ Fin.elim0 l) j) i)
      · definability
    apply hd.of_iff
    intro w
    change w 0 = G (w 1) ↔ _
    by_cases h : w 1 = X <;> simp [G,h]
  let η := classFunctionRestriction G hG (insert X X)
  have hGmem (i : V) (hi : i ∈ insert X X) : G i ∈ M := by
    rcases (show i = X ∨ i ∈ X from by simpa using hi) with rfl | hi
    · simpa only [G,if_pos rfl] using ha
    · have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
      simpa only [G,if_neg hne] using
        range_subset_of_mem_function hε _ (value_mem_range hε hi)
  have hη : η ∈ M ^ insert X X := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hz
      exact kpair_mem_iff.mpr ⟨hi,hGmem i hi⟩
    · intro i hi
      exact ⟨G i,kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,
        fun y hy ↦ (kpair_mem_classFunctionRestriction.mp hy).2⟩
  have hηValue (i : V) (hi : i ∈ insert X X) : η ‘ i = G i :=
    value_eq_of_kpair_mem hη (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)
  have hHole : η ‘ X = a := by
    rw [hηValue X (by simp)]
    simp only [G,if_pos rfl]
  have hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i := by
    intro i hi
    rw [hηValue i (hXY i hi)]
    have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
    exact show (if i = X then a else ε ‘ i) = ε ‘ i from if_neg hne
  rw [hq.2 M ε η v hM hC hε hv hHole hAgree,
    internalSetEval_boundedInstantiateBody hHoleTerm hp'.formula hη hv,
    internalSetTermValue_fvar,hHole]
  exact (internalSetEval_mono_free hp.formula hXY (hv.prepend ha)
    (fun i hi ↦ (hAgree i hi).symm)).symm

end InternalSetBoundedOperationPresentation

namespace IsInternalSetBoundedFunctionCertificate
variable {k : V} {F G : V → V}

theorem value_mem (C : IsInternalSetBoundedFunctionCertificate k F)
    {M w : V} (hM : IsTransitive M)
    (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hw : w ∈ M ^ k) : F w ∈ M :=
  C.1 M w hM hC hw

theorem eliminate (C : IsInternalSetBoundedFunctionCertificate k F)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ q, IsInternalSetBoundedFunctionElimination F X n t p q := C.2 X n t p ht hp

/-- Every native input projection has a genuine bounded substitution
certificate, at every native arity containing that input. -/
theorem projection {i : V} (hi : i ∈ k) :
    IsInternalSetBoundedFunctionCertificate k (fun w : V ↦ w ‘ i) := by
  refine ⟨?_,?_⟩
  · intro M w _hM _hC hw
    exact range_subset_of_mem_function hw _ (value_mem_range hw hi)
  · intro X n t p ht hp
    have hti : IsInternalSetTerm X n (t ‘ i) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    refine ⟨internalSetBoundedInstantiateBody X n (t ‘ i) p,
      internalSetBoundedInstantiateBody_bounded hti hp,?_⟩
    intro M ε v _hM _hC hε hv
    rw [internalSetEval_boundedInstantiateBody hti hp.formula hε hv]
    change InternalSetEval M X ε
        (assignmentPrepend M n (internalSetTermValue ε v (t ‘ i)) v) p ↔
      InternalSetEval M X ε
        (assignmentPrepend M n ((internalSetSubstitutionValues M ε v t) ‘ i) v) p
    rw [internalSetSubstitutionValues_value ht hε hv hi]

/-- Extensional equality of raw operations preserves the full native
certificate; no typed-environment restriction is hidden in this rule. -/
theorem congr (C : IsInternalSetBoundedFunctionCertificate k F)
    (h : ∀ w, F w = G w) : IsInternalSetBoundedFunctionCertificate k G := by
  have he : F = G := funext h
  exact he ▸ C

end IsInternalSetBoundedFunctionCertificate
end LO.FirstOrder.SetTheory
