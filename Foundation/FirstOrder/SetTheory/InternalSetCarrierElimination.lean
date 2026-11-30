module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationContext

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open scoped Classical

/-- Carrier-free positive atomic syntax. The distinguished name is
replaced by truth constants whenever it occurs in an atom. -/
noncomputable def internalCarrierAtom (k r t u : V) : V :=
  if t = internalSetFvar k then
    if r = (0 : V) ∧ u = internalSetFvar k then internalSetVerum else internalSetFalsum
  else if u = internalSetFvar k then
    if r = (1 : V) then internalSetVerum else internalSetFalsum
  else internalSetRel r t u

instance internalCarrierAtom.definable : ℒₛₑₜ-function₄[V] internalCarrierAtom := by
  have hd : ℒₛₑₜ-relation₅[V] (fun z k r t u ↦
      (t = internalSetFvar k ∧ r = (0 : V) ∧ u = internalSetFvar k ∧ z = internalSetVerum) ∨
      (t = internalSetFvar k ∧ ¬(r = (0 : V) ∧ u = internalSetFvar k) ∧ z = internalSetFalsum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r = (1 : V) ∧ z = internalSetVerum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r ≠ (1 : V) ∧ z = internalSetFalsum) ∨
      (t ≠ internalSetFvar k ∧ u ≠ internalSetFvar k ∧ z = internalSetRel r t u)) := by
    definability
  apply hd.of_iff
  intro w
  change w 0 = internalCarrierAtom (w 1) (w 2) (w 3) (w 4) ↔ _
  unfold internalCarrierAtom
  split_ifs <;> simp_all

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem term_without_carrier {X k n t : V}
    (ht : IsInternalSetTerm (insert k X) n t) (hk : t ≠ internalSetFvar k) :
    IsInternalSetTerm X n t := by
  refine ⟨ht.1,?_⟩
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact Or.inl ⟨i,hi,rfl⟩
  · rcases (show i = k ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hk rfl).elim
    · exact Or.inr ⟨i,hi,rfl⟩

theorem internalCarrierAtom_formula {X k n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    IsInternalSetFormula X n (internalCarrierAtom k r t u) := by
  unfold internalCarrierAtom
  split_ifs with htk hru huk hr1
  · exact isInternalSetFormula_verum_iff.mpr ht.1
  · exact isInternalSetFormula_falsum_iff.mpr ht.1
  · exact isInternalSetFormula_verum_iff.mpr ht.1
  · exact isInternalSetFormula_falsum_iff.mpr ht.1
  · exact isInternalSetFormula_rel_iff.mpr
      ⟨ht.1,hr,term_without_carrier ht htk,term_without_carrier hu huk⟩

/-- Exact positive atomic semantics. The source free graph is arbitrary,
apart from its distinguished carrier value and agreement on ordinary names. -/
theorem internalCarrierAtom_eval {A X k n ε η v r t u : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    InternalSetEval A X ε v (internalCarrierAtom k r t u) ↔
      InternalSetAtomicTruth η v r t u := by
  by_cases htk : t = internalSetFvar k
  · subst t
    by_cases huk : u = internalSetFvar k
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · simp only [internalCarrierAtom,if_pos,internalSetAtomicTruth_eq,
          internalSetTermValue_fvar,hCarrier]
        exact iff_of_true (internalSetEval_verum hv) True.intro
      · simp only [internalCarrierAtom,ofNat_eq_iff,
          internalSetAtomicTruth_mem,internalSetTermValue_fvar,hCarrier]
        exact iff_of_false (internalSetEval_falsum _ _ _ _) (mem_irrefl A)
    · have hu' := term_without_carrier hu huk
      have huA := hu'.value_mem hε hv
      have huEq := hu'.value_eq_of_free_agree (v := v) hAgree
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · simp only [internalCarrierAtom,huk,and_false,if_false,if_pos,
          internalSetAtomicTruth_eq,internalSetTermValue_fvar,hCarrier]
        rw [huEq]
        refine iff_of_false (internalSetEval_falsum _ _ _ _) ?_
        intro he
        exact mem_irrefl A (he.symm ▸ huA)
      · simp only [internalCarrierAtom,ofNat_eq_iff,if_pos,
          internalSetAtomicTruth_mem,internalSetTermValue_fvar,hCarrier]
        rw [huEq]
        exact iff_of_false (internalSetEval_falsum _ _ _ _)
          (fun h ↦ mem_irrefl A (hA.transitive _ huA _ h))
  · have ht' := term_without_carrier ht htk
    have htA := ht'.value_mem hε hv
    have htEq := ht'.value_eq_of_free_agree (v := v) hAgree
    by_cases huk : u = internalSetFvar k
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · simp only [internalCarrierAtom,htk,if_false,if_pos,ofNat_eq_iff,
          internalSetAtomicTruth_eq,internalSetTermValue_fvar,hCarrier]
        rw [htEq]
        refine iff_of_false (internalSetEval_falsum _ _ _ _) ?_
        intro he
        exact mem_irrefl A (he ▸ htA)
      · simp only [internalCarrierAtom,htk,if_false,if_pos,
          internalSetAtomicTruth_mem,internalSetTermValue_fvar,hCarrier]
        rw [htEq]
        exact iff_of_true (internalSetEval_verum hv) htA
    · have hu' := term_without_carrier hu huk
      simp only [internalCarrierAtom,htk,huk,if_false]
      rw [internalSetEval_rel hv hr ht' hu']
      unfold InternalSetAtomicTruth
      rw [htEq,hu'.value_eq_of_free_agree hAgree]


/-- A native carrier-elimination certificate. Correctness only compares
two set-sized evaluators. The source free graph is deliberately raw:
its carrier read and ordinary reads are the precise assumptions needed. -/
def IsInternalCarrierElimination (k X n p q : V) : Prop :=
  IsInternalSetFormula X n q ∧
    ∀ A M ε η v, IsTransitive A → A ⊆ M →
      IsInternalAssignment A n v → ε ∈ A ^ X →
      η ‘ k = A → (∀ i ∈ X, η ‘ i = ε ‘ i) →
      (InternalSetEval M (insert k X) η v p ↔ InternalSetEval A X ε v q)

instance IsInternalCarrierElimination.definable :
    ℒₛₑₜ-relation₅[V] IsInternalCarrierElimination := by
  unfold IsInternalCarrierElimination
  apply Language.Definable.and
  · definability
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.imp
        · definability
        · apply Language.Definable.imp
          · definability
          · apply Language.Definable.imp
            · definability
            · apply Language.Definable.imp
              · definability
              · apply Language.Definable.biconditional
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 3)
                    (Language.DefinableFunction₂.comp (F := insert)
                      (Language.DefinableFunction.projection 5)
                      (Language.DefinableFunction.projection 6))
                    (Language.DefinableFunction.projection 1)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 8)
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 4)
                    (Language.DefinableFunction.projection 6)
                    (Language.DefinableFunction.projection 2)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 9)

/-- Eliminate every occurrence of one distinguished native free name
from an arbitrary native bounded formula. If k is absent from X, the
target grammar literally excludes it. Bounds by that name become
unrestricted quantifiers over A; ordinary bounds remain bounded.

The existential output is obtained by definable native structural
induction, including internally nonstandard codes and binder depths.
No ambient truth predicate or object-level choice is used. -/
theorem IsInternalBoundedFormula.exists_carrierElimination {X k n p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p) :
    ∃ q, IsInternalCarrierElimination k X n p q := by
  apply hp.induction (fun n p ↦ ∃ q, IsInternalCarrierElimination k X n p q)
    (by
      apply Language.Definable.exs
      exact Language.DefinableRel₅.comp (P := IsInternalCarrierElimination)
        (Language.DefinableFunction.const k) (Language.DefinableFunction.const X)
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.projection 2)
        (Language.DefinableFunction.projection 0))
  · intro n r t u _ hr ht hu
    refine ⟨internalCarrierAtom k r t u,internalCarrierAtom_formula hr ht hu,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_rel (hv.mono_carrier hAM) hr ht hu]
    exact (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n r t u _ hr ht hu
    have hAtom := internalCarrierAtom_formula hr ht hu
    refine ⟨internalSetNeg (internalCarrierAtom k r t u),hAtom.neg,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_nrel (hv.mono_carrier hAM) hr ht hu,internalSetEval_neg hv hAtom]
    exact not_congr (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n hn
    refine ⟨internalSetVerum,isInternalSetFormula_verum_iff.mpr hn,?_⟩
    intro A M ε η v _ hAM hv _ _ _
    exact iff_of_true (internalSetEval_verum (hv.mono_carrier hAM))
      (internalSetEval_verum hv)
  · intro n hn
    refine ⟨internalSetFalsum,isInternalSetFormula_falsum_iff.mpr hn,?_⟩
    intro A M ε η v _ _ _ _ _ _
    exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
  · intro n p q hp hq ihp ihq
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    refine ⟨internalSetAnd a b,isInternalSetFormula_and_iff.mpr ⟨ha.1,hb.1⟩,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_and (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_and hv ha.1 hb.1]
    exact and_congr (ha.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (hb.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n p q hp hq ihp ihq
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    refine ⟨internalSetOr a b,isInternalSetFormula_or_iff.mpr ⟨ha.1,hb.1⟩,?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_or (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_or hv ha.1 hb.1]
    exact or_congr (ha.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (hb.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n t p ht hp ih
    obtain ⟨q,hq⟩ := ih
    by_cases htk : t = internalSetFvar k
    · subst t
      refine ⟨internalSetAll q,isInternalSetFormula_all_iff.mpr ⟨ht.1,hq.1⟩,?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBall (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_all hv hq.1,internalSetTermValue_fvar,hCarrier]
      constructor
      · intro h x hxA
        have hx := h x (hAM _ hxA) hxA
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mp hx
      · intro h x _hxM hxA
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr (h x hxA)
    · have ht' := term_without_carrier ht htk
      refine ⟨internalSetMembershipBall t q,internalSetMembershipBall_source_formula ht' hq.1,?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBall (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_membershipBall hv ht' hq.1,
        ht'.value_eq_of_free_agree (v := v) hAgree]
      constructor
      · intro h x hxA hxt
        have hx := h x (hAM _ hxA) hxt
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mp hx
      · intro h x _hxM hxt
        have hxA := hA.transitive _ (ht'.value_mem hε hv) x hxt
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr
          (h x hxA hxt)
  · intro n t p ht hp ih
    obtain ⟨q,hq⟩ := ih
    by_cases htk : t = internalSetFvar k
    · subst t
      refine ⟨internalSetExs q,isInternalSetFormula_exs_iff.mpr ⟨ht.1,hq.1⟩,?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBex (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_exs hv hq.1,internalSetTermValue_fvar,hCarrier]
      constructor
      · rintro ⟨x,_hxM,hxA,hx⟩
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact ⟨x,hxA,(hq.2 A M ε η _ hA hAM (hv.prepend hxA)
          hε hCarrier hAgree).mp hx⟩
      · rintro ⟨x,hxA,hx⟩
        refine ⟨x,hAM _ hxA,hxA,?_⟩
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr hx
    · have ht' := term_without_carrier ht htk
      refine ⟨internalSetMembershipBex t q,internalSetMembershipBex_source_formula ht' hq.1,?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBex (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_membershipBex hv ht' hq.1,
        ht'.value_eq_of_free_agree (v := v) hAgree]
      constructor
      · rintro ⟨x,_hxM,hxt,hx⟩
        have hxA := hA.transitive _ (ht'.value_mem hε hv) x hxt
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact ⟨x,hxA,hxt,(hq.2 A M ε η _ hA hAM (hv.prepend hxA)
          hε hCarrier hAgree).mp hx⟩
      · rintro ⟨x,hxA,hxt,hx⟩
        refine ⟨x,hAM _ hxA,hxt,?_⟩
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr hx

end LO.FirstOrder.SetTheory
