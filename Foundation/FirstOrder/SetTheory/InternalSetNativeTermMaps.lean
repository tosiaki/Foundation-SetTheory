module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationContext

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The native identity bound-term graph over an arbitrary native domain. -/
noncomputable def internalSetBoundIdentity (n : V) : V :=
  classFunctionRestriction internalSetBvar (by definability) n

/-- Free-name identity on an arbitrary set of native names, not only omega. -/
noncomputable def internalSetFreeIdentity (X : V) : V :=
  classFunctionRestriction internalSetFvar (by definability) X

instance internalSetBoundIdentity.definable : ℒₛₑₜ-function₁[V] internalSetBoundIdentity := by
  have hd : ℒₛₑₜ-relation[V] (fun f n ↦ ∀ p, p ∈ f ↔ ∃ i ∈ n, p = ⟨i,internalSetBvar i⟩ₖ) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff,internalSetBoundIdentity,mem_classFunctionRestriction]
  rfl

instance internalSetFreeIdentity.definable : ℒₛₑₜ-function₁[V] internalSetFreeIdentity := by
  have hd : ℒₛₑₜ-relation[V] (fun f X ↦ ∀ p, p ∈ f ↔ ∃ i ∈ X, p = ⟨i,internalSetFvar i⟩ₖ) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff,internalSetFreeIdentity,mem_classFunctionRestriction]
  rfl

theorem internalSetBoundIdentity_value {n i : V} (hi : i ∈ n) :
    (internalSetBoundIdentity n) ‘ i = internalSetBvar i := by
  change (classFunctionRestriction internalSetBvar (by definability) n) ‘ i = _
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

theorem internalSetFreeIdentity_value {X i : V} (hi : i ∈ X) :
    (internalSetFreeIdentity X) ‘ i = internalSetFvar i := by
  change (classFunctionRestriction internalSetFvar (by definability) X) ‘ i = _
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

theorem internalSetBoundIdentity_mem_function {X n : V} (hn : n ∈ (ω : V)) :
    internalSetBoundIdentity n ∈ internalSetTerms X n ^ n := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_iff.mpr ⟨hi,mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr ⟨hn,hi⟩)⟩
  · intro i hi
    refine ⟨internalSetBvar i,kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,?_⟩
    intro y hy
    exact (kpair_mem_classFunctionRestriction.mp hy).2

theorem internalSetFreeIdentity_mem_function {X m : V} (hm : m ∈ (ω : V)) :
    internalSetFreeIdentity X ∈ internalSetTerms X m ^ X := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_iff.mpr ⟨hi,mem_internalSetTerms.mpr (isInternalSetTerm_fvar_iff.mpr ⟨hm,hi⟩)⟩
  · intro i hi
    refine ⟨internalSetFvar i,kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,?_⟩
    intro y hy
    exact (kpair_mem_classFunctionRestriction.mp hy).2

/-- Native term-map cons with all source and target contexts explicit. -/
noncomputable def internalSetTermCons (X m n t b : V) : V :=
  assignmentPrepend (internalSetTerms X m) n t b

instance internalSetTermCons.definable : Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 5 → V ↦ internalSetTermCons (w 0) (w 1) (w 2) (w 3) (w 4)) := by
  unfold internalSetTermCons
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := internalSetTerms)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction.projection 3)
    (Language.DefinableFunction.projection 4)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetTermCons_mem_function {X m n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) :
    internalSetTermCons X m n t b ∈ internalSetTerms X m ^ succ n :=
  (IsInternalAssignment.prepend ⟨hn,hb⟩ (mem_internalSetTerms.mpr ht)).2

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetTermCons_zero {X m n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) :
    (internalSetTermCons X m n t b) ‘ (0 : V) = t :=
  assignmentPrepend_zero ⟨hn,hb⟩ (mem_internalSetTerms.mpr ht)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetTermCons_succ {X m n t b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) (hi : i ∈ n) :
    (internalSetTermCons X m n t b) ‘ (succ i) = b ‘ i :=
  assignmentPrepend_succ ⟨hn,hb⟩ (mem_internalSetTerms.mpr ht) hi

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A convenient value form of the existing native function extensionality. -/
theorem nativeFunction_eq_of_values {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D)
    (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g := by
  apply function_ext hf hg
  intro i hi y _hy hiy
  letI := IsFunction.of_mem hg
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hi)).mp
  exact (h i hi).symm.trans (value_eq_of_kpair_mem hf hiy)

theorem internalSetSubstitutionValues_freeIdentityOn {A X m ε v : V}
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A m v) :
    internalSetSubstitutionValues A ε v (internalSetFreeIdentity X) = ε := by
  have hf := internalSetFreeIdentity_mem_function (X := X) hv.1
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hf hε hv) hε
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε hv hi,
    internalSetFreeIdentity_value hi,internalSetTermValue_fvar]

theorem internalSetSubstitutionValues_boundIdentity {A X n ε v : V}
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v (internalSetBoundIdentity n) = v := by
  have hb := internalSetBoundIdentity_mem_function (X := X) hv.1
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hb hε hv) hv.2
  intro i hi
  rw [internalSetSubstitutionValues_value hb hε hv hi,
    internalSetBoundIdentity_value hi,internalSetTermValue_bvar]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetSubstitutionValues_termCons {A X m n ε v t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A m v) :
    internalSetSubstitutionValues A ε v (internalSetTermCons X m n t b) =
      assignmentPrepend A n (internalSetTermValue ε v t)
        (internalSetSubstitutionValues A ε v b) := by
  have hc := internalSetTermCons_mem_function hn hb ht
  have hvb := internalSetSubstitutionValues_assignment hn hb hε hv
  have hta := ht.value_mem hε hv
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hc hε hv)
    (hvb.prepend hta).2
  intro i hi
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
  · rw [internalSetSubstitutionValues_value hc hε hv hi,
      internalSetTermCons_zero hn hb ht,assignmentPrepend_zero hvb hta]
  · rw [internalSetSubstitutionValues_value hc hε hv hi,
      internalSetTermCons_succ hn hb ht hj,assignmentPrepend_succ hvb hta hj,
      internalSetSubstitutionValues_value hb hε hv hj]

end LO.FirstOrder.SetTheory
