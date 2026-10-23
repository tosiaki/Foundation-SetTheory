module

public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosureBounded
public import Foundation.FirstOrder.SetTheory.InternalSetAxiomMatrixBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFixedAxiomsBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Compile a fixed schema template and close exactly its free names.
Arguments q,W. The native source and matrix are both bounded in W. -/
def boundedInternalSetSchemaAxiomWitness {n : ℕ} (a : InternalSetFormulaTemplate n 0) :
    Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2
    ((boundedInternalSetFormulaTemplateWitness a).subst ![#0,#1,#3] ⋏
      boundedInternalSetUnivClosureWitness.subst ![#2,#0,#3]))

theorem boundedInternalSetSchemaAxiomWitness_membershipBounded {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) :
    IsMembershipBounded (boundedInternalSetSchemaAxiomWitness a) :=
  .bex #1 (.bex #2
    (.and ((boundedInternalSetFormulaTemplateWitness_membershipBounded a).subst _)
      (boundedInternalSetUnivClosureWitness_membershipBounded.subst _)))

def boundedInternalSetSeparationAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetSchemaAxiomWitness separationTemplate

def boundedInternalSetReplacementAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetSchemaAxiomWitness replacementTemplate

theorem boundedInternalSetSeparationAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSeparationAxiomWitness :=
  boundedInternalSetSchemaAxiomWitness_membershipBounded _

theorem boundedInternalSetReplacementAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetReplacementAxiomWitness :=
  boundedInternalSetSchemaAxiomWitness_membershipBounded _

/-- Concrete axiom recognition has no infinite native theory parameter.
Only the tested code and a finite-certificate support are inputs. -/
def boundedInternalSetZFAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetFixedZFAxiom.subst ![#0] ⋎
    boundedInternalSetSeparationAxiomWitness ⋎ boundedInternalSetReplacementAxiomWitness

def boundedInternalSetZFCAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetFixedZFCAxiom.subst ![#0] ⋎
    boundedInternalSetSeparationAxiomWitness ⋎ boundedInternalSetReplacementAxiomWitness

theorem boundedInternalSetZFAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetZFAxiomWitness :=
  .or (boundedInternalSetFixedZFAxiom_membershipBounded.subst _)
    (.or boundedInternalSetSeparationAxiomWitness_membershipBounded
      boundedInternalSetReplacementAxiomWitness_membershipBounded)

theorem boundedInternalSetZFCAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetZFCAxiomWitness :=
  .or (boundedInternalSetFixedZFCAxiom_membershipBounded.subst _)
    (.or boundedInternalSetSeparationAxiomWitness_membershipBounded
      boundedInternalSetReplacementAxiomWitness_membershipBounded)

def internalSetSeparationAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ boundedInternalSetSeparationAxiomWitness.subst ![#1,#0]

def internalSetReplacementAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ boundedInternalSetReplacementAxiomWitness.subst ![#1,#0]

def internalSetZFAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ boundedInternalSetZFAxiomWitness.subst ![#1,#0]

def internalSetZFCAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ boundedInternalSetZFCAxiomWitness.subst ![#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetSchemaAxiomWitness_iff {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) (e : Fin 2 → V) :
    V ⊧/e (boundedInternalSetSchemaAxiomWitness a) ↔
      ∃ p ∈ e 1, ∃ m ∈ e 1,
        (V ⊧/![m,p,e 1] (boundedInternalSetFormulaTemplateWitness a)) ∧
          V ⊧/![e 0,m,e 1] boundedInternalSetUnivClosureWitness := by
  simp [-Defined.eval_iff,boundedInternalSetSchemaAxiomWitness,Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetSchemaAxiomWitness_mono_support {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) {q W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![q,W] (boundedInternalSetSchemaAxiomWitness a)) :
    V ⊧/![q,D] (boundedInternalSetSchemaAxiomWitness a) := by
  obtain ⟨p,hp,m,hm,hMatrix,hClosure⟩ :=
    (eval_boundedInternalSetSchemaAxiomWitness_iff a ![q,W]).mp h
  exact (eval_boundedInternalSetSchemaAxiomWitness_iff a ![q,D]).mpr
    ⟨p,hWD _ hp,m,hWD _ hm,
      boundedInternalSetFormulaTemplateWitness_mono_support a hWD hMatrix,
      boundedInternalSetUnivClosureWitness_mono_support hWD hClosure⟩

theorem boundedInternalSetSchemaAxiomWitness_sound {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) {q W : V}
    (h : V ⊧/![q,W] (boundedInternalSetSchemaAxiomWitness a)) :
    ∃ p, IsInternalSetFormula (ω : V) (n : V) p ∧
      IsInternalSetUnivClosure q (a.nativeValue p) := by
  obtain ⟨p,_hp,m,_hm,hMatrix,hClosure⟩ :=
    (eval_boundedInternalSetSchemaAxiomWitness_iff a ![q,W]).mp h
  obtain ⟨hp,hEq⟩ := boundedInternalSetFormulaTemplateWitness_sound a hMatrix
  exact ⟨p,hp,hEq ▸ boundedInternalSetUnivClosureWitness_sound hClosure⟩

theorem exists_hf_boundedInternalSetSchemaAxiomWitness {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) {p q : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hq : IsInternalSetUnivClosure q (a.nativeValue p)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q,W] (boundedInternalSetSchemaAxiomWitness a) := by
  obtain ⟨A,hA,hMatrix⟩ := exists_hf_boundedInternalSetFormulaTemplateWitness a hp
  obtain ⟨B,hB,hClosure⟩ := exists_hf_boundedInternalSetUnivClosureWitness hq
  let W : V := insert p (insert (a.nativeValue p) (A ∪ B))
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hp.mem_cumulativeHierarchy_omega
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (a.formula hp).mem_cumulativeHierarchy_omega
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB))
  have hAW : A ⊆ W := fun x hx ↦ by simp [W,hx]
  have hBW : B ⊆ W := fun x hx ↦ by simp [W,hx]
  exact ⟨W,hW,(eval_boundedInternalSetSchemaAxiomWitness_iff a ![q,W]).mpr
    ⟨p,by simp [W],a.nativeValue p,by simp [W],
      boundedInternalSetFormulaTemplateWitness_mono_support a hAW hMatrix,
      boundedInternalSetUnivClosureWitness_mono_support hBW hClosure⟩⟩

theorem boundedInternalSetSeparationAxiomWitness_sound {q W : V}
    (h : V ⊧/![q,W] boundedInternalSetSeparationAxiomWitness) :
    IsInternalSetSeparationAxiom q :=
  boundedInternalSetSchemaAxiomWitness_sound separationTemplate h

theorem boundedInternalSetReplacementAxiomWitness_sound {q W : V}
    (h : V ⊧/![q,W] boundedInternalSetReplacementAxiomWitness) :
    IsInternalSetReplacementAxiom q :=
  boundedInternalSetSchemaAxiomWitness_sound replacementTemplate h

theorem exists_hf_boundedInternalSetSeparationAxiomWitness {q : V}
    (h : IsInternalSetSeparationAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q,W] boundedInternalSetSeparationAxiomWitness := by
  obtain ⟨p,hp,hq⟩ := h
  exact exists_hf_boundedInternalSetSchemaAxiomWitness separationTemplate hp hq

theorem exists_hf_boundedInternalSetReplacementAxiomWitness {q : V}
    (h : IsInternalSetReplacementAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q,W] boundedInternalSetReplacementAxiomWitness := by
  obtain ⟨p,hp,hq⟩ := h
  exact exists_hf_boundedInternalSetSchemaAxiomWitness replacementTemplate hp hq

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_zf (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetZFAxiomWitness ↔
      IsInternalSetFixedZFAxiom (e 0) ∨
        (V ⊧/e boundedInternalSetSeparationAxiomWitness) ∨
          V ⊧/e boundedInternalSetReplacementAxiomWitness := by
  simp [-Defined.eval_iff,boundedInternalSetZFAxiomWitness,Matrix.constant_eq_singleton]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_zfc (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetZFCAxiomWitness ↔
      IsInternalSetFixedZFCAxiom (e 0) ∨
        (V ⊧/e boundedInternalSetSeparationAxiomWitness) ∨
          V ⊧/e boundedInternalSetReplacementAxiomWitness := by
  simp [-Defined.eval_iff,boundedInternalSetZFCAxiomWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetZFAxiomWitness_mono_support {q W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![q,W] boundedInternalSetZFAxiomWitness) :
    V ⊧/![q,D] boundedInternalSetZFAxiomWitness := by
  rcases (eval_zf ![q,W]).mp h with h | h | h
  · exact (eval_zf ![q,D]).mpr (.inl h)
  · exact (eval_zf ![q,D]).mpr (.inr (.inl
      (boundedInternalSetSchemaAxiomWitness_mono_support separationTemplate hWD h)))
  · exact (eval_zf ![q,D]).mpr (.inr (.inr
      (boundedInternalSetSchemaAxiomWitness_mono_support replacementTemplate hWD h)))

theorem boundedInternalSetZFCAxiomWitness_mono_support {q W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![q,W] boundedInternalSetZFCAxiomWitness) :
    V ⊧/![q,D] boundedInternalSetZFCAxiomWitness := by
  rcases (eval_zfc ![q,W]).mp h with h | h | h
  · exact (eval_zfc ![q,D]).mpr (.inl h)
  · exact (eval_zfc ![q,D]).mpr (.inr (.inl
      (boundedInternalSetSchemaAxiomWitness_mono_support separationTemplate hWD h)))
  · exact (eval_zfc ![q,D]).mpr (.inr (.inr
      (boundedInternalSetSchemaAxiomWitness_mono_support replacementTemplate hWD h)))

theorem boundedInternalSetZFAxiomWitness_sound {q W : V}
    (h : V ⊧/![q,W] boundedInternalSetZFAxiomWitness) : IsInternalSetZFAxiom q := by
  rcases (eval_zf ![q,W]).mp h with h | h | h
  · exact .inl h
  · exact .inr (.inl (boundedInternalSetSeparationAxiomWitness_sound h))
  · exact .inr (.inr (boundedInternalSetReplacementAxiomWitness_sound h))

theorem boundedInternalSetZFCAxiomWitness_sound {q W : V}
    (h : V ⊧/![q,W] boundedInternalSetZFCAxiomWitness) : IsInternalSetZFCAxiom q := by
  rcases (eval_zfc ![q,W]).mp h with h | h | h
  · exact .inl h
  · exact .inr (.inl (boundedInternalSetSeparationAxiomWitness_sound h))
  · exact .inr (.inr (boundedInternalSetReplacementAxiomWitness_sound h))

theorem exists_hf_boundedInternalSetZFAxiomWitness {q : V} (h : IsInternalSetZFAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![q,W] boundedInternalSetZFAxiomWitness := by
  rcases h with h | h | h
  · exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,(eval_zf ![q,(∅ : V)]).mpr (.inl h)⟩
  · obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetSeparationAxiomWitness h
    exact ⟨W,hW,(eval_zf ![q,W]).mpr (.inr (.inl hAccept))⟩
  · obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetReplacementAxiomWitness h
    exact ⟨W,hW,(eval_zf ![q,W]).mpr (.inr (.inr hAccept))⟩

theorem exists_hf_boundedInternalSetZFCAxiomWitness {q : V} (h : IsInternalSetZFCAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![q,W] boundedInternalSetZFCAxiomWitness := by
  rcases h with h | h | h
  · exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,(eval_zfc ![q,(∅ : V)]).mpr (.inl h)⟩
  · obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetSeparationAxiomWitness h
    exact ⟨W,hW,(eval_zfc ![q,W]).mpr (.inr (.inl hAccept))⟩
  · obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetReplacementAxiomWitness h
    exact ⟨W,hW,(eval_zfc ![q,W]).mpr (.inr (.inr hAccept))⟩

@[simp] theorem eval_internalSetSeparationAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetSeparationAxiomCertificateGraph ↔ IsInternalSetSeparationAxiom (e 0) := by
  have hEval : V ⊧/e internalSetSeparationAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0,W] boundedInternalSetSeparationAxiomWitness := by
    simp [-Defined.eval_iff,internalSetSeparationAxiomCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_W,h⟩ ↦ boundedInternalSetSeparationAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetSeparationAxiomWitness h
               exact ⟨W,hAccept⟩⟩

@[simp] theorem eval_internalSetReplacementAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetReplacementAxiomCertificateGraph ↔ IsInternalSetReplacementAxiom (e 0) := by
  have hEval : V ⊧/e internalSetReplacementAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0,W] boundedInternalSetReplacementAxiomWitness := by
    simp [-Defined.eval_iff,internalSetReplacementAxiomCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_W,h⟩ ↦ boundedInternalSetReplacementAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetReplacementAxiomWitness h
               exact ⟨W,hAccept⟩⟩

@[simp] theorem eval_internalSetZFAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFAxiomCertificateGraph ↔ IsInternalSetZFAxiom (e 0) := by
  have hEval : V ⊧/e internalSetZFAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0,W] boundedInternalSetZFAxiomWitness := by
    simp [-Defined.eval_iff,internalSetZFAxiomCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_W,h⟩ ↦ boundedInternalSetZFAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetZFAxiomWitness h
               exact ⟨W,hAccept⟩⟩

@[simp] theorem eval_internalSetZFCAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFCAxiomCertificateGraph ↔ IsInternalSetZFCAxiom (e 0) := by
  have hEval : V ⊧/e internalSetZFCAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0,W] boundedInternalSetZFCAxiomWitness := by
    simp [-Defined.eval_iff,internalSetZFCAxiomCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_W,h⟩ ↦ boundedInternalSetZFCAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetZFCAxiomWitness h
               exact ⟨W,hAccept⟩⟩

instance internalSetSeparationAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSeparationAxiom via internalSetSeparationAxiomCertificateGraph :=
  ⟨eval_internalSetSeparationAxiomCertificateGraph_iff⟩

instance internalSetReplacementAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetReplacementAxiom via internalSetReplacementAxiomCertificateGraph :=
  ⟨eval_internalSetReplacementAxiomCertificateGraph_iff⟩

instance internalSetZFAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFAxiom via internalSetZFAxiomCertificateGraph :=
  ⟨eval_internalSetZFAxiomCertificateGraph_iff⟩

instance internalSetZFCAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFCAxiom via internalSetZFCAxiomCertificateGraph :=
  ⟨eval_internalSetZFCAxiomCertificateGraph_iff⟩

theorem eval_internalSetSeparationAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetSeparationAxiomCertificateGraph ↔ V ⊧/e IsInternalSetSeparationAxiom.dfn := by simp

theorem eval_internalSetReplacementAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetReplacementAxiomCertificateGraph ↔ V ⊧/e IsInternalSetReplacementAxiom.dfn := by simp

theorem eval_internalSetZFAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFAxiomCertificateGraph ↔ V ⊧/e IsInternalSetZFAxiom.dfn := by simp

theorem eval_internalSetZFCAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFCAxiomCertificateGraph ↔ V ⊧/e IsInternalSetZFCAxiom.dfn := by simp

end LO.FirstOrder.SetTheory
