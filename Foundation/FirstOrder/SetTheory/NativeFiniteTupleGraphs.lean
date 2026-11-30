module

public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Finite external families of definable values form a definable native
set. This internalizes only the given finite family, not an arbitrary
external function or an arbitrary native context. -/
theorem quoteInternalFiniteSet_function_definable {α : Type*} {m : ℕ}
    (s : Finset α) (f : α → (Fin m → V) → V)
    (hf : ∀ i ∈ s, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun w ↦ quoteInternalFiniteSet (fun i ↦ f i w) s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [quoteInternalFiniteSet_empty] using
      (Language.DefinableFunction.const (L := ℒₛₑₜ) (M := V) (k := m) (∅ : V))
  | @insert a s ha ih =>
    have hA := hf a (Finset.mem_insert_self a s)
    have hS := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [quoteInternalFiniteSet_insert] using
      (Language.DefinableFunction₂.comp (F := insert) hA hS)

/-- A carrier-independent graph for a fixed finite tuple. It does not
clip values to a selected carrier. The fixed outer arity is used for
primitive-operation templates; inner syntax arities remain native. -/
noncomputable def quoteNativeTuple {k : ℕ} (e : Fin k → V) : V :=
  quoteInternalFiniteSet (fun i : Fin k ↦ (⟨((i : ℕ) : V),e i⟩ₖ : V)) Finset.univ

theorem mem_quoteNativeTuple {k : ℕ} (e : Fin k → V) (p : V) :
    p ∈ quoteNativeTuple e ↔ ∃ i : Fin k, p = ⟨((i : ℕ) : V),e i⟩ₖ := by
  simp only [quoteNativeTuple,mem_quoteInternalFiniteSet,Finset.mem_univ,true_and]

theorem quoteNativeTuple_mem_function {A : V} {k : ℕ} (e : Fin k → V)
    (he : ∀ i, e i ∈ A) : quoteNativeTuple e ∈ A ^ (k : V) := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,rfl⟩ := (mem_quoteNativeTuple e p).mp hp
    exact kpair_mem_iff.mpr
      ⟨(mem_natCast_iff_exists_fin k _).mpr ⟨i,rfl⟩,he i⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
    refine ⟨e i,(mem_quoteNativeTuple e _).mpr ⟨i,rfl⟩,?_⟩
    intro y hy
    obtain ⟨l,hl⟩ := (mem_quoteNativeTuple e _).mp hy
    have hIdx : (i : ℕ) = (l : ℕ) :=
      (SetSyntaxQuotation.natCode_eq_iff _ _).mp (kpair_inj hl).1
    have hil : i = l := Fin.ext hIdx
    exact (kpair_inj hl).2.trans (congrArg e hil.symm)

theorem quoteNativeTuple_valid {A : V} {k : ℕ} (e : Fin k → V)
    (he : ∀ i, e i ∈ A) :
    IsInternalAssignment A (k : V) (quoteNativeTuple e) :=
  ⟨ofNat_mem_ω k,quoteNativeTuple_mem_function e he⟩

theorem quoteNativeTuple_value {k : ℕ} (e : Fin k → V) (i : Fin k) :
    (quoteNativeTuple e) ‘ ((i : ℕ) : V) = e i := by
  let A := quoteInternalFiniteSet e Finset.univ
  have he : ∀ j, e j ∈ A := fun j ↦ mem_quoteInternalFiniteSet.mpr ⟨j,Finset.mem_univ j,rfl⟩
  exact value_eq_of_kpair_mem (quoteNativeTuple_mem_function e he)
    ((mem_quoteNativeTuple e _).mpr ⟨i,rfl⟩)

theorem quoteNativeTuple_function_definable {k m : ℕ}
    (f : Fin k → (Fin m → V) → V)
    (hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun w ↦ quoteNativeTuple (fun i ↦ f i w)) := by
  apply quoteInternalFiniteSet_function_definable
  intro i _hi
  exact Language.DefinableFunction₂.comp (F := kpair)
    (Language.DefinableFunction.const ((i : ℕ) : V)) (hf i)

theorem quoteNativeTuple_eq_quoteInternalAssignment {A : V} {k : ℕ}
    (e : Fin k → V) (he : ∀ i, e i ∈ A) :
    quoteNativeTuple e = quoteInternalAssignment A e := by
  apply nativeFunction_eq_of_values (quoteNativeTuple_mem_function e he)
    (quoteInternalAssignment_valid e he).2
  intro j hj
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
  rw [quoteNativeTuple_value]
  exact (quoteInternalAssignment_value e he i).symm

/-- A raw native assignment of the fixed outer arity is this tuple graph
as soon as its values agree at every index of that finite outer template. -/
theorem eq_quoteNativeTuple_of_values {A w : V} {k : ℕ}
    (e : Fin k → V) (he : ∀ i, e i ∈ A) (hw : w ∈ A ^ (k : V))
    (hValues : ∀ i : Fin k, w ‘ ((i : ℕ) : V) = e i) :
    w = quoteNativeTuple e := by
  apply nativeFunction_eq_of_values hw (quoteNativeTuple_mem_function e he)
  intro j hj
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
  rw [quoteNativeTuple_value,hValues i]

/-- Evaluating a fixed finite tuple of native terms commutes with its
carrier-independent graph quotation. The terms and remaining context
may have arbitrary native depths and arities. -/
theorem internalSetSubstitutionValues_quoteNativeTuple {A X n ε v : V} {k : ℕ}
    (t : Fin k → V) (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v (quoteNativeTuple t) =
      quoteNativeTuple (fun i ↦ internalSetTermValue ε v (t i)) := by
  have hT := quoteNativeTuple_mem_function t (fun i ↦ mem_internalSetTerms.mpr (ht i))
  apply eq_quoteNativeTuple_of_values (fun i ↦ internalSetTermValue ε v (t i))
    (fun i ↦ (ht i).value_mem hε hv)
    (internalSetSubstitutionValues_mem_function hT hε hv)
  intro i
  rw [internalSetSubstitutionValues_value hT hε hv
    ((mem_natCast_iff_exists_fin k _).mpr ⟨i,rfl⟩),quoteNativeTuple_value]

end LO.FirstOrder.SetTheory
