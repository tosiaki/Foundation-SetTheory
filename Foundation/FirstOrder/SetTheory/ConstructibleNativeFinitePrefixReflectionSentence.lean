module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeFinitePrefixReflection
public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflectionSentence

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Object-language syntax builders for an external finite prefix. The
matrix and its arity remain object-language variables, not quoted syntax. -/
def internalSetQuantifierPrefix.dfn : List Bool → Semisentence ℒₛₑₜ 2
  | [] => f“q p. q = p”
  | true :: bs => f“q p. q = !internalSetExs.dfn (!(internalSetQuantifierPrefix.dfn bs) p)”
  | false :: bs => f“q p. q = !internalSetAll.dfn (!(internalSetQuantifierPrefix.dfn bs) p)”

def internalSetPrefixArity.dfn : List Bool → Semisentence ℒₛₑₜ 2
  | [] => f“m n. m = n”
  | _ :: bs => f“m n. m = !(internalSetPrefixArity.dfn bs) (!succ.dfn n)”

def ConstructibleNativePrefixTruth.closedDfn : List Bool → Semisentence ℒₛₑₜ 2
  | [] => f“v p. !InternalSetBoundedTruth.dfn (!isEmpty) (!isEmpty) v p”
  | true :: bs => f“v p. ∃ w, !isConstructibleFormula w ∧
      !(ConstructibleNativePrefixTruth.closedDfn bs) (!internalSetIntrinsicPrepend.dfn w v) p”
  | false :: bs => f“v p. ∀ w, !isConstructibleFormula w →
      !(ConstructibleNativePrefixTruth.closedDfn bs) (!internalSetIntrinsicPrepend.dfn w v) p”

def nativePrefixReflectionAt (bs : List Bool) : Semisentence ℒₛₑₜ 1 := f“A.
  ∀ n ∈ !isω, ∀ v ∈ !function.dfn A n, ∀ p,
    !IsInternalBoundedFormula.dfn (!isEmpty) (!(internalSetPrefixArity.dfn bs) n) p →
    (v ∈ !internalSetTruthAssignments.dfn A (!isEmpty) (!isEmpty) (!(internalSetQuantifierPrefix.dfn bs) p) ↔
      !(ConstructibleNativePrefixTruth.closedDfn bs) v p)”

def nativePrefixFamilyReflectionAt : List (List Bool) → Semisentence ℒₛₑₜ 1
  | [] => f“A. A = A”
  | bs :: L => f“A. !(nativePrefixReflectionAt bs) A ∧ !(nativePrefixFamilyReflectionAt L) A”

/-- One sentence demands *one* limit stage for all the selected words.
Every such stage has to work uniformly for all native matrices and tuples. -/
def constructibleNativeFinitePrefixReflectionSentence (L : List (List Bool)) : Sentence ℒₛₑₜ := f“
  ∀ β, !IsOrdinal.dfn β → ∃ δ A, !IsOrdinal.dfn δ ∧ δ ≠ !isEmpty ∧ (¬ ∃ γ, !succ.dfn δ γ) ∧
    β ∈ δ ∧ !constructibleHierarchyFormula A δ ∧ !(nativePrefixFamilyReflectionAt L) A”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private instance constructible.defined :
    ℒₛₑₜ-predicate[V] IsConstructible via isConstructibleFormula :=
  ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩

private instance stageValue.defined :
    Defined (fun e : Fin 2 → V ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula :=
  ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩

instance internalSetQuantifierPrefix.defined (bs : List Bool) :
    ℒₛₑₜ-function₁[V] (internalSetQuantifierPrefix bs) via internalSetQuantifierPrefix.dfn bs := by
  induction bs with
  | nil => exact ⟨fun e ↦ by simp [internalSetQuantifierPrefix.dfn,internalSetQuantifierPrefix]⟩
  | cons b bs ih =>
    letI := ih
    cases b <;> exact ⟨fun e ↦ by simp [internalSetQuantifierPrefix.dfn,internalSetQuantifierPrefix]⟩

instance internalSetPrefixArity.defined (bs : List Bool) :
    ℒₛₑₜ-function₁[V] (internalSetPrefixArity bs) via internalSetPrefixArity.dfn bs := by
  induction bs with
  | nil => exact ⟨fun e ↦ by simp [internalSetPrefixArity.dfn,internalSetPrefixArity]⟩
  | cons b bs ih =>
    letI := ih
    exact ⟨fun e ↦ by simp [internalSetPrefixArity.dfn,internalSetPrefixArity]⟩

instance ConstructibleNativePrefixTruth.closedDefined (bs : List Bool) :
    ℒₛₑₜ-relation[V] (fun v p ↦ ConstructibleNativePrefixTruth bs ∅ ∅ v p)
      via ConstructibleNativePrefixTruth.closedDfn bs := by
  induction bs with
  | nil => exact ⟨fun e ↦ by simp [ConstructibleNativePrefixTruth.closedDfn,ConstructibleNativePrefixTruth]⟩
  | cons b bs ih =>
    letI := ih
    cases b <;> exact ⟨fun e ↦ by simp [ConstructibleNativePrefixTruth.closedDfn,ConstructibleNativePrefixTruth]⟩

private def Agrees (bs : List Bool) (A : V) : Prop :=
  ∀ n ∈ (ω : V), ∀ v ∈ A ^ n, ∀ p : V, IsInternalBoundedFormula (∅ : V) (internalSetPrefixArity bs n) p →
    (InternalSetEval A ∅ ∅ v (internalSetQuantifierPrefix bs p) ↔ ConstructibleNativePrefixTruth bs ∅ ∅ v p)

private instance nativePrefixReflectionAt.defined (bs : List Bool) :
    ℒₛₑₜ-predicate[V] (Agrees bs) via nativePrefixReflectionAt bs :=
  ⟨fun e ↦ by simp [nativePrefixReflectionAt,Agrees,InternalSetEval]⟩

private instance nativePrefixFamilyReflectionAt.defined (L : List (List Bool)) :
    ℒₛₑₜ-predicate[V] (fun A ↦ ∀ bs ∈ L, Agrees bs A) via nativePrefixFamilyReflectionAt L := by
  induction L with
  | nil => exact ⟨fun e ↦ by simp [nativePrefixFamilyReflectionAt]⟩
  | cons bs L ih =>
    letI := ih
    exact ⟨fun e ↦ by simp [nativePrefixFamilyReflectionAt]⟩

private theorem bounded_lengths (L : List (List Bool)) : ∃ d : ℕ, ∀ bs ∈ L, bs.length ≤ d := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons b L ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨max b.length d,?_⟩
    intro bs h
    rcases List.mem_cons.mp h with rfl | hb
    · exact le_max_left _ _
    · exact le_trans (hd _ hb) (le_max_right _ _)

/-- Object-level ZF proves simultaneous reflection for every selected
finite family of unbounded prefixes above arbitrary native bounded bodies. -/
theorem zf_proves_constructibleNativeFinitePrefixReflectionSentence (L : List (List Bool)) :
    𝗭𝗙 ⊢ constructibleNativeFinitePrefixReflectionSentence L := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [constructibleNativeFinitePrefixReflectionSentence,models_iff]
  intro β hβ
  obtain ⟨d,hd⟩ := bounded_lengths L
  obtain ⟨δ,hδ,hβδ,h⟩ := exists_constructibleHierarchy_reflects_all_native_finite_prefixes d hβ
  refine ⟨δ,hδ.1,⟨β,hβδ⟩,?_,hβδ,hδ.1,?_⟩
  · intro γ hγ
    exact hδ.2.2 ⟨γ,hγ⟩
  · intro bs hb n hn v hv p hp
    exact h bs (hd bs hb) n v p ⟨hn,hv⟩ hp

theorem nativeZFProvable_constructibleNativeFinitePrefixReflectionSentence (L : List (List Bool)) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      (constructibleNativeFinitePrefixReflectionSentence L)) :=
  internalSetZFProvable_of_provable (zf_proves_constructibleNativeFinitePrefixReflectionSentence L)

end LO.FirstOrder.SetTheory
