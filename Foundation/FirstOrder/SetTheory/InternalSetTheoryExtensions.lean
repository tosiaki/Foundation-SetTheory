module

public import Foundation.FirstOrder.SetTheory.SetSentenceNames
public import Foundation.FirstOrder.SetTheory.InternalSetFormula
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Exact graph for adjoining one formula-named sentence to a native set.
The original native theory is an explicit input, including malformed sets. -/
def internalSetTheoryExtension.dfn (σ : Sentence ℒₛₑₜ) : Semisentence ℒₛₑₜ 2 := f“U T.
  ∃ s, !(setSentenceCodeName σ) s ∧ U = !insert.dfn s T”

/-- A fixed name for the extension of a theory already named by θ. -/
def internalSetTheoryExtension.namedDfn (θ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) : Semisentence ℒₛₑₜ 1 := f“U.
  ∃ T, !θ T ∧ !(internalSetTheoryExtension.dfn σ) U T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def internalSetTheoryExtension (σ : Sentence ℒₛₑₜ) (T : V) : V :=
  insert (SetSyntaxQuotation.quoteSetSentence σ) T

instance internalSetTheoryExtension.defined (σ : Sentence ℒₛₑₜ) :
    ℒₛₑₜ-function₁[V] (internalSetTheoryExtension σ) via internalSetTheoryExtension.dfn σ :=
  ⟨fun v ↦ by simp [internalSetTheoryExtension.dfn, internalSetTheoryExtension]⟩

instance internalSetTheoryExtension.definable (σ : Sentence ℒₛₑₜ) :
    ℒₛₑₜ-function₁[V] (internalSetTheoryExtension σ) :=
  (internalSetTheoryExtension.defined σ).to_definable

instance internalSetTheoryExtension.named_defined (θ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) (T : V) [hT : ℒₛₑₜ-function₀[V] T via θ] :
    ℒₛₑₜ-function₀[V] (internalSetTheoryExtension σ T)
      via internalSetTheoryExtension.namedDfn θ σ := by
  refine ⟨fun v ↦ ?_⟩
  have hName (s : V) : V ⊧/![s] θ ↔ s = T := hT.iff ![s]
  simp [internalSetTheoryExtension.namedDfn, hName]

@[simp] theorem mem_internalSetTheoryExtension {σ : Sentence ℒₛₑₜ} {T p : V} :
    p ∈ internalSetTheoryExtension σ T ↔ p = SetSyntaxQuotation.quoteSetSentence σ ∨ p ∈ T := by
  simp [internalSetTheoryExtension]

theorem subset_internalSetTheoryExtension (σ : Sentence ℒₛₑₜ) (T : V) :
    T ⊆ internalSetTheoryExtension σ T :=
  fun _ hp ↦ mem_internalSetTheoryExtension.mpr (Or.inr hp)

theorem quote_mem_internalSetTheoryExtension (σ : Sentence ℒₛₑₜ) (T : V) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ internalSetTheoryExtension σ T :=
  mem_internalSetTheoryExtension.mpr (Or.inl rfl)

theorem internalSetTheoryExtension_mono (σ : Sentence ℒₛₑₜ) {T U : V} (hTU : T ⊆ U) :
    internalSetTheoryExtension σ T ⊆ internalSetTheoryExtension σ U := by
  intro p hp
  rcases mem_internalSetTheoryExtension.mp hp with h | h
  · exact mem_internalSetTheoryExtension.mpr (Or.inl h)
  · exact mem_internalSetTheoryExtension.mpr (Or.inr (hTU p h))

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetTheoryExtension_sentences (σ : Sentence ℒₛₑₜ) {T : V}
    (hT : ∀ p ∈ T, IsInternalSetSentence p) :
    ∀ p ∈ internalSetTheoryExtension σ T, IsInternalSetSentence p := by
  intro p hp
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact isInternalSetFormula_quoteSetSemisentence ∅ σ
  · exact hT p hp

end LO.FirstOrder.SetTheory
