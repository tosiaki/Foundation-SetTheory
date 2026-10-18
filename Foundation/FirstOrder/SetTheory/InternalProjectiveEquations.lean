module

public import Foundation.FirstOrder.SetTheory.InternalProjectiveHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem exists_constant_graph (D a : V) :
    ∃ f, IsFunction f ∧ domain f = D ∧ ∀ i ∈ D, f ‘ i = a := by
  obtain ⟨f, hf, hd, hg⟩ := replacement_graph_exists_on_of_definableRelation
    D (fun _ y ↦ y = a) (by definability)
    (fun _ _ ↦ ⟨a, rfl, fun y hy ↦ hy⟩)
  letI : IsFunction f := hf
  refine ⟨f, hf, hd, ?_⟩
  intro i hi
  exact value_eq_of_kpair_mem (IsFunction.mem_function f) ((hg i hi a).mpr rfl)

/-- A chain of depth zero consists solely of its analytic terminal set. -/
@[simp] theorem mem_internalProjectiveSigma_zero {T A : V} :
    A ∈ internalProjectiveSigma T ∅ ↔ IsClosedBaireProjection T A := by
  constructor
  · intro hA
    obtain ⟨_, s, r, hs⟩ := mem_internalProjectiveSigma.mp hA
    rcases hs with ⟨_, _, _, _, _, hs0, hr0, hTerminal, _, _⟩
    simpa only [hs0, hr0] using hTerminal
  · intro hA
    have hAX : A ⊆ Topology.space T := by
      obtain ⟨C, _, rfl⟩ := hA
      exact fun x hx ↦ (mem_firstProjection.mp hx).1
    obtain ⟨s, hs, hsd, hsv⟩ := exists_constant_graph (succ (∅ : V)) T
    obtain ⟨r, hr, hrd, hrv⟩ := exists_constant_graph (succ (∅ : V)) A
    apply mem_internalProjectiveSigma.mpr
    refine ⟨hAX, s, r, ?_⟩
    refine ⟨by simp, hs, hsd, hr, hrd,
      hsv ∅ (mem_succ_self ∅), hrv ∅ (mem_succ_self ∅), ?_, ?_, ?_⟩
    · simpa only [hsv ∅ (mem_succ_self ∅), hrv ∅ (mem_succ_self ∅)] using hA
    · intro i hi
      simpa only [hsv i hi, hrv i hi] using hAX
    · intro i hi
      exact (not_mem_empty hi).elim

@[simp] theorem internalProjectiveSigma_zero (T : V) :
    internalProjectiveSigma T ∅ = analyticFamily T := by
  ext A
  rw [mem_internalProjectiveSigma_zero, mem_analyticFamily]

theorem internalProjectivePi_zero (T : V) :
    internalProjectivePi T ∅ = complementFamily (Topology.space T) (analyticFamily T) := by
  rw [internalProjectivePi, internalProjectiveSigma_zero]

theorem internalProjectiveSigma_zero_eq_external (T : V) :
    internalProjectiveSigma T ∅ = projectiveSigma 0 T :=
  internalProjectiveSigma_zero T

theorem internalProjectivePi_zero_eq_external (T : V) :
    internalProjectivePi T ∅ = projectivePi 0 T :=
  internalProjectivePi_zero T

end LO.FirstOrder.SetTheory
