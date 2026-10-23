module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed graph description of the finite free-name-to-bound-index map.
The native parameter k remains explicit. -/
def internalSetFreeClosureMap.dfn : Semisentence ℒₛₑₜ 2 := f“F k.
  ∀ p, p ∈ F ↔ ∃ i ∈ k, !kpair.dfn p i (!internalSetBvar.dfn i)”

/-- Fixed output-first graph for the universal-closure body. The existing
packed substitution graph is used solely to keep all native inputs explicit. -/
def internalSetFreeClosureBody.dfn : Semisentence ℒₛₑₜ 3 := f“y p k.
  ∃ e, !isEmpty e ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn e (!kpair.dfn k
      (!kpair.dfn e (!internalSetFreeClosureMap.dfn k)))) e p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The graph i ↦ Bvar i on k, constructed by bounded Separation in Z.
The range bound {0} × k contains every Bvar i with i∈k, even when k is
not an internal natural number. No Replacement or graph choice is used. -/
noncomputable def internalSetFreeClosureMap (k : V) : V :=
  {p ∈ k ×ˢ (({0} : V) ×ˢ k); kpair.π₂ p = internalSetBvar (kpair.π₁ p)}

theorem mem_internalSetFreeClosureMap {k p : V} :
    p ∈ internalSetFreeClosureMap k ↔ ∃ i ∈ k, p = ⟨i, internalSetBvar i⟩ₖ := by
  constructor
  · intro hp
    obtain ⟨hpBound, hpEq⟩ := mem_sep_iff.mp hp
    obtain ⟨i, hi, t, _ht, rfl⟩ := mem_prod_iff.mp hpBound
    have ht : t = internalSetBvar i := by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hpEq
    exact ⟨i, hi, by rw [ht]⟩
  · rintro ⟨i, hi, rfl⟩
    apply mem_sep_iff.mpr
    refine ⟨kpair_mem_iff.mpr ⟨hi, ?_⟩, ?_⟩
    · change ⟨(0 : V), i⟩ₖ ∈ ({0} : V) ×ˢ k
      exact kpair_mem_iff.mpr ⟨by simp, hi⟩
    · simp

@[simp] theorem kpair_mem_internalSetFreeClosureMap {k i t : V} :
    ⟨i, t⟩ₖ ∈ internalSetFreeClosureMap k ↔ i ∈ k ∧ t = internalSetBvar i := by
  simp [mem_internalSetFreeClosureMap]

instance internalSetFreeClosureMap.defined :
    ℒₛₑₜ-function₁[V] internalSetFreeClosureMap via internalSetFreeClosureMap.dfn :=
  ⟨fun v ↦ by
    simp [internalSetFreeClosureMap.dfn]
    simp only [mem_ext_iff (x := v 0) (y := internalSetFreeClosureMap (v 1)),
      mem_internalSetFreeClosureMap]⟩

instance internalSetFreeClosureMap.definable :
    ℒₛₑₜ-function₁[V] internalSetFreeClosureMap :=
  internalSetFreeClosureMap.defined.to_definable

/-- The bounded graph is a total function on every native set k. -/
theorem internalSetFreeClosureMap_mem_graph_function (k : V) :
    internalSetFreeClosureMap k ∈ (({0} : V) ×ˢ k) ^ k := by
  apply mem_function.intro sep_subset
  intro i hi
  exact ⟨internalSetBvar i, kpair_mem_internalSetFreeClosureMap.mpr ⟨hi, rfl⟩,
    fun t ht ↦ (kpair_mem_internalSetFreeClosureMap.mp ht).2⟩

instance internalSetFreeClosureMap.isFunction (k : V) :
    IsFunction (internalSetFreeClosureMap k) :=
  IsFunction.of_mem (internalSetFreeClosureMap_mem_graph_function k)

@[simp] theorem internalSetFreeClosureMap_domain (k : V) :
    domain (internalSetFreeClosureMap k) = k := by
  ext i
  simp [mem_domain_iff]

theorem internalSetFreeClosureMap_value {k i : V} (hi : i ∈ k) :
    (internalSetFreeClosureMap k) ‘ i = internalSetBvar i :=
  value_eq_of_kpair_mem (internalSetFreeClosureMap_mem_graph_function k)
    (kpair_mem_internalSetFreeClosureMap.mpr ⟨hi, rfl⟩)

@[simp] theorem internalSetFreeClosureMap_empty :
    internalSetFreeClosureMap (∅ : V) = ∅ := by
  ext p
  simp [mem_internalSetFreeClosureMap]

/-- Internal finiteness supplies the exact grammatical codomain needed
by native simultaneous substitution. This includes k=0. -/
theorem internalSetFreeClosureMap_mem_function {k : V} (hk : k ∈ (ω : V)) :
    internalSetFreeClosureMap k ∈ internalSetTerms (∅ : V) k ^ k := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_internalSetFreeClosureMap.mp hp
    exact kpair_mem_iff.mpr ⟨hi,
      mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr ⟨hk, hi⟩)⟩
  · intro i hi
    exact ⟨internalSetBvar i, kpair_mem_internalSetFreeClosureMap.mpr ⟨hi, rfl⟩,
      fun t ht ↦ (kpair_mem_internalSetFreeClosureMap.mp ht).2⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- The Z graph agrees with the general Replacement-based class-function
restriction whenever that latter construction is available. -/
theorem internalSetFreeClosureMap_eq_classFunctionRestriction (k : V) :
    internalSetFreeClosureMap k =
      classFunctionRestriction internalSetBvar internalSetBvar.definable k := by
  ext p
  simp only [mem_internalSetFreeClosureMap, mem_classFunctionRestriction]

/-- Replace all free names below k by the corresponding bound indices.
This is a total native operation on arbitrary p and k; only the grammar
preservation theorem requires internal finiteness and valid syntax. -/
noncomputable def internalSetFreeClosureBody (p k : V) : V :=
  internalSetSubst ∅ k ∅ (internalSetFreeClosureMap k) p

instance internalSetFreeClosureBody.defined :
    ℒₛₑₜ-function₂[V] internalSetFreeClosureBody via internalSetFreeClosureBody.dfn :=
  ⟨fun v ↦ by
    simp [internalSetFreeClosureBody.dfn, internalSetFreeClosureBody,
      internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetFreeClosureBody.definable :
    ℒₛₑₜ-function₂[V] internalSetFreeClosureBody :=
  internalSetFreeClosureBody.defined.to_definable

/-- Closing the finite free-name context leaves no free names and moves
exactly k indices into the bound context. -/
theorem IsInternalSetFormula.freeClosureBody {p k : V}
    (hp : IsInternalSetFormula k (0 : V) p) (hk : k ∈ (ω : V)) :
    IsInternalSetFormula (∅ : V) k (internalSetFreeClosureBody p k) := by
  exact hp.subst hk (by simpa only [zero_def] using
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) k)).2)
    (internalSetFreeClosureMap_mem_function hk)

end LO.FirstOrder.SetTheory
