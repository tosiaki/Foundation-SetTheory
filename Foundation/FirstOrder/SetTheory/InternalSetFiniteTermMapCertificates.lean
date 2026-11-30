module

public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetTermsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

private theorem tuple_conj_bounded {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.conj φ) := by
  induction k with
  | zero => exact .verum
  | succ k ih => exact .and (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem tuple_disj_bounded {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction k with
  | zero => exact .falsum
  | succ k ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

/-- Exact finite tuple graph. Both directions of graph membership are
checked, using only intrinsic pair bounds and a fixed external finite
conjunction/disjunction. No entire carrier of native terms is named. -/
def boundedInternalSetFiniteTermMapGraph {k : ℕ}
    (b : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall b (Matrix.disj fun i ↦ boundedTaggedKPairGraph i.val #0 (Rew.bShift (t i))) ⋏
    Matrix.conj fun i ↦ membershipBex b (boundedTaggedKPairGraph i.val #0 (Rew.bShift (t i)))

theorem boundedInternalSetFiniteTermMapGraph_membershipBounded {k : ℕ}
    (b : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFiniteTermMapGraph b t) :=
  .and (.ball b (tuple_disj_bounded _ (fun _ ↦ boundedTaggedKPairGraph_membershipBounded _ _ _)))
    (tuple_conj_bounded _ (fun _ ↦ .bex b (boundedTaggedKPairGraph_membershipBounded _ _ _)))

/-- Fixed arity k, with arguments output, k literal tuple entries, outer
support. The support slot is deliberately unused: this matrix needs no
auxiliary values and remains valid under any enlargement of that slot. -/
def boundedInternalSetFiniteTermMapWitness (k : ℕ) : Semisentence ℒₛₑₜ (k + 2) :=
  boundedInternalSetFiniteTermMapGraph #0 (fun i : Fin k ↦ #i.castSucc.succ)

theorem boundedInternalSetFiniteTermMapWitness_membershipBounded (k : ℕ) :
    IsMembershipBounded (boundedInternalSetFiniteTermMapWitness k) :=
  boundedInternalSetFiniteTermMapGraph_membershipBounded _ _

variable {V : Type*} [SetStructure V]

/-- A convenient fixed-arity environment; for arity two this is exactly
the vector ![b,t 0,t 1,C]. This is external finite syntax only. -/
def internalSetFiniteTermMapEnvironment {k : ℕ} (b : V) (t : Fin k → V) (C : V) :
    Fin (k + 2) → V := b :> Fin.lastCases C t

omit [SetStructure V] in
@[simp] theorem internalSetFiniteTermMapEnvironment_zero {k : ℕ} (b : V) (t : Fin k → V) (C : V) :
    internalSetFiniteTermMapEnvironment b t C 0 = b := rfl

omit [SetStructure V] in
@[simp] theorem internalSetFiniteTermMapEnvironment_entry {k : ℕ}
    (b : V) (t : Fin k → V) (C : V) (i : Fin k) :
    internalSetFiniteTermMapEnvironment b t C i.castSucc.succ = t i := by
  simp [internalSetFiniteTermMapEnvironment]

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The unfiltered finite graph of the actual supplied tuple. Unlike
quoteInternalAssignment A, this has no carrier filter on malformed
tuple entries. The bridge to that unchanged quotation is proved below. -/
noncomputable def internalSetFiniteTupleMap {k : ℕ} (t : Fin k → V) : V :=
  quoteInternalFiniteSet (fun i : Fin k ↦ ⟨(i.val : V),t i⟩ₖ) Finset.univ

@[simp] theorem mem_internalSetFiniteTupleMap {k : ℕ} {t : Fin k → V} {z : V} :
    z ∈ internalSetFiniteTupleMap t ↔ ∃ i : Fin k, z = ⟨(i.val : V),t i⟩ₖ := by
  simp [internalSetFiniteTupleMap]

theorem eval_boundedInternalSetFiniteTermMapGraph_iff {k : ℕ}
    (b : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetFiniteTermMapGraph b t) ↔
      b.valm V e ε = internalSetFiniteTupleMap (fun i ↦ (t i).valm V e ε) := by
  have hRaw : Semiformula.Evalm V e ε (boundedInternalSetFiniteTermMapGraph b t) ↔
      (∀ z ∈ b.valm V e ε, ∃ i : Fin k, z = ⟨(i.val : V),(t i).valm V e ε⟩ₖ) ∧
        ∀ i : Fin k, ⟨(i.val : V),(t i).valm V e ε⟩ₖ ∈ b.valm V e ε := by
    simp [boundedInternalSetFiniteTermMapGraph,eval_boundedTaggedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨hRows,hAll⟩
    apply mem_ext_iff.mpr
    intro z
    rw [mem_internalSetFiniteTupleMap]
    exact ⟨hRows z,by rintro ⟨i,rfl⟩; exact hAll i⟩
  · intro h
    rw [h]
    exact ⟨fun z hz ↦ mem_internalSetFiniteTupleMap.mp hz,
      fun i ↦ mem_internalSetFiniteTupleMap.mpr ⟨i,rfl⟩⟩

@[simp] theorem eval_boundedInternalSetFiniteTermMapWitness_iff {k : ℕ} (e : Fin (k + 2) → V) :
    V ⊧/e (boundedInternalSetFiniteTermMapWitness k) ↔
      e 0 = internalSetFiniteTupleMap (fun i : Fin k ↦ e i.castSucc.succ) :=
  eval_boundedInternalSetFiniteTermMapGraph_iff _ _ _ _

theorem boundedInternalSetFiniteTermMapWitness_sound {k : ℕ} {e : Fin (k + 2) → V}
    (h : V ⊧/e (boundedInternalSetFiniteTermMapWitness k)) :
    e 0 = internalSetFiniteTupleMap (fun i : Fin k ↦ e i.castSucc.succ) :=
  (eval_boundedInternalSetFiniteTermMapWitness_iff _).mp h

theorem boundedInternalSetFiniteTermMapWitness_complete {k : ℕ} (t : Fin k → V) (C : V) :
    V ⊧/(internalSetFiniteTermMapEnvironment (internalSetFiniteTupleMap t) t C)
      (boundedInternalSetFiniteTermMapWitness k) := by
  apply (eval_boundedInternalSetFiniteTermMapWitness_iff _).mpr
  simp

theorem boundedInternalSetFiniteTermMapWitness_mono_support {k : ℕ} {b C D : V}
    {t : Fin k → V} (_hCD : C ⊆ D)
    (h : V ⊧/(internalSetFiniteTermMapEnvironment b t C) (boundedInternalSetFiniteTermMapWitness k)) :
    V ⊧/(internalSetFiniteTermMapEnvironment b t D) (boundedInternalSetFiniteTermMapWitness k) := by
  simpa only [eval_boundedInternalSetFiniteTermMapWitness_iff,
    internalSetFiniteTermMapEnvironment_zero,internalSetFiniteTermMapEnvironment_entry] using h

/-- The fixed tuple graph and the old filtered quotation are literally
equal when every supplied entry belongs to the carrier. This
does not identify arbitrary native finite domains with external Fin k. -/
theorem internalSetFiniteTupleMap_eq_quoteInternalAssignment {k : ℕ}
    (A : V) (t : Fin k → V) (hA : ∀ i, t i ∈ A) :
    internalSetFiniteTupleMap t = quoteInternalAssignment A t := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨i,rfl⟩ := mem_internalSetFiniteTupleMap.mp hz
    exact (pair_mem_quoteInternalAssignment_iff t hA i _).mpr rfl
  · intro hz
    have hq := (quoteInternalAssignment_valid t hA).2
    obtain ⟨j,hj,y,_hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hq z hz)
    obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
    have hy : y = t i := (pair_mem_quoteInternalAssignment_iff t hA i _).mp hz
    exact mem_internalSetFiniteTupleMap.mpr ⟨i,by rw [hy]⟩

theorem internalSetFiniteTupleMap_mem_function_iff {k : ℕ} (A : V) (t : Fin k → V) :
    internalSetFiniteTupleMap t ∈ A ^ (k : V) ↔ ∀ i, t i ∈ A := by
  constructor
  · intro h i
    exact range_subset_of_mem_function h _ (mem_range_of_kpair_mem
      (mem_internalSetFiniteTupleMap.mpr ⟨i,rfl⟩))
  · intro hA
    rw [internalSetFiniteTupleMap_eq_quoteInternalAssignment A t hA]
    exact (quoteInternalAssignment_valid t hA).2

theorem boundedInternalSetFiniteTermMapWitness_eq_quoteInternalAssignment_of_mem_function
    {k : ℕ} (A : V) {e : Fin (k + 2) → V} (hb : e 0 ∈ A ^ (k : V))
    (h : V ⊧/e (boundedInternalSetFiniteTermMapWitness k)) :
    e 0 = quoteInternalAssignment A (fun i : Fin k ↦ e i.castSucc.succ) := by
  have he := boundedInternalSetFiniteTermMapWitness_sound h
  exact he.trans (internalSetFiniteTupleMap_eq_quoteInternalAssignment A _
    ((internalSetFiniteTupleMap_mem_function_iff A _).mp (he ▸ hb)))

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega {k : ℕ} {t : Fin k → V}
    (ht : ∀ i, t i ∈ cumulativeHierarchy (ω : V)) :
    internalSetFiniteTupleMap t ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite _ Finset.univ).mem_cumulativeHierarchy_omega (by
    intro z hz
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hz
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω i.val)) (ht i))

/-- The checker has no auxiliary values, so the empty HF support works
even for arbitrary raw tuple entries. OutputHF is proved separately. -/
theorem exists_hf_boundedInternalSetFiniteTermMapWitness {k : ℕ} (t : Fin k → V) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/(internalSetFiniteTermMapEnvironment (internalSetFiniteTupleMap t) t C)
        (boundedInternalSetFiniteTermMapWitness k) :=
  ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
    boundedInternalSetFiniteTermMapWitness_complete t ∅⟩

theorem quoteInternalAssignment_mem_cumulativeHierarchy_omega_of_entries {k : ℕ}
    (A : V) {t : Fin k → V} (hA : ∀ i, t i ∈ A)
    (ht : ∀ i, t i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalAssignment A t ∈ cumulativeHierarchy (ω : V) := by
  rw [← internalSetFiniteTupleMap_eq_quoteInternalAssignment A t hA]
  exact internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega ht

theorem exists_hf_boundedInternalSetFiniteTermMapWitness_quote {k : ℕ}
    (A : V) {t : Fin k → V} (hA : ∀ i, t i ∈ A) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/(internalSetFiniteTermMapEnvironment (quoteInternalAssignment A t) t C)
        (boundedInternalSetFiniteTermMapWitness k) := by
  rw [← internalSetFiniteTupleMap_eq_quoteInternalAssignment A t hA]
  exact exists_hf_boundedInternalSetFiniteTermMapWitness t

end LO.FirstOrder.SetTheory
