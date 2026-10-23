module

public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A nested function history with exact outer domain A, inner values in
B, and actual row sets and their exact domains in C. Inner domains may
vary from row to row. All quantifiers are literally membership-bounded. -/
def boundedIndexedFunctionGraph (h A B C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph h A C ⋏
    membershipBall A (membershipBex (Rew.bShift C)
      (boundedValueGraph #0 (Rew.bShift (Rew.bShift h)) #1 ⋏
        membershipBex (Rew.bShift (Rew.bShift C))
          (boundedFunctionGraph #1 #0 (Rew.bShift (Rew.bShift (Rew.bShift B))))))

theorem boundedIndexedFunctionGraph_membershipBounded (h A B C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedIndexedFunctionGraph h A B C) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball A (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
      (.bex _ (boundedFunctionGraph_membershipBounded _ _ _)))))

/-- The fixed native matrix has argument order h,A,B,C. It imposes no HF,
transitivity, natural-index, recurrence, or read-closure condition. -/
def boundedIndexedFunction : Semisentence ℒₛₑₜ 4 := boundedIndexedFunctionGraph #0 #1 #2 #3

theorem boundedIndexedFunction_membershipBounded : IsMembershipBounded boundedIndexedFunction :=
  boundedIndexedFunctionGraph_membershipBounded _ _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedIndexedFunctionGraph_iff (h A B C : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedIndexedFunctionGraph h A B C) ↔
      h.valm V e ε ∈ C.valm V e ε ^ A.valm V e ε ∧
        ∀ p ∈ A.valm V e ε,
          domain ((h.valm V e ε) ‘ p) ∈ C.valm V e ε ∧
            ((h.valm V e ε) ‘ p) ∈ B.valm V e ε ^ domain ((h.valm V e ε) ‘ p) := by
  have hEval : Semiformula.Evalm V e ε (boundedIndexedFunctionGraph h A B C) ↔
      h.valm V e ε ∈ C.valm V e ε ^ A.valm V e ε ∧
        ∀ p ∈ A.valm V e ε, ∃ r ∈ C.valm V e ε,
          r = (h.valm V e ε) ‘ p ∧ ∃ D ∈ C.valm V e ε, r ∈ B.valm V e ε ^ D := by
    simp [boundedIndexedFunctionGraph,eval_boundedValueGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨hOuter,hRows⟩
    refine ⟨hOuter,?_⟩
    intro p hp
    obtain ⟨r,_hr,rfl,D,hD,hRow⟩ := hRows p hp
    have hDomain := domain_eq_of_mem_function hRow
    refine ⟨hDomain.symm ▸ hD,?_⟩
    simpa only [hDomain] using hRow
  · rintro ⟨hOuter,hRows⟩
    refine ⟨hOuter,?_⟩
    intro p hp
    exact ⟨(h.valm V e ε) ‘ p,
      range_subset_of_mem_function hOuter _ (value_mem_range hOuter hp),
      rfl,domain ((h.valm V e ε) ‘ p),(hRows p hp).1,(hRows p hp).2⟩

theorem eval_boundedIndexedFunction_iff (e : Fin 4 → V) :
    V ⊧/e boundedIndexedFunction ↔
      e 0 ∈ e 3 ^ e 1 ∧ ∀ p ∈ e 1,
        domain ((e 0) ‘ p) ∈ e 3 ∧ ((e 0) ‘ p) ∈ e 2 ^ domain ((e 0) ‘ p) :=
  eval_boundedIndexedFunctionGraph_iff #0 #1 #2 #3 e Empty.elim

instance boundedIndexedFunction.defined :
    ℒₛₑₜ-relation₄[V] (fun h A B C ↦ h ∈ C ^ A ∧ ∀ p ∈ A,
      domain (h ‘ p) ∈ C ∧ (h ‘ p) ∈ B ^ domain (h ‘ p)) via boundedIndexedFunction :=
  ⟨eval_boundedIndexedFunction_iff⟩

theorem boundedIndexedFunction_outer {h A B C : V}
    (hAccept : V ⊧/![h,A,B,C] boundedIndexedFunction) :
    IsFunction h ∧ domain h = A ∧ range h ⊆ C := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hAccept).1
  exact ⟨IsFunction.of_mem hOuter,domain_eq_of_mem_function hOuter,
    range_subset_of_mem_function hOuter⟩

theorem boundedIndexedFunction_row {h A B C p : V}
    (hAccept : V ⊧/![h,A,B,C] boundedIndexedFunction) (hp : p ∈ A) :
    (h ‘ p) ∈ C ∧ domain (h ‘ p) ∈ C ∧ (h ‘ p) ∈ B ^ domain (h ‘ p) := by
  obtain ⟨hOuter,hRows⟩ := (eval_boundedIndexedFunction_iff _).mp hAccept
  exact ⟨range_subset_of_mem_function hOuter _ (value_mem_range hOuter hp),hRows p hp⟩

/-- Extraction from an actual outer graph row does not assume an index
was previously certified to lie in A. Genuine row membership supplies it. -/
theorem boundedIndexedFunction_actual_row {h A B C p r : V}
    (hAccept : V ⊧/![h,A,B,C] boundedIndexedFunction) (hpr : ⟨p,r⟩ₖ ∈ h) :
    p ∈ A ∧ r ∈ C ∧ domain r ∈ C ∧ r ∈ B ^ domain r := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hAccept).1
  have hp := (mem_of_mem_functions hOuter hpr).1
  have hr : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  exact ⟨hp,hr ▸ boundedIndexedFunction_row hAccept hp⟩

/-- Actual outer and inner rows witness each lookup. No conclusion is
drawn from totalized lookup at an absent inner argument. -/
theorem boundedIndexedFunction_pair {h A B C p k : V}
    (hAccept : V ⊧/![h,A,B,C] boundedIndexedFunction) (hp : p ∈ A)
    (hk : k ∈ domain (h ‘ p)) :
    ∃ r ∈ C, ∃ D ∈ C, ∃ y ∈ B,
      ⟨p,r⟩ₖ ∈ h ∧ D = domain r ∧ ⟨k,y⟩ₖ ∈ r ∧ y = (h ‘ p) ‘ k := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hAccept).1
  obtain ⟨hr,hD,hRow⟩ := boundedIndexedFunction_row hAccept hp
  obtain ⟨y,hy,hky⟩ := exists_of_mem_function hRow k hk
  have hpr : ⟨p,h ‘ p⟩ₖ ∈ h := by
    obtain ⟨r,_hr,hpr⟩ := exists_of_mem_function hOuter p hp
    exact (value_eq_of_kpair_mem hOuter hpr).symm ▸ hpr
  exact ⟨h ‘ p,hr,domain (h ‘ p),hD,y,hy,hpr,rfl,hky,
    (value_eq_of_kpair_mem hRow hky).symm⟩

theorem boundedIndexedFunction_mono_support {h A B C B' C' : V}
    (hBB' : B ⊆ B') (hCC' : C ⊆ C')
    (hAccept : V ⊧/![h,A,B,C] boundedIndexedFunction) :
    V ⊧/![h,A,B',C'] boundedIndexedFunction := by
  obtain ⟨hOuter,hRows⟩ := (eval_boundedIndexedFunction_iff _).mp hAccept
  apply (eval_boundedIndexedFunction_iff _).mpr
  refine ⟨mem_function_of_mem_function_of_subset hOuter hCC',?_⟩
  intro p hp
  exact ⟨hCC' _ (hRows p hp).1,
    mem_function_of_mem_function_of_subset (hRows p hp).2 hBB'⟩

/-- An intrinsic common bound for both coordinates of every pair in
every actual row of a history, including arbitrary raw histories. -/
noncomputable def indexedFunctionValuesBound (h : V) : V := ⋃ˢ ⋃ˢ ⋃ˢ (range h)

/-- Actual row sets and their exact domains share one set-sized bound.
Power is used only to construct this convenient support, not in the
bounded checker syntax. -/
noncomputable def indexedFunctionRowsBound (h : V) : V :=
  range h ∪ ℘ (indexedFunctionValuesBound h)

instance indexedFunctionValuesBound.definable :
    ℒₛₑₜ-function₁[V] (indexedFunctionValuesBound : V → V) := by
  unfold indexedFunctionValuesBound
  definability

instance indexedFunctionRowsBound.definable :
    ℒₛₑₜ-function₁[V] (indexedFunctionRowsBound : V → V) := by
  unfold indexedFunctionRowsBound
  definability

theorem indexedFunctionValuesBound_contains {h r : V} (hr : r ∈ range h) :
    ⋃ˢ ⋃ˢ r ⊆ indexedFunctionValuesBound h := by
  intro x hx
  obtain ⟨v,hv,hx⟩ := mem_sUnion_iff.mp hx
  obtain ⟨w,hw,hv⟩ := mem_sUnion_iff.mp hv
  exact mem_sUnion_iff.mpr ⟨v,mem_sUnion_iff.mpr
    ⟨w,mem_sUnion_iff.mpr ⟨r,hr,hw⟩,hv⟩,hx⟩

/-- Every nested functional history has an accepted common support.
The statement has no HF, definability, transitivity or finite-index
assumptions on the history or its rows. -/
theorem boundedIndexedFunction_canonical {h : V} (hh : IsFunction h)
    (hRows : ∀ p ∈ domain h, IsFunction (h ‘ p)) :
    V ⊧/![h,domain h,indexedFunctionValuesBound h,indexedFunctionRowsBound h]
      boundedIndexedFunction := by
  apply (eval_boundedIndexedFunction_iff _).mpr
  refine ⟨mem_function_of_mem_function_of_subset hh.mem_function (by
    intro r hr
    exact mem_union_iff.mpr (Or.inl hr)),?_⟩
  intro p hp
  have hr : h ‘ p ∈ range h := value_mem_range hh.mem_function hp
  have hBound := indexedFunctionValuesBound_contains hr
  have hDomain : domain (h ‘ p) ⊆ indexedFunctionValuesBound h :=
    subset_trans (show domain (h ‘ p) ⊆ ⋃ˢ ⋃ˢ (h ‘ p) from sep_subset) hBound
  have hRange : range (h ‘ p) ⊆ indexedFunctionValuesBound h :=
    subset_trans (show range (h ‘ p) ⊆ ⋃ˢ ⋃ˢ (h ‘ p) from sep_subset) hBound
  exact ⟨mem_union_iff.mpr (Or.inr (mem_power_iff.mpr hDomain)),
    mem_function_of_mem_function_of_subset (hRows p hp).mem_function hRange⟩

theorem exists_boundedIndexedFunction {h : V} (hh : IsFunction h)
    (hRows : ∀ p ∈ domain h, IsFunction (h ‘ p)) :
    ∃ A B C, V ⊧/![h,A,B,C] boundedIndexedFunction :=
  ⟨_,_,_,boundedIndexedFunction_canonical hh hRows⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem indexedFunctionValuesBound_mem_cumulativeHierarchy_omega {h : V}
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    indexedFunctionValuesBound h ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.sUnion_mem_cumulativeHierarchy (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy
    (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy (IsOrdinal.ω.range_mem_cumulativeHierarchy hh)))

theorem indexedFunctionRowsBound_mem_cumulativeHierarchy_omega {h : V}
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    indexedFunctionRowsBound h ∈ cumulativeHierarchy (ω : V) := by
  change ⋃ˢ doubleton (range h) (℘ (indexedFunctionValuesBound h)) ∈ cumulativeHierarchy (ω : V)
  exact IsOrdinal.ω.sUnion_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy
      (IsOrdinal.ω.range_mem_cumulativeHierarchy hh)
      (isLimitOrdinal_omega.power_mem_cumulativeHierarchy
        (indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hh)))

/-- HF histories have HF common supports. Only the already supplied
finite history is bounded; no whole omega table is asserted HF. -/
theorem exists_hf_boundedIndexedFunction {h : V}
    (hh : IsFunction h) (hRows : ∀ p ∈ domain h, IsFunction (h ‘ p))
    (hHF : h ∈ cumulativeHierarchy (ω : V)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![h,A,B,C] boundedIndexedFunction :=
  ⟨domain h,IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF,
    indexedFunctionValuesBound h,indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF,
    indexedFunctionRowsBound h,indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF,
    boundedIndexedFunction_canonical hh hRows⟩

end LO.FirstOrder.SetTheory
