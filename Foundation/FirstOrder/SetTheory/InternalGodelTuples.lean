module

public import Foundation.FirstOrder.SetTheory.OmegaClassIteration
public import Foundation.FirstOrder.SetTheory.InternalAssignment
public import Foundation.FirstOrder.SetTheory.MembershipRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A genuine native omega history of repeated left projections. -/
noncomputable def internalGodelTupleTailHistory (z : V) : V :=
  omegaClassIteration kpair.π₁ (by definability) z

instance internalGodelTupleTailHistory.definable :
    ℒₛₑₜ-function₁[V] internalGodelTupleTailHistory := by
  unfold internalGodelTupleTailHistory
  exact omegaClassIteration.definable _ _

/-- Drop a native finite number of outer tuple coordinates. -/
noncomputable def internalGodelTupleTail (i z : V) : V :=
  (internalGodelTupleTailHistory z) ‘ i

instance internalGodelTupleTail.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleTail := by
  unfold internalGodelTupleTail
  definability

@[simp] theorem internalGodelTupleTail_zero (z : V) :
    internalGodelTupleTail (0 : V) z = z :=
  (omegaClassIteration_spec kpair.π₁ (by definability) z).2.2.1

theorem internalGodelTupleTail_succ {i : V} (hi : i ∈ (ω : V)) (z : V) :
    internalGodelTupleTail (succ i) z = kpair.π₁ (internalGodelTupleTail i z) :=
  (omegaClassIteration_spec kpair.π₁ (by definability) z).2.2.2 i hi

theorem internalGodelTupleTail_succ_input {i : V} (hi : i ∈ (ω : V)) (z : V) :
    internalGodelTupleTail (succ i) z = internalGodelTupleTail i (kpair.π₁ z) := by
  have hAll : ∀ i ∈ (ω : V), ∀ z : V,
      internalGodelTupleTail (succ i) z = internalGodelTupleTail i (kpair.π₁ z) := by
    apply naturalNumber_induction (P := fun i ↦ ∀ z : V,
      internalGodelTupleTail (succ i) z = internalGodelTupleTail i (kpair.π₁ z))
      (by definability)
    · intro z
      rw [internalGodelTupleTail_succ zero_mem_ω,internalGodelTupleTail_zero,
        internalGodelTupleTail_zero]
    · intro i hi ih z
      rw [internalGodelTupleTail_succ (ω_succ_closed hi),ih,
        internalGodelTupleTail_succ hi]
  exact hAll i hi z

@[simp] theorem internalGodelTupleTail_succ_kpair {i : V}
    (hi : i ∈ (ω : V)) (z x : V) :
    internalGodelTupleTail (succ i) ⟨z,x⟩ₖ = internalGodelTupleTail i z := by
  rw [internalGodelTupleTail_succ_input hi,kpair.π₁_kpair]

/-- Total coordinate reading; shape checking is separate. -/
noncomputable def internalGodelTupleRead (i z : V) : V :=
  kpair.π₂ (internalGodelTupleTail i z)

instance internalGodelTupleRead.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleRead := by
  unfold internalGodelTupleRead
  definability

@[simp] theorem internalGodelTupleRead_zero (z : V) :
    internalGodelTupleRead (0 : V) z = kpair.π₂ z := by
  rw [internalGodelTupleRead,internalGodelTupleTail_zero]

@[simp] theorem internalGodelTupleRead_succ_kpair {i : V}
    (hi : i ∈ (ω : V)) (z x : V) :
    internalGodelTupleRead (succ i) ⟨z,x⟩ₖ = internalGodelTupleRead i z := by
  rw [internalGodelTupleRead,internalGodelTupleTail_succ_kpair hi]
  rfl

/-- Decode by Replacement on the actual native domain, not an external
enumeration of its elements. Malformed rows still have total raw reads. -/
noncomputable def internalGodelTupleDecode (n z : V) : V :=
  classFunctionRestriction (fun i ↦ internalGodelTupleRead i z) (by definability) n

instance internalGodelTupleDecode.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleDecode := by
  have hd : ℒₛₑₜ-relation₃[V] (fun r n z ↦ ∀ p,
      p ∈ r ↔ ∃ i ∈ n, p = ⟨i,internalGodelTupleRead i z⟩ₖ) := by definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalGodelTupleDecode,mem_classFunctionRestriction]
  rfl

instance internalGodelTupleDecode.isFunction (n z : V) :
    IsFunction (internalGodelTupleDecode n z) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalGodelTupleDecode_domain (n z : V) :
    domain (internalGodelTupleDecode n z) = n := domain_classFunctionRestriction _ _ _

theorem internalGodelTupleDecode_value {n z i : V} (hi : i ∈ n) :
    (internalGodelTupleDecode n z) ‘ i = internalGodelTupleRead i z :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

/-- Exact native finite tuple shape. Each row must actually be an ordered
pair and the last left tail must be empty; raw projection defaults alone
are not a certificate of tuple shape. -/
def IsInternalGodelTuple (n z : V) : Prop :=
  n ∈ (ω : V) ∧ internalGodelTupleTail n z = ∅ ∧
    ∀ i ∈ n, internalGodelTupleTail i z =
      ⟨internalGodelTupleTail (succ i) z,internalGodelTupleRead i z⟩ₖ

instance IsInternalGodelTuple.definable : ℒₛₑₜ-relation[V] IsInternalGodelTuple := by
  unfold IsInternalGodelTuple
  definability

@[simp] theorem isInternalGodelTuple_zero (z : V) :
    IsInternalGodelTuple (0 : V) z ↔ z = ∅ := by
  simp only [IsInternalGodelTuple,zero_mem_ω,internalGodelTupleTail_zero,true_and]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,fun _ hi ↦ False.elim (not_mem_empty (by simpa only [zero_def] using hi))⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem native_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) :
    (0 : V) ∈ succ n := by
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem native_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

theorem isInternalGodelTuple_succ_kpair {n : V} (hn : n ∈ (ω : V)) (z x : V) :
    IsInternalGodelTuple (succ n) ⟨z,x⟩ₖ ↔ IsInternalGodelTuple n z := by
  constructor
  · intro h
    refine ⟨hn,?_,?_⟩
    · simpa only [internalGodelTupleTail_succ_kpair hn] using h.2.1
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hn _ hi
      have hRow := h.2.2 (succ i) (native_succ_mem_succ hn hi)
      simpa only [internalGodelTupleTail_succ_kpair hiω,
        internalGodelTupleTail_succ_kpair (ω_succ_closed hiω),
        internalGodelTupleRead_succ_kpair hiω] using hRow
  · intro h
    refine ⟨ω_succ_closed hn,?_,?_⟩
    · simpa only [internalGodelTupleTail_succ_kpair hn] using h.2.1
    · intro i hi
      rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
      · simp only [internalGodelTupleTail_zero,internalGodelTupleTail_succ_kpair zero_mem_ω,
          internalGodelTupleRead_zero,kpair.π₂_kpair]
      · have hjω := IsOrdinal.ω.transitive _ hn _ hj
        simpa only [internalGodelTupleTail_succ_kpair hjω,
          internalGodelTupleTail_succ_kpair (ω_succ_closed hjω),
          internalGodelTupleRead_succ_kpair hjω] using h.2.2 j hj

theorem isInternalGodelTuple_succ_iff {n z : V} (hn : n ∈ (ω : V)) :
    IsInternalGodelTuple (succ n) z ↔
      ∃ t x : V, IsInternalGodelTuple n t ∧ z = ⟨t,x⟩ₖ := by
  constructor
  · intro h
    have hPair := h.2.2 0 (native_zero_mem_succ hn)
    simp only [internalGodelTupleTail_zero,internalGodelTupleTail_succ zero_mem_ω,
      internalGodelTupleRead_zero] at hPair
    refine ⟨kpair.π₁ z,kpair.π₂ z,?_,hPair⟩
    exact (isInternalGodelTuple_succ_kpair hn _ _).mp (hPair ▸ h)
  · rintro ⟨t,x,ht,rfl⟩
    exact (isInternalGodelTuple_succ_kpair hn t x).mpr ht

/-- Restrict successor-index reads of an arbitrary raw graph. -/
noncomputable def internalGodelAssignmentTail (n v : V) : V :=
  classFunctionRestriction (fun i ↦ v ‘ (succ i)) (by definability) n

instance internalGodelAssignmentTail.definable :
    ℒₛₑₜ-function₂[V] internalGodelAssignmentTail := by
  have hd : ℒₛₑₜ-relation₃[V] (fun r n v ↦ ∀ p,
      p ∈ r ↔ ∃ i ∈ n, p = ⟨i,v ‘ (succ i)⟩ₖ) := by definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalGodelAssignmentTail,mem_classFunctionRestriction]
  rfl

instance internalGodelAssignmentTail.isFunction (n v : V) :
    IsFunction (internalGodelAssignmentTail n v) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalGodelAssignmentTail_domain (n v : V) :
    domain (internalGodelAssignmentTail n v) = n := domain_classFunctionRestriction _ _ _

theorem internalGodelAssignmentTail_value {n v i : V} (hi : i ∈ n) :
    (internalGodelAssignmentTail n v) ‘ i = v ‘ (succ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

/-- Every raw graph has exactly one native tuple of the specified arity
with its reads. No assumption that the raw graph is a function is needed. -/
theorem existsUnique_internalGodelTupleCode {n : V} (hn : n ∈ (ω : V)) (v : V) :
    ∃! z : V, IsInternalGodelTuple n z ∧
      ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i := by
  have hAll : ∀ n ∈ (ω : V), ∀ v : V,
      ∃! z : V, IsInternalGodelTuple n z ∧
        ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i := by
    apply naturalNumber_induction (P := fun n ↦ ∀ v : V,
      ∃! z : V, IsInternalGodelTuple n z ∧
        ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i) (by definability)
    · intro v
      refine ⟨∅,⟨(isInternalGodelTuple_zero _).mpr rfl,?_⟩,?_⟩
      · intro i hi
        exact False.elim (not_mem_empty (by simpa only [zero_def] using hi))
      · intro z hz
        exact (isInternalGodelTuple_zero _).mp hz.1
    · intro n hn ih v
      obtain ⟨t,ht,hUnique⟩ := ih (internalGodelAssignmentTail n v)
      refine ⟨⟨t,v ‘ (0 : V)⟩ₖ,⟨(isInternalGodelTuple_succ_kpair hn _ _).mpr ht.1,?_⟩,?_⟩
      · intro i hi
        rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
        · simp only [internalGodelTupleRead_zero,kpair.π₂_kpair]
        · rw [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hj),
            ht.2 j hj,internalGodelAssignmentTail_value hj]
      · intro z hz
        obtain ⟨t',x,ht',rfl⟩ := (isInternalGodelTuple_succ_iff hn).mp hz.1
        have hTail : t' = t := hUnique t' ⟨ht',?_⟩
        · have hHead := hz.2 0 (native_zero_mem_succ hn)
          simp only [internalGodelTupleRead_zero,kpair.π₂_kpair] at hHead
          rw [hTail,hHead]
        · intro i hi
          rw [internalGodelAssignmentTail_value hi]
          have hRead := hz.2 (succ i) (native_succ_mem_succ hn hi)
          simpa only [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hi)]
            using hRead
  exact hAll n hn v

/-- Total native encoder. Only a malformed arity has the empty default;
all raw assignment reads at valid native finite arity are preserved. -/
noncomputable def internalGodelTupleCode (n v : V) : V := by
  classical
  exact if hn : n ∈ (ω : V) then Classical.choose (existsUnique_internalGodelTupleCode hn v)
    else ∅

theorem internalGodelTupleCode_spec {n : V} (hn : n ∈ (ω : V)) (v : V) :
    IsInternalGodelTuple n (internalGodelTupleCode n v) ∧
      ∀ i ∈ n, internalGodelTupleRead i (internalGodelTupleCode n v) = v ‘ i := by
  classical
  unfold internalGodelTupleCode
  rw [dif_pos hn]
  exact (Classical.choose_spec (existsUnique_internalGodelTupleCode hn v)).1

instance internalGodelTupleCode.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleCode := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z n v ↦
      (n ∈ (ω : V) ∧ IsInternalGodelTuple n z ∧
        ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i) ∨
      (n ∉ (ω : V) ∧ z = ∅)) := by definability
  apply hd.of_iff
  intro e
  change e 0 = internalGodelTupleCode (e 1) (e 2) ↔ _
  constructor
  · intro h
    rw [h]
    by_cases hn : e 1 ∈ (ω : V)
    · exact Or.inl ⟨hn,internalGodelTupleCode_spec hn (e 2)⟩
    · exact Or.inr ⟨hn,by simp only [internalGodelTupleCode,dif_neg hn]⟩
  · rintro (⟨hn,h⟩ | ⟨hn,h⟩)
    · simpa only [internalGodelTupleCode,dif_pos hn] using
        (Classical.choose_spec (existsUnique_internalGodelTupleCode hn (e 2))).2 _ h
    · simpa only [internalGodelTupleCode,dif_neg hn] using h

@[simp] theorem internalGodelTupleCode_zero (v : V) :
    internalGodelTupleCode (0 : V) v = ∅ :=
  (isInternalGodelTuple_zero _).mp (internalGodelTupleCode_spec zero_mem_ω v).1

theorem internalGodelTupleCode_eq_of_reads {n z v : V} (hn : n ∈ (ω : V))
    (hz : IsInternalGodelTuple n z)
    (hReads : ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i) :
    z = internalGodelTupleCode n v := by
  classical
  simpa only [internalGodelTupleCode,dif_pos hn] using
    (Classical.choose_spec (existsUnique_internalGodelTupleCode hn v)).2 z ⟨hz,hReads⟩

theorem internalGodelTupleCode_prepend {A n x v : V}
    (hv : IsInternalAssignment A n v) (hx : x ∈ A) :
    internalGodelTupleCode (succ n) (assignmentPrepend A n x v) =
      ⟨internalGodelTupleCode n v,x⟩ₖ := by
  symm
  apply internalGodelTupleCode_eq_of_reads (ω_succ_closed hv.1)
    ((isInternalGodelTuple_succ_kpair hv.1 _ _).mpr (internalGodelTupleCode_spec hv.1 v).1)
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
  · rw [internalGodelTupleRead_zero,kpair.π₂_kpair,assignmentPrepend_zero hv hx]
  · rw [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hv.1 _ hj),
      (internalGodelTupleCode_spec hv.1 v).2 j hj,assignmentPrepend_succ hv hx hj]

theorem internalGodelTupleDecode_mem_function_iff (n z A : V) :
    internalGodelTupleDecode n z ∈ A ^ n ↔ ∀ i ∈ n, internalGodelTupleRead i z ∈ A := by
  constructor
  · intro h i hi
    rw [← internalGodelTupleDecode_value hi]
    exact range_subset_of_mem_function h _ (value_mem_range h hi)
  · intro h
    apply mem_function.intro
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hp
      exact kpair_mem_iff.mpr ⟨hi,h i hi⟩
    · intro i hi
      refine ⟨internalGodelTupleRead i z,kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,?_⟩
      intro y hy
      exact (kpair_mem_classFunctionRestriction.mp hy).2

theorem internalGodelTupleCode_decode {n z : V} (hz : IsInternalGodelTuple n z) :
    internalGodelTupleCode n (internalGodelTupleDecode n z) = z := by
  symm
  exact internalGodelTupleCode_eq_of_reads hz.1 hz
    (fun _ hi ↦ (internalGodelTupleDecode_value hi).symm)

theorem internalGodelTupleDecode_code {A n v : V} (hv : IsInternalAssignment A n v) :
    internalGodelTupleDecode n (internalGodelTupleCode n v) = v := by
  have hDecode : internalGodelTupleDecode n (internalGodelTupleCode n v) ∈ A ^ n := by
    apply (internalGodelTupleDecode_mem_function_iff _ _ _).mpr
    intro i hi
    rw [(internalGodelTupleCode_spec hv.1 v).2 i hi]
    exact range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hi)
  apply function_ext hDecode hv.2
  intro i hi y _hy hiy
  letI := IsFunction.of_mem hv.2
  apply (IsFunction.value_eq_iff_kpair_mem (show i ∈ domain v by
    rw [domain_eq_of_mem_function hv.2]
    exact hi)).mp
  have hVal := value_eq_of_kpair_mem hDecode hiy
  rw [internalGodelTupleDecode_value hi,(internalGodelTupleCode_spec hv.1 v).2 i hi] at hVal
  exact hVal

theorem internalGodelTupleCode_inj {A n v w : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A n w) :
    internalGodelTupleCode n v = internalGodelTupleCode n w ↔ v = w := by
  constructor
  · intro h
    have hDecode := congrArg (internalGodelTupleDecode n) h
    simpa only [internalGodelTupleDecode_code hv,internalGodelTupleDecode_code hw] using hDecode
  · rintro rfl
    rfl

/-- Native product iteration, retaining the empty tuple as its zero
coordinate product. Every internal finite arity is covered. -/
noncomputable def internalGodelTupleProductHistory (A : V) : V :=
  omegaClassIteration (fun X ↦ X ×ˢ A) (by definability) ({∅} : V)

instance internalGodelTupleProductHistory.definable :
    ℒₛₑₜ-function₁[V] internalGodelTupleProductHistory := by
  have hd : ℒₛₑₜ-relation[V] (fun f A ↦
      IsOmegaClassIteration (fun X ↦ X ×ˢ A) ({∅} : V) f) := by
    unfold IsOmegaClassIteration
    definability
  apply hd.of_iff
  intro e
  change e 0 = internalGodelTupleProductHistory (e 1) ↔ _
  constructor
  · intro h
    rw [h]
    exact omegaClassIteration_spec _ _ _
  · intro h
    exact h.unique (omegaClassIteration_spec _ _ _)

noncomputable def internalGodelTupleProduct (n A : V) : V :=
  (internalGodelTupleProductHistory A) ‘ n

instance internalGodelTupleProduct.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleProduct := by
  unfold internalGodelTupleProduct
  definability

@[simp] theorem internalGodelTupleProduct_zero (A : V) :
    internalGodelTupleProduct (0 : V) A = {∅} :=
  (omegaClassIteration_spec (fun X ↦ X ×ˢ A) (by definability) ({∅} : V)).2.2.1

theorem internalGodelTupleProduct_succ {n : V} (hn : n ∈ (ω : V)) (A : V) :
    internalGodelTupleProduct (succ n) A = internalGodelTupleProduct n A ×ˢ A :=
  (omegaClassIteration_spec (fun X ↦ X ×ˢ A) (by definability) ({∅} : V)).2.2.2 n hn

theorem mem_internalGodelTupleProduct_iff_reads {n : V} (hn : n ∈ (ω : V)) (A z : V) :
    z ∈ internalGodelTupleProduct n A ↔
      IsInternalGodelTuple n z ∧ ∀ i ∈ n, internalGodelTupleRead i z ∈ A := by
  have hAll : ∀ n ∈ (ω : V), ∀ A z : V,
      z ∈ internalGodelTupleProduct n A ↔
        IsInternalGodelTuple n z ∧ ∀ i ∈ n, internalGodelTupleRead i z ∈ A := by
    apply naturalNumber_induction (P := fun n ↦ ∀ A z : V,
      z ∈ internalGodelTupleProduct n A ↔
        IsInternalGodelTuple n z ∧ ∀ i ∈ n, internalGodelTupleRead i z ∈ A) (by definability)
    · intro A z
      rw [internalGodelTupleProduct_zero,mem_singleton_iff,isInternalGodelTuple_zero]
      constructor
      · intro h
        exact ⟨h,fun _ hi ↦ False.elim (not_mem_empty (by simpa only [zero_def] using hi))⟩
      · exact And.left
    · intro n hn ih A z
      rw [internalGodelTupleProduct_succ hn]
      constructor
      · intro h
        obtain ⟨t,ht,x,hx,rfl⟩ := mem_prod_iff.mp h
        have ht' := (ih A t).mp ht
        refine ⟨(isInternalGodelTuple_succ_kpair hn t x).mpr ht'.1,?_⟩
        intro i hi
        rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
        · simpa only [internalGodelTupleRead_zero,kpair.π₂_kpair] using hx
        · simpa only [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hj)]
            using ht'.2 j hj
      · rintro ⟨hShape,hReads⟩
        obtain ⟨t,x,ht,rfl⟩ := (isInternalGodelTuple_succ_iff hn).mp hShape
        apply kpair_mem_iff.mpr
        constructor
        · apply (ih A t).mpr
          refine ⟨ht,?_⟩
          intro i hi
          have hRead := hReads (succ i) (native_succ_mem_succ hn hi)
          simpa only [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hi)]
            using hRead
        · have hRead := hReads 0 (native_zero_mem_succ hn)
          simpa only [internalGodelTupleRead_zero,kpair.π₂_kpair] using hRead
  exact hAll n hn A z

/-- Exact box recognition: shape and all decoded values are checked,
including zero arity and internally nonstandard finite arities. -/
theorem mem_internalGodelTupleProduct_iff {n : V} (hn : n ∈ (ω : V)) (A z : V) :
    z ∈ internalGodelTupleProduct n A ↔
      IsInternalGodelTuple n z ∧ internalGodelTupleDecode n z ∈ A ^ n := by
  rw [mem_internalGodelTupleProduct_iff_reads hn,internalGodelTupleDecode_mem_function_iff]

theorem internalGodelTupleCode_mem_product_iff {n : V} (hn : n ∈ (ω : V)) (A v : V) :
    internalGodelTupleCode n v ∈ internalGodelTupleProduct n A ↔ ∀ i ∈ n, v ‘ i ∈ A := by
  rw [mem_internalGodelTupleProduct_iff_reads hn]
  have hSpec := internalGodelTupleCode_spec hn v
  simp only [hSpec.1,true_and]
  constructor
  · intro h i hi
    simpa only [hSpec.2 i hi] using h i hi
  · intro h i hi
    simpa only [hSpec.2 i hi] using h i hi

/-- Encoding and decoding give the exact native box bijection. The
companion injectivity and decode-code laws cover genuine assignments. -/
theorem mem_internalGodelTupleProduct_iff_exists {n : V} (hn : n ∈ (ω : V)) (A z : V) :
    z ∈ internalGodelTupleProduct n A ↔
      ∃ v ∈ A ^ n, z = internalGodelTupleCode n v := by
  constructor
  · intro hz
    obtain ⟨hShape,hDecode⟩ := (mem_internalGodelTupleProduct_iff hn A z).mp hz
    exact ⟨internalGodelTupleDecode n z,hDecode,(internalGodelTupleCode_decode hShape).symm⟩
  · rintro ⟨v,hv,rfl⟩
    apply (internalGodelTupleCode_mem_product_iff hn A v).mpr
    intro i hi
    exact range_subset_of_mem_function hv _ (value_mem_range hv hi)

end LO.FirstOrder.SetTheory
