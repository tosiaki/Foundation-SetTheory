module

public import Foundation.FirstOrder.SetTheory.InternalGodelPresentationLocal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A typed native presentation of its full ambient output. B need not
be in A or any local checking carrier, and need not be a subset of A. -/
def IsInternalGodelPresentationOf (A p B : V) : Prop :=
  ∃ n c v : V, p = internalGodelPresentationCode n c v ∧
    IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      B = internalGodelEval (internalGodelInputAssignment A n v) c

instance IsInternalGodelPresentationOf.definable :
    ℒₛₑₜ-relation₃[V] IsInternalGodelPresentationOf := by
  unfold IsInternalGodelPresentationOf
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  have hCode : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 4 = internalGodelPresentationCode (w 2) (w 1) (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₃.comp (F := internalGodelSubsetQuery)
        (.projection 2) (.projection 1) (.projection 0))
  have hExpr : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalGodelExpression (succ (w 2)) (w 1)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 2)) (.projection 1)
  have hAssign : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalAssignment (w 3) (w 2) (w 0)) :=
    Language.DefinableRel₃.comp (P := IsInternalAssignment)
      (.projection 3) (.projection 2) (.projection 0)
  have hInput : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      internalGodelInputAssignment (w 3) (w 2) (w 0)) :=
    Language.DefinableFunction₃.comp (F := internalGodelInputAssignment)
      (.projection 3) (.projection 2) (.projection 0)
  have hOutput : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 5 = internalGodelEval (internalGodelInputAssignment (w 3) (w 2) (w 0)) (w 1)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 5)
      (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 1))
  exact hCode.and (hExpr.and (hAssign.and hOutput))

theorem isInternalGodelPresentationOf_code_iff {A n c v B : V} :
    IsInternalGodelPresentationOf A (internalGodelPresentationCode n c v) B ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
        B = internalGodelEval (internalGodelInputAssignment A n v) c := by
  constructor
  · rintro ⟨m,d,w,hCode,hc,hv,hB⟩
    obtain ⟨rfl,rfl,rfl⟩ := internalGodelPresentationCode_eq_iff.mp hCode
    exact ⟨hc,hv,hB⟩
  · rintro ⟨hc,hv,hB⟩
    exact ⟨n,c,v,rfl,hc,hv,hB⟩

/-- Both presentations have independent native arities and assignments.
The common witness is the actual full output, not its carrier trace. -/
def IsInternalGodelIndependentEqualityQuery (A z : V) : Prop :=
  ∃ p q B : V, z = ⟨p,q⟩ₖ ∧
    IsInternalGodelPresentationOf A p B ∧ IsInternalGodelPresentationOf A q B

instance IsInternalGodelIndependentEqualityQuery.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelIndependentEqualityQuery := by
  unfold IsInternalGodelIndependentEqualityQuery
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  exact (Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₂.comp (F := kpair) (.projection 2) (.projection 1))).and
    ((Language.DefinableRel₃.comp (P := IsInternalGodelPresentationOf)
      (.projection 3) (.projection 2) (.projection 0)).and
      (Language.DefinableRel₃.comp (P := IsInternalGodelPresentationOf)
        (.projection 3) (.projection 1) (.projection 0)))

/-- Pool of actual valid presentations, bounded by HF keys and native
finite assignments. No output set or evaluation graph is stored in a row. -/
noncomputable def internalGodelPresentationPool (A : V) : V :=
  sep (cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A)
    (fun p ↦ ∃ B, IsInternalGodelPresentationOf A p B)
    (Language.Definable.exs
      (Language.DefinableRel₃.comp (P := IsInternalGodelPresentationOf)
        (.const A) (.projection 1) (.projection 0)))

theorem mem_internalGodelPresentationPool_iff {A p : V} :
    p ∈ internalGodelPresentationPool A ↔ ∃ B, IsInternalGodelPresentationOf A p B := by
  rw [internalGodelPresentationPool,mem_sep_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨B,hB⟩
    refine ⟨?_,B,hB⟩
    obtain ⟨n,c,v,rfl,hc,hv,_hOutput⟩ := hB
    exact mem_prod_iff.mpr ⟨⟨n,c⟩ₖ,
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
        (internalGodelExpression_mem_cumulativeHierarchy_omega hc),
      v,hv.mem_internalFiniteAssignments,rfl⟩

instance internalGodelPresentationPool.definable :
    ℒₛₑₜ-function₁[V] internalGodelPresentationPool := by
  letI : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by definability
  have h : ℒₛₑₜ-relation[V] (fun P A : V ↦
      ∀ p, p ∈ P ↔ ∃ B, IsInternalGodelPresentationOf A p B) := by definability
  apply h.of_iff
  intro e
  simp only [mem_ext_iff,mem_internalGodelPresentationPool_iff]
  rfl

/-- The ambient whole relation is Separation on the valid presentation
pool product. Local checking and fixed-stage admission are separate. -/
noncomputable def internalGodelIndependentEqualityQueries (A : V) : V :=
  sep (internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A)
    (IsInternalGodelIndependentEqualityQuery A)
    (Language.DefinableRel.comp (P := IsInternalGodelIndependentEqualityQuery)
      (.const A) (.projection 0))

theorem mem_internalGodelIndependentEqualityQueries_iff {A z : V} :
    z ∈ internalGodelIndependentEqualityQueries A ↔ IsInternalGodelIndependentEqualityQuery A z := by
  rw [internalGodelIndependentEqualityQueries,mem_sep_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨p,q,B,rfl,hp,hq⟩ := h
    exact kpair_mem_iff.mpr ⟨mem_internalGodelPresentationPool_iff.mpr ⟨B,hp⟩,
      mem_internalGodelPresentationPool_iff.mpr ⟨B,hq⟩⟩

instance internalGodelIndependentEqualityQueries.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ internalGodelIndependentEqualityQueries A) := by
  have h := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := IsInternalGodelIndependentEqualityQuery (V := V))
    (.projection (1 : Fin 2)) (.projection 0)
  apply h.of_iff
  intro e
  exact mem_internalGodelIndependentEqualityQueries_iff

instance internalGodelIndependentEqualityQueries.definable :
    ℒₛₑₜ-function₁[V] internalGodelIndependentEqualityQueries := by
  letI : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by definability
  have h : ℒₛₑₜ-relation[V] (fun Q A : V ↦
      ∀ z, z ∈ Q ↔ IsInternalGodelIndependentEqualityQuery A z) := by definability
  apply h.of_iff
  intro e
  simp only [mem_ext_iff,mem_internalGodelIndependentEqualityQueries_iff]
  rfl

theorem isInternalGodelIndependentEqualityQuery_code_iff {A n c v m d w : V} :
    IsInternalGodelIndependentEqualityQuery A
      ⟨internalGodelPresentationCode n c v,internalGodelPresentationCode m d w⟩ₖ ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      IsInternalGodelExpression (succ m) d ∧ IsInternalAssignment A m w ∧
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A m w) d := by
  constructor
  · rintro ⟨p,q,B,hRow,hp,hq⟩
    obtain ⟨hP,hQ⟩ := kpair_iff.mp hRow
    rw [← hP] at hp
    rw [← hQ] at hq
    obtain ⟨hc,hv,hB⟩ := isInternalGodelPresentationOf_code_iff.mp hp
    obtain ⟨hd,hw,hB'⟩ := isInternalGodelPresentationOf_code_iff.mp hq
    exact ⟨hc,hv,hd,hw,hB.symm.trans hB'⟩
  · rintro ⟨hc,hv,hd,hw,hEq⟩
    exact ⟨internalGodelPresentationCode n c v,internalGodelPresentationCode m d w,
      internalGodelEval (internalGodelInputAssignment A n v) c,rfl,
      ⟨n,c,v,rfl,hc,hv,rfl⟩,⟨m,d,w,rfl,hd,hw,hEq⟩⟩

theorem internalGodelIndependentEqualityQuery_mem_iff {A n c v m d w : V} :
    (⟨internalGodelPresentationCode n c v,internalGodelPresentationCode m d w⟩ₖ : V) ∈
      internalGodelIndependentEqualityQueries A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      IsInternalGodelExpression (succ m) d ∧ IsInternalAssignment A m w ∧
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A m w) d :=
  mem_internalGodelIndependentEqualityQueries_iff.trans isInternalGodelIndependentEqualityQuery_code_iff

theorem internalGodelPresentationPool_subset_constructibleHierarchy_advance_five
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelPresentationPool (constructibleHierarchy α) ⊆
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  intro p hp
  obtain ⟨B,n,c,v,rfl,hc,hv,_hB⟩ := mem_internalGodelPresentationPool_iff.mp hp
  exact internalGodelPresentationCode_mem_constructibleHierarchy_advance_five hα hω hc hv

/-- Each actual independent-equality row is supported by seven stages.
This is a row-subset bound, not membership of the whole relation. -/
theorem internalGodelIndependentEqualityQueries_subset_constructibleHierarchy_advance_seven
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelIndependentEqualityQueries (constructibleHierarchy α) ⊆
      constructibleHierarchy (constructibleStageAdvance α 7) := by
  intro z hz
  obtain ⟨p,q,B,rfl,hp,hq⟩ := mem_internalGodelIndependentEqualityQueries_iff.mp hz
  have hP : p ∈ constructibleHierarchy (constructibleStageAdvance α 5) :=
    internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω p
      (mem_internalGodelPresentationPool_iff.mpr ⟨B,hp⟩)
  have hQ : q ∈ constructibleHierarchy (constructibleStageAdvance α 5) :=
    internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω q
      (mem_internalGodelPresentationPool_iff.mpr ⟨B,hq⟩)
  simpa only [constructibleStageAdvance] using kpair_mem_constructibleHierarchy_advance_two
    (constructibleStageAdvance_isOrdinal hα 5) hP hQ

end LO.FirstOrder.SetTheory
