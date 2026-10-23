module

public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.InternalSetProofDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A label occurs strictly before i exactly when some actual row with
first component in i has that label. No functionhood is assumed. -/
def boundedInternalSetProofPrefixMemGraph (y d i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex i (boundedPairMemGraph (Rew.bShift d) #0 (Rew.bShift y))

theorem boundedInternalSetProofPrefixMemGraph_membershipBounded
    (y d i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetProofPrefixMemGraph y d i) :=
  .bex i (boundedPairMemGraph_membershipBounded _ _ _)

/-- Intrinsic pair bounds check both inclusions of the whole strict
prefix range. Junk rows are ignored, as in the original restriction. -/
def boundedInternalSetProofPrefixGraph (H d i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall H (boundedInternalSetProofPrefixMemGraph #0 (Rew.bShift d) (Rew.bShift i)) ⋏
    membershipBall d (membershipBall #0 (membershipBall #0
      (boundedInternalSetProofPrefixMemGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift d)))
          (Rew.bShift (Rew.bShift (Rew.bShift i))) ➝
        Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift (Rew.bShift (Rew.bShift H))])))

theorem boundedInternalSetProofPrefixGraph_membershipBounded
    (H d i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetProofPrefixGraph H d i) :=
  .and (.ball H (boundedInternalSetProofPrefixMemGraph_membershipBounded _ _ _))
    (.ball d (.ball #0 (.ball #0
      ((boundedInternalSetProofPrefixMemGraph_membershipBounded _ _ _).imp (.rel _ _)))))

/-- Fixed output-first graph H,d,i. Unlike a successor-prefix checker,
the row at i itself is not included unless its label occurred earlier. -/
def boundedInternalSetProofPrefix : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetProofPrefixGraph #0 #1 #2

theorem boundedInternalSetProofPrefix_membershipBounded :
    IsMembershipBounded boundedInternalSetProofPrefix :=
  boundedInternalSetProofPrefixGraph_membershipBounded _ _ _

/-- Optional shared-container form, useful when checking many steps in
one finite proof. The exact graph itself needs no auxiliary witnesses. -/
def boundedInternalSetProofPrefixSupportGraph (H d i C : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  Semiformula.rel Language.Set.Rel.mem ![H,C] ⋏ boundedInternalSetProofPrefixGraph H d i

theorem boundedInternalSetProofPrefixSupportGraph_membershipBounded
    (H d i C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetProofPrefixSupportGraph H d i C) :=
  .and (.rel _ _) (boundedInternalSetProofPrefixGraph_membershipBounded _ _ _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetProofPrefixMemGraph_iff
    (y d i : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetProofPrefixMemGraph y d i) ↔
      y.valm V e ε ∈ range ((d.valm V e ε) ↾ (i.valm V e ε)) := by
  have hRaw : Semiformula.Evalm V e ε (boundedInternalSetProofPrefixMemGraph y d i) ↔
      ∃ j ∈ i.valm V e ε, ⟨j,y.valm V e ε⟩ₖ ∈ d.valm V e ε := by
    simp [boundedInternalSetProofPrefixMemGraph]
  rw [hRaw,mem_range_iff]
  simp only [kpair_mem_restrict_iff]
  exact ⟨fun ⟨j,hj,hjy⟩ ↦ ⟨j,hjy,hj⟩,fun ⟨j,hjy,hj⟩ ↦ ⟨j,hj,hjy⟩⟩

theorem eval_boundedInternalSetProofPrefixGraph_iff
    (H d i : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetProofPrefixGraph H d i) ↔
      H.valm V e ε = range ((d.valm V e ε) ↾ (i.valm V e ε)) := by
  have hRaw : Semiformula.Evalm V e ε (boundedInternalSetProofPrefixGraph H d i) ↔
      (∀ y ∈ H.valm V e ε, y ∈ range ((d.valm V e ε) ↾ (i.valm V e ε))) ∧
        (∀ p ∈ d.valm V e ε, ∀ v ∈ p, ∀ y ∈ v,
          y ∈ range ((d.valm V e ε) ↾ (i.valm V e ε)) → y ∈ H.valm V e ε) := by
    simp [boundedInternalSetProofPrefixGraph,eval_boundedInternalSetProofPrefixMemGraph_iff]
    exact fun _ ↦ Iff.rfl
  rw [hRaw]
  constructor
  · rintro ⟨hLeft,hRight⟩
    apply mem_ext_iff.mpr
    intro y
    constructor
    · exact hLeft y
    · intro hy
      obtain ⟨j,hjy⟩ := mem_range_iff.mp hy
      have hjd := (kpair_mem_restrict_iff.mp hjy).1
      obtain ⟨v,hv,hyv⟩ := mem_sUnion_iff.mp (mem_sUnion_sUnion_of_kpair_mem_right hjd)
      obtain ⟨p,hp,hvp⟩ := mem_sUnion_iff.mp hv
      exact hRight p hp v hvp y hyv hy
  · intro hEq
    rw [hEq]
    exact ⟨fun _ hy ↦ hy,fun _ _ _ _ _ _ hy ↦ hy⟩

@[simp] theorem eval_boundedInternalSetProofPrefix_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetProofPrefix ↔ e 0 = range ((e 1) ↾ (e 2)) :=
  eval_boundedInternalSetProofPrefixGraph_iff #0 #1 #2 e Empty.elim

theorem eval_boundedInternalSetProofPrefixSupportGraph_iff
    (H d i C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetProofPrefixSupportGraph H d i C) ↔
      H.valm V e ε ∈ C.valm V e ε ∧
        H.valm V e ε = range ((d.valm V e ε) ↾ (i.valm V e ε)) := by
  simp [boundedInternalSetProofPrefixSupportGraph,eval_boundedInternalSetProofPrefixGraph_iff]
  exact fun _ ↦ Iff.rfl

theorem boundedInternalSetProofPrefixSupportGraph_mono_support {H d i C E : V}
    (hCE : C ⊆ E)
    (h : V ⊧/![H,d,i,C] (boundedInternalSetProofPrefixSupportGraph #0 #1 #2 #3)) :
    V ⊧/![H,d,i,E] (boundedInternalSetProofPrefixSupportGraph #0 #1 #2 #3) := by
  have hSem := (eval_boundedInternalSetProofPrefixSupportGraph_iff #0 #1 #2 #3 _ Empty.elim).mp h
  apply (eval_boundedInternalSetProofPrefixSupportGraph_iff #0 #1 #2 #3 _ Empty.elim).mpr
  exact ⟨hCE _ hSem.1,hSem.2⟩

theorem eval_boundedInternalSetProofPrefix_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetProofPrefix ↔ V ⊧/e internalSetProofPrefix.dfn := by
  simp [internalSetProofPrefix.dfn]

instance boundedInternalSetProofPrefix.defined :
    ℒₛₑₜ-function₂[V] internalSetProofPrefix via boundedInternalSetProofPrefix :=
  ⟨eval_boundedInternalSetProofPrefix_iff⟩

theorem internalSetProofPrefix_subset_range (d i : V) : internalSetProofPrefix d i ⊆ range d := by
  intro y hy
  obtain ⟨j,hjy⟩ := mem_range_iff.mp hy
  exact mem_range_iff.mpr ⟨j,(kpair_mem_restrict_iff.mp hjy).1⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- An HF raw relation has HF strict prefix ranges at every raw index.
No natural-index, functionhood, sequent or proof-validity premise occurs. -/
theorem internalSetProofPrefix_mem_cumulativeHierarchy_omega {d : V}
    (hd : d ∈ cumulativeHierarchy (ω : V)) (i : V) :
    internalSetProofPrefix d i ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.mem_cumulativeHierarchy_of_subset
    (IsOrdinal.ω.range_mem_cumulativeHierarchy hd) (internalSetProofPrefix_subset_range d i)

/-- One explicit HF container works for all raw prefix indices at once. -/
theorem exists_hf_boundedInternalSetProofPrefixSupportGraph {d : V}
    (hd : d ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∀ i : V,
      V ⊧/![internalSetProofPrefix d i,d,i,C]
        (boundedInternalSetProofPrefixSupportGraph #0 #1 #2 #3) := by
  refine ⟨℘ (range d),isLimitOrdinal_omega.power_mem_cumulativeHierarchy
    (IsOrdinal.ω.range_mem_cumulativeHierarchy hd),?_⟩
  intro i
  apply (eval_boundedInternalSetProofPrefixSupportGraph_iff #0 #1 #2 #3 _ Empty.elim).mpr
  exact ⟨mem_power_iff.mpr (internalSetProofPrefix_subset_range d i),rfl⟩

end LO.FirstOrder.SetTheory
