module

public import Foundation.FirstOrder.SetTheory.Zorn
public import Foundation.FirstOrder.SetTheory.CardinalSubsets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The strict part of a reflexive set-coded order. -/
noncomputable def treeStrictOrder (R T : V) : V := R \ identity T

instance treeStrictOrder.definable : ℒₛₑₜ-function₂[V] treeStrictOrder := by
  unfold treeStrictOrder
  definability

/-- Strict predecessors: the point itself is not included. -/
noncomputable def treePredecessors (R T x : V) : V := initialSegment (treeStrictOrder R T) T x

instance treePredecessors.definable : ℒₛₑₜ-function₃[V] treePredecessors := by
  unfold treePredecessors
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_treePredecessors {R T x y : V} :
    y ∈ treePredecessors R T x ↔ y ∈ T ∧ ⟨y,x⟩ₖ ∈ R ∧ y ≠ x := by
  unfold treePredecessors
  rw [mem_initialSegment_iff]
  simp only [treeStrictOrder,mem_sdiff_iff,kpair_mem_identity_iff]
  constructor
  · rintro ⟨hy,hr,hn⟩
    exact ⟨hy,hr,fun he ↦ hn ⟨hy,he⟩⟩
  · rintro ⟨hy,hr,hn⟩
    exact ⟨hy,hr,fun hh ↦ hn hh.2⟩

/-- The induced strict order on a predecessor set. -/
noncomputable def treePredecessorOrder (R T x : V) : V :=
  treeStrictOrder R T ∩ (treePredecessors R T x ×ˢ treePredecessors R T x)

instance treePredecessorOrder.definable : ℒₛₑₜ-function₃[V] treePredecessorOrder := by
  unfold treePredecessorOrder
  definability

/-- A tree is a reflexive partial order whose strict predecessor sets are
well-ordered by the induced strict order. No root is required here. -/
def IsSetTree (R T : V) : Prop :=
  IsPartialOrderOn R T ∧ ∀ x ∈ T,
    IsWellOrderOn (treePredecessorOrder R T x) (treePredecessors R T x)

instance IsSetTree.definable : ℒₛₑₜ-relation[V] IsSetTree := by
  letI : ℒₛₑₜ-relation[V] IsWellOrderOn := by
    unfold IsWellOrderOn IsStrictLinearOrderOn IsLeastOf
    definability
  unfold IsSetTree
  definability

/-- Predecessor order type, with the existing totalized order-type convention
off the class of trees. -/
noncomputable def treeNodeHeight (R T x : V) : V :=
  Ordinal.wellOrderTypeValTotal (treePredecessorOrder R T x) (treePredecessors R T x)

instance treeNodeHeight.definable : ℒₛₑₜ-function₃[V] treeNodeHeight := by
  unfold treeNodeHeight
  definability

theorem IsSetTree.nodeHeight_spec {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsOrdinal (treeNodeHeight R T x) ∧ ∃ f,
      IsOrderIso (IsOrdinal.memRelOn (treeNodeHeight R T x)) (treeNodeHeight R T x)
        (treePredecessorOrder R T x) (treePredecessors R T x) f := by
  simpa only [treeNodeHeight,Ordinal.wellOrderTypeValTotal_of_wellOrderOn (h.2 x hx)] using
    Ordinal.wellOrderTypeVal_spec _ _ (h.2 x hx)

noncomputable def treeLevel (R T α : V) : V := {x ∈ T ; treeNodeHeight R T x = α}

@[simp] lemma mem_treeLevel {R T α x : V} :
    x ∈ treeLevel R T α ↔ x ∈ T ∧ treeNodeHeight R T x = α := mem_sep_iff

instance treeLevel.definable : ℒₛₑₜ-function₃[V] treeLevel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun L R T α ↦ ∀ x,
    x ∈ L ↔ x ∈ T ∧ treeNodeHeight R T x = α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeLevel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff,mem_treeLevel]

noncomputable def treeHeightSpectrum (R T : V) : V :=
  repl T (fun x α ↦ α = treeNodeHeight R T x) (by definability)
    (fun x ↦ ⟨treeNodeHeight R T x,rfl,fun _ h ↦ h⟩)

@[simp] lemma mem_treeHeightSpectrum {R T α : V} :
    α ∈ treeHeightSpectrum R T ↔ ∃ x ∈ T, α = treeNodeHeight R T x := by
  simp only [treeHeightSpectrum,mem_repl_iff]

instance treeHeightSpectrum.definable : ℒₛₑₜ-function₂[V] treeHeightSpectrum := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H R T ↦ ∀ α,
    α ∈ H ↔ ∃ x ∈ T, α = treeNodeHeight R T x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeHeightSpectrum (v 1) (v 2) ↔ _
  simp only [mem_ext_iff,mem_treeHeightSpectrum]

/-- Supremum of the predecessor order types, as used in the Suslin condition.
For trees with a last level this differs from the usual successor-sup height. -/
noncomputable def treePredecessorHeightSup (R T : V) : V := ⋃ˢ treeHeightSpectrum R T

instance treePredecessorHeightSup.definable : ℒₛₑₜ-function₂[V] treePredecessorHeightSup := by
  unfold treePredecessorHeightSup
  definability

theorem IsSetTree.predecessorHeightSup_isOrdinal {R T : V} (h : IsSetTree R T) :
    IsOrdinal (treePredecessorHeightSup R T) := by
  apply IsOrdinal.sUnion
  intro α hα
  obtain ⟨x,hx,rfl⟩ := mem_treeHeightSpectrum.mp hα
  exact (h.nodeHeight_spec hx).1

def IsTreeAntichain (R T A : V) : Prop :=
  A ⊆ T ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟨x,y⟩ₖ ∉ R ∧ ⟨y,x⟩ₖ ∉ R

instance IsTreeAntichain.definable : ℒₛₑₜ-relation₃[V] IsTreeAntichain := by
  unfold IsTreeAntichain
  definability

/-- A Suslin tree has predecessor heights cofinal in ω₁ and only countable
chains and antichains. Countable means admitting an injection into ω. -/
def IsSuslinTree (R T : V) : Prop :=
  IsSetTree R T ∧ treePredecessorHeightSup R T = hartogs (ω : V) ∧
    (∀ C, IsChainOn R T C → C ≤# (ω : V)) ∧
    ∀ A, IsTreeAntichain R T A → A ≤# (ω : V)

instance IsSuslinTree.definable : ℒₛₑₜ-relation[V] IsSuslinTree := by
  unfold IsSuslinTree
  definability

def IsImmediateTreeSuccessor (R T x y : V) : Prop :=
  x ∈ T ∧ y ∈ T ∧ x ∈ treePredecessors R T y ∧
    ¬ ∃ z ∈ T, x ∈ treePredecessors R T z ∧ z ∈ treePredecessors R T y

instance IsImmediateTreeSuccessor.definable : ℒₛₑₜ-relation₄[V] IsImmediateTreeSuccessor := by
  unfold IsImmediateTreeSuccessor
  definability

noncomputable def treeImmediateSuccessors (R T x : V) : V :=
  {y ∈ T ; IsImmediateTreeSuccessor R T x y}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_treeImmediateSuccessors {R T x y : V} :
    y ∈ treeImmediateSuccessors R T x ↔ y ∈ T ∧ IsImmediateTreeSuccessor R T x y := mem_sep_iff

instance treeImmediateSuccessors.definable : ℒₛₑₜ-function₃[V] treeImmediateSuccessors := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S R T x ↦ ∀ y,
    y ∈ S ↔ y ∈ T ∧ IsImmediateTreeSuccessor R T x y) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeImmediateSuccessors (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff,mem_treeImmediateSuccessors]

def HasUniqueTreeRoot (R T : V) : Prop :=
  ∃ r ∈ T, treePredecessors R T r = ∅ ∧
    ∀ s ∈ T, treePredecessors R T s = ∅ → s = r

instance HasUniqueTreeRoot.definable : ℒₛₑₜ-relation[V] HasUniqueTreeRoot := by
  unfold HasUniqueTreeRoot; definability

def HasCountableTreeLevels (R T : V) : Prop := ∀ α, treeLevel R T α ≤# (ω : V)

instance HasCountableTreeLevels.definable : ℒₛₑₜ-relation[V] HasCountableTreeLevels := by
  unfold HasCountableTreeLevels; definability

def HasInfiniteTreeSplitting (R T : V) : Prop :=
  ∀ x ∈ T, ¬ IsMaximalOn R T x → (ω : V) ≤# treeImmediateSuccessors R T x

instance HasInfiniteTreeSplitting.definable : ℒₛₑₜ-relation[V] HasInfiniteTreeSplitting := by
  unfold HasInfiniteTreeSplitting; definability

def HasTreeLevelExtensions (R T : V) : Prop :=
  ∀ x ∈ T, ∀ α ∈ treeHeightSpectrum R T, treeNodeHeight R T x ∈ α →
    ∃ y ∈ treeLevel R T α, x ∈ treePredecessors R T y

instance HasTreeLevelExtensions.definable : ℒₛₑₜ-relation[V] HasTreeLevelExtensions := by
  unfold HasTreeLevelExtensions; definability

def HasTreeLimitSeparation (R T : V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, IsLimitOrdinal (treeNodeHeight R T x) →
    treePredecessors R T x = treePredecessors R T y → x = y

instance HasTreeLimitSeparation.definable : ℒₛₑₜ-relation[V] HasTreeLimitSeparation := by
  unfold HasTreeLimitSeparation; definability

/-- Normality in the infinitely splitting convention requested here. The
extension clause quantifies over higher levels that actually occur. -/
def IsNormalTree (R T : V) : Prop :=
  IsSetTree R T ∧ HasUniqueTreeRoot R T ∧ HasCountableTreeLevels R T ∧
    HasInfiniteTreeSplitting R T ∧ HasTreeLevelExtensions R T ∧ HasTreeLimitSeparation R T

instance IsNormalTree.definable : ℒₛₑₜ-relation[V] IsNormalTree := by
  unfold IsNormalTree
  definability

theorem IsSuslinTree.isSetTree {R T : V} (h : IsSuslinTree R T) : IsSetTree R T := h.1

theorem IsNormalTree.isSetTree {R T : V} (h : IsNormalTree R T) : IsSetTree R T := h.1

theorem IsSuslinTree.chain_countable {R T C : V} (h : IsSuslinTree R T)
    (hC : IsChainOn R T C) : C ≤# (ω : V) := h.2.2.1 C hC

theorem IsSuslinTree.antichain_countable {R T A : V} (h : IsSuslinTree R T)
    (hA : IsTreeAntichain R T A) : A ≤# (ω : V) := h.2.2.2 A hA

theorem IsNormalTree.countable_level {R T : V} (h : IsNormalTree R T) (α : V) :
    treeLevel R T α ≤# (ω : V) := h.2.2.1 α

theorem IsNormalTree.infinite_immediate_successors {R T x : V} (h : IsNormalTree R T)
    (hx : x ∈ T) (hn : ¬ IsMaximalOn R T x) :
    (ω : V) ≤# treeImmediateSuccessors R T x := h.2.2.2.1 x hx hn

theorem IsNormalTree.extend_to_level {R T x α : V} (h : IsNormalTree R T)
    (hx : x ∈ T) (hα : α ∈ treeHeightSpectrum R T) (hlt : treeNodeHeight R T x ∈ α) :
    ∃ y ∈ treeLevel R T α, x ∈ treePredecessors R T y := h.2.2.2.2.1 x hx α hα hlt

theorem IsNormalTree.limit_separation {R T x y : V} (h : IsNormalTree R T)
    (hx : x ∈ T) (hy : y ∈ T) (hl : IsLimitOrdinal (treeNodeHeight R T x))
    (he : treePredecessors R T x = treePredecessors R T y) : x = y :=
  h.2.2.2.2.2 x hx y hy hl he

end LO.FirstOrder.SetTheory
