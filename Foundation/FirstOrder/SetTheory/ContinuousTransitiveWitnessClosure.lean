module

public import Foundation.FirstOrder.SetTheory.FiniteAssignmentCapture
public import Foundation.FirstOrder.SetTheory.OmegaClassIteration
public import Foundation.FirstOrder.SetTheory.Collection
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction
public import Foundation.FirstOrder.SetTheory.MembershipInduction
public import Foundation.FirstOrder.SetTheory.WitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- An ordinal-indexed continuous increasing chain of transitive sets.
No successor power-set bound is needed for witness closure. -/
structure IsContinuousTransitiveChain (F : V → V) : Prop where
  transitive : ∀ α, IsOrdinal α → IsTransitive (F α)
  mono : ∀ α β, IsOrdinal α → IsOrdinal β → α ⊆ β → F α ⊆ F β
  mem_limit : ∀ δ, IsLimitOrdinal δ → ∀ x,
    x ∈ F δ ↔ ∃ α ∈ δ, x ∈ F α

/-- The definable class union of the stages, not a purported set of all stages. -/
def ordinalChainUnion (F : V → V) (x : V) : Prop :=
  ∃ α, IsOrdinal α ∧ x ∈ F α

instance ordinalChainUnion.definable (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-predicate[V] (ordinalChainUnion F) := by
  letI := hF
  unfold ordinalChainUnion
  definability

theorem IsContinuousTransitiveChain.transitive_union {F : V → V}
    (hF : IsContinuousTransitiveChain F) : IsTransitiveClass (ordinalChainUnion F) := by
  rintro x ⟨α, hα, hx⟩ y hy
  exact ⟨α, hα, (hF.transitive α hα).transitive x hx y hy⟩

theorem IsContinuousTransitiveChain.subset_union {F : V → V}
    (_hF : IsContinuousTransitiveChain F) {α : V} (hα : IsOrdinal α) :
    ∀ x ∈ F α, ordinalChainUnion F x := fun _ hx ↦ ⟨α, hα, hx⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- A set of members of the class union is uniformly bounded in a stage.
Replacement collects uniquely least stage indices; no witnesses are chosen. -/
theorem IsContinuousTransitiveChain.exists_stage_of_subset_union {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F) {X : V}
    (hX : ∀ x ∈ X, ordinalChainUnion F x) :
    ∃ α, IsOrdinal α ∧ X ⊆ F α := by
  letI := hDef
  let P : V → V → Prop := fun x α ↦ IsOrdinal α ∧ x ∈ F α ∧
    ∀ β, IsOrdinal β → x ∈ F β → α ⊆ β
  have hP : ℒₛₑₜ-relation[V] P := by unfold P; definability
  have hu : ∀ x ∈ X, ∃! α, P x α := by
    intro x hx
    obtain ⟨α, hα, hxa, hLeast⟩ := exists_least_ordinal_of_exists
      (fun α ↦ x ∈ F α) (by definability) (hX x hx)
    refine ⟨α, ⟨hα, hxa, hLeast⟩, ?_⟩
    intro β hβ
    exact subset_antisymm (hβ.2.2 α hα hxa) (hLeast β hβ.1 hβ.2.1)
  obtain ⟨B, hB⟩ := replacement_exists_on X P hP hu
  have hOrd : IsOrdinal (⋃ˢ B) := IsOrdinal.sUnion (fun α hα ↦ by
    obtain ⟨x, _, hx⟩ := (hB α).mp hα
    exact hx.1)
  refine ⟨⋃ˢ B, hOrd, ?_⟩
  intro x hx
  obtain ⟨α, hα, _⟩ := hu x hx
  exact hF.mono α (⋃ˢ B) hα.1 hOrd
    (subset_sUnion_of_mem ((hB α).mpr ⟨x, hx, hα⟩)) x hα.2.1

/-- Every internally finite subset of a limit stage lies in one earlier stage. -/
theorem IsContinuousTransitiveChain.captures_finite {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    {δ s : V} (hδ : IsLimitOrdinal δ) (hs : IsFinite s) (hsδ : s ⊆ F δ) :
    ∃ α ∈ δ, s ⊆ F α := by
  letI := hDef
  have h := finiteSet_induction (P := fun s ↦ s ⊆ F δ → ∃ α ∈ δ, s ⊆ F α)
    (by definability) (by
      intro _
      have hz : (0 : V) ∈ δ := by
        letI := hδ.1
        simpa only [zero_def] using IsOrdinal.empty_mem_iff_nonempty.mpr
          (ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using hδ.2.1))
      exact ⟨0, hz, empty_subset _⟩) (by
      intro x s ih hSub
      obtain ⟨α, hα, hsα⟩ := ih (fun y hy ↦ hSub y (mem_insert.mpr (Or.inr hy)))
      obtain ⟨β, hβ, hxβ⟩ := (hF.mem_limit δ hδ x).mp
        (hSub x (mem_insert.mpr (Or.inl rfl)))
      letI := hδ.1.of_mem hα
      letI := hδ.1.of_mem hβ
      rcases IsOrdinal.subset_or_supset (α := α) (β := β) with hab | hba
      · refine ⟨β, hβ, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with he | hy
        · exact he.symm ▸ hxβ
        · exact hF.mono α β inferInstance inferInstance hab y (hsα y hy)
      · refine ⟨α, hα, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with he | hy
        · exact he.symm ▸ hF.mono β α inferInstance inferInstance hba x hxβ
        · exact hsα y hy) hs
  exact h hsδ

/-- Native finite tuples are captured by an earlier stage even when their
function graphs need not themselves be members of the chain union. -/
theorem IsContinuousTransitiveChain.captures_assignment {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    {δ t : V} (hδ : IsLimitOrdinal δ) (ht : t ∈ internalFiniteAssignments (F δ)) :
    ∃ α ∈ δ, t ∈ internalFiniteAssignments (F α) := by
  have hv := mem_internalFiniteAssignments_iff.mp ht
  obtain ⟨α, hα, hRange⟩ := hF.captures_finite hDef hδ hv.finite_range
    (range_subset_of_mem_function hv.2)
  letI := hv.isFunction
  exact ⟨α, hα, mem_internalFiniteAssignments_iff.mpr
    ⟨hv.1, mem_function_of_mem_function_of_subset (IsFunction.mem_function t) hRange⟩⟩

/-- The cumulative hierarchy is a particular continuous transitive chain. -/
theorem cumulativeHierarchy_isContinuousTransitiveChain :
    IsContinuousTransitiveChain (cumulativeHierarchy : V → V) :=
  ⟨fun _ hα ↦ cumulativeHierarchy_isTransitive hα,
    fun _ _ hα hβ h ↦ cumulativeHierarchy_mono hα hβ h,
    fun _ hδ _ ↦ mem_cumulativeHierarchy_limit hδ⟩

/-- One later stage collects the relative-class witnesses for every rule
tag and every native finite tuple from a given stage. Tags need not
belong to any stage. -/
theorem IsContinuousTransitiveChain.exists_witness_stage {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I : V)
    {α : V} (hα : IsOrdinal α) :
    ∃ β, IsOrdinal β ∧ α ∈ β ∧
      ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments (F α),
        (∃ w, ordinalChainUnion F w ∧ R i t w) →
          ∃ w ∈ F β, R i t w := by
  letI := hDef
  letI := hR
  let Q : V → V → Prop := fun q w ↦
    ordinalChainUnion F w ∧ R (kpair.π₁ q) (kpair.π₂ q) w
  have hQ : ℒₛₑₜ-relation[V] Q := by unfold Q; definability
  obtain ⟨C, hC⟩ := collection_of_definable Q hQ (I ×ˢ internalFiniteAssignments (F α))
  let D : V := {w ∈ C; ordinalChainUnion F w}
  obtain ⟨ξ, hξ, hD⟩ := hF.exists_stage_of_subset_union hDef
    (X := D) (fun _ hw ↦ (mem_sep_iff.mp hw).2)
  let β := succ (ordinalMax α ξ)
  have hMax : IsOrdinal (ordinalMax α ξ) := ordinalMax_isOrdinal hα hξ
  have hβ : IsOrdinal β := hMax.succ
  have hαβ : α ∈ β := by
    letI := hα
    letI := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_left α ξ))
  have hξβ : ξ ∈ β := by
    letI := hξ
    letI := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right α ξ))
  refine ⟨β, hβ, hαβ, ?_⟩
  intro i hi t ht hEx
  have hExQ : ∃ w, Q ⟨i, t⟩ₖ w := by
    simpa only [Q, kpair.π₁_kpair, kpair.π₂_kpair] using hEx
  obtain ⟨w, hw, hwQ⟩ := hC ⟨i, t⟩ₖ (kpair_mem_iff.mpr ⟨hi, ht⟩) hExQ
  have hwU : ordinalChainUnion F w := hwQ.1
  have hwR : R i t w := by
    simpa only [Q, kpair.π₁_kpair, kpair.π₂_kpair] using hwQ.2
  exact ⟨w, hF.mono ξ β hξ hβ (hβ.transitive ξ hξβ) w
    (hD w (mem_sep_iff.mpr ⟨hw, hwU⟩)), hwR⟩

/-- A definable ordinal step with a later output has arbitrarily late
limit bounds closed under all its iterates. This uses the whole native
omega and does not require countable choice. -/
private theorem exists_limit_of_ordinal_step (g : V → V)
    (hg : ℒₛₑₜ-function₁[V] g)
    (hStep : ∀ α, IsOrdinal α → IsOrdinal (g α) ∧ α ∈ g α)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ α ∈ δ, ∃ ξ ∈ δ, α ⊆ ξ ∧ g ξ ∈ δ := by
  letI := hg
  obtain ⟨f, hf, hDom, hZero, hNext⟩ := exists_omega_class_iteration g hg β
  letI := hf
  have hff : f ∈ (range f) ^ (ω : V) := by
    rw [← hDom]
    exact IsFunction.mem_function f
  have hOrd : ∀ n ∈ (ω : V), IsOrdinal (f ‘ n) := by
    apply naturalNumber_induction (P := fun n ↦ IsOrdinal (f ‘ n)) (by definability)
    · exact hZero.symm ▸ hβ
    · intro n hn ih
      rw [hNext n hn]
      exact (hStep _ ih).1
  have hInc n (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) := by
    rw [hNext n hn]
    exact (hStep _ (hOrd n hn)).2
  let δ := ⋃ˢ range f
  have hRangeOrd : ∀ ξ ∈ range f, IsOrdinal ξ := by
    intro ξ hξ
    obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
    have hn := (mem_of_mem_functions hff hnξ).1
    exact (value_eq_of_kpair_mem hff hnξ) ▸ hOrd n hn
  have hδOrd : IsOrdinal δ := IsOrdinal.sUnion hRangeOrd
  have hMem n (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hff (ω_succ_closed hn), hInc n hn⟩
  have hδLim : IsLimitOrdinal δ := by
    refine ⟨hδOrd, ?_, ?_⟩
    · intro hδ
      have hz := hMem 0 zero_mem_ω
      rw [hδ] at hz
      exact not_mem_empty (by simpa only [zero_def] using hz)
    · rintro ⟨γ, he⟩
      have hγ : γ ∈ δ := he.symm ▸ mem_succ_self γ
      obtain ⟨ξ, hξ, hγξ⟩ := mem_sUnion_iff.mp hγ
      obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
      have hn := (mem_of_mem_functions hff hnξ).1
      have hξδ : ξ ∈ δ := (value_eq_of_kpair_mem hff hnξ) ▸ hMem n hn
      have hγOrd := hδOrd.of_mem hγ
      rw [he] at hξδ
      rcases mem_succ_iff.mp hξδ with hEq | hξγ
      · exact mem_irrefl γ (hEq ▸ hγξ)
      · exact mem_irrefl γ (hγOrd.transitive ξ hξγ γ hγξ)
  refine ⟨δ, hδLim, hZero ▸ hMem 0 zero_mem_ω, ?_⟩
  intro α hα
  obtain ⟨ξ, hξ, hαξ⟩ := mem_sUnion_iff.mp hα
  obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
  have hn := (mem_of_mem_functions hff hnξ).1
  have hEq := value_eq_of_kpair_mem hff hnξ
  refine ⟨ξ, hEq ▸ hMem n hn, (hRangeOrd ξ hξ).transitive α hαξ, ?_⟩
  rw [← hEq, ← hNext n hn]
  exact hMem (succ n) (ω_succ_closed hn)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem exists_definable_ordinal_choice (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hOrd : ∀ α ζ, P α ζ → IsOrdinal ζ)
    (hEx : ∀ α, IsOrdinal α → ∃ ζ, P α ζ) :
    ∃ g : V → V, (ℒₛₑₜ-function₁[V] g) ∧ ∀ α, IsOrdinal α → P α (g α) := by
  classical
  letI := hP
  let L : V → V → Prop := fun α ζ ↦
    (IsOrdinal α ∧ P α ζ ∧ ∀ η, P α η → ζ ⊆ η) ∨
      (¬ IsOrdinal α ∧ ζ = (0 : V))
  have hL : ℒₛₑₜ-relation[V] L := by unfold L; definability
  have hu : ∀ α, ∃! ζ, L α ζ := by
    intro α
    by_cases hα : IsOrdinal α
    · obtain ⟨ζ, hp⟩ := hEx α hα
      obtain ⟨ζ, _hζ, hp, hLeast⟩ := exists_least_ordinal_of_exists
        (fun ζ ↦ P α ζ) (by definability) ⟨ζ, hOrd α ζ hp, hp⟩
      refine ⟨ζ, Or.inl ⟨hα, hp, fun η hη ↦ hLeast η (hOrd α η hη) hη⟩, ?_⟩
      intro η hη
      rcases hη with ⟨_, hpη, hηLeast⟩ | ⟨hn, _⟩
      · exact subset_antisymm (hηLeast ζ hp) (hLeast η (hOrd α η hpη) hpη)
      · exact (hn hα).elim
    · exact ⟨0, Or.inr ⟨hα, rfl⟩, fun η hη ↦ by
        rcases hη with ⟨h, _⟩ | ⟨_, he⟩
        · exact (hα h).elim
        · exact he⟩
  let g : V → V := fun α ↦ Classical.choose (hu α)
  have hg α : L α (g α) := (Classical.choose_spec (hu α)).1
  have hgDef : ℒₛₑₜ-function₁[V] g := by
    have hd : ℒₛₑₜ-relation[V] (fun ζ α ↦ L α ζ) := by letI := hL; definability
    apply hd.of_iff
    intro v
    exact ⟨fun he ↦ he.symm ▸ hg (v 1),
      fun h ↦ (Classical.choose_spec (hu (v 1))).2 (v 0) h⟩
  refine ⟨g, hgDef, ?_⟩
  intro α hα
  rcases hg α with ⟨_, hp, _⟩ | ⟨hn, _⟩
  · exact hp
  · exact (hn hα).elim

/-- A continuous transitive chain has arbitrarily late limit stages
closed under all witnesses that exist in its class union. The seed only
needs to be bounded in one stage, not to belong to that stage. -/
theorem IsContinuousTransitiveChain.exists_family_witness_closed_limit
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I : V) {X β : V}
    (hβ : IsOrdinal β) (hX : X ⊆ F β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      IsFamilyWitnessClosed (fun i t w ↦ ordinalChainUnion F w ∧ R i t w) I (F δ) := by
  letI := hDef
  letI := hR
  let P : V → V → Prop := fun α ζ ↦ IsOrdinal ζ ∧ α ∈ ζ ∧
    ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments (F α),
      (∃ w, ordinalChainUnion F w ∧ R i t w) → ∃ w ∈ F ζ, R i t w
  have hP : ℒₛₑₜ-relation[V] P := by unfold P; definability
  obtain ⟨g, hgDef, hgP⟩ := exists_definable_ordinal_choice P hP
    (fun _ _ hp ↦ hp.1) (fun α hα ↦ hF.exists_witness_stage hDef R hR I hα)
  obtain ⟨δ, hδ, hβδ, hClosed⟩ := exists_limit_of_ordinal_step g hgDef
    (fun α hα ↦ ⟨(hgP α hα).1, (hgP α hα).2.1⟩) hβ
  refine ⟨δ, hδ, hβδ, subset_trans hX
    (hF.mono β δ hβ hδ.1 (hδ.1.transitive β hβδ)), ?_⟩
  intro i hi t ht hEx
  obtain ⟨α, hα, htα⟩ := hF.captures_assignment hDef hδ ht
  obtain ⟨ξ, hξ, hαξ, hgξ⟩ := hClosed α hα
  have htξ := internalFiniteAssignments_mono
    (hF.mono α ξ (hδ.1.of_mem hα) (hδ.1.of_mem hξ) hαξ) t htα
  obtain ⟨w, hw, hwR⟩ := (hgP ξ (hδ.1.of_mem hξ)).2.2 i hi t htξ hEx
  have hwδ := hF.mono (g ξ) δ (hgP ξ (hδ.1.of_mem hξ)).1 hδ.1
    (hδ.1.transitive _ hgξ) w hw
  exact ⟨w, hwδ, hF.subset_union hδ.1 w hwδ, hwR⟩

/-- Memberwise containment in the class union suffices for the seed.
Collection uniformly bounds it before the closure iteration starts. -/
theorem IsContinuousTransitiveChain.exists_family_witness_closed_limit_of_subset_union
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, ordinalChainUnion F x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      IsFamilyWitnessClosed (fun i t w ↦ ordinalChainUnion F w ∧ R i t w) I (F δ) := by
  obtain ⟨ξ, hξ, hXξ⟩ := hF.exists_stage_of_subset_union hDef hX
  let α := succ (ordinalMax β ξ)
  have hMax : IsOrdinal (ordinalMax β ξ) := ordinalMax_isOrdinal hβ hξ
  have hα : IsOrdinal α := hMax.succ
  have hβα : β ∈ α := by
    letI := hβ
    letI := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_left β ξ))
  have hξα : ξ ∈ α := by
    letI := hξ
    letI := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right β ξ))
  obtain ⟨δ, hδ, hαδ, hXδ, hClosed⟩ := hF.exists_family_witness_closed_limit
    hDef R hR I hα (subset_trans hXξ
      (hF.mono ξ α hξ hα (hα.transitive _ hξα)))
  exact ⟨δ, hδ, hδ.1.transitive _ hαδ _ hβα, hXδ, hClosed⟩

/-- Arbitrarily late limit hierarchy stages closed under an arbitrary
set-indexed family of definable witness relations, with no choice axiom. -/
theorem exists_cumulativeHierarchy_family_witness_closed_limit
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      IsFamilyWitnessClosed R I (cumulativeHierarchy δ) := by
  have hUnion (x : V) : ordinalChainUnion cumulativeHierarchy x :=
    exists_mem_cumulativeHierarchy x
  have hChain := cumulativeHierarchy_isContinuousTransitiveChain (V := V)
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ :=
    hChain.exists_family_witness_closed_limit_of_subset_union
      cumulativeHierarchy.definable R hR I X hβ (fun x _ ↦ hUnion x)
  refine ⟨δ, hδ, hβδ, hXδ, ?_⟩
  intro i hi t ht hEx
  have hEx' : ∃ w, ordinalChainUnion cumulativeHierarchy w ∧ R i t w := by
    obtain ⟨w, hw⟩ := hEx
    exact ⟨w, hUnion w, hw⟩
  obtain ⟨w, hw, _, hwR⟩ := hClosed i hi t ht hEx'
  exact ⟨w, hw, hwR⟩

theorem exists_transitive_family_witness_closed_hull
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ IsFamilyWitnessClosed R I H := by
  obtain ⟨δ, hδ, _, hX, hClosed⟩ :=
    exists_cumulativeHierarchy_family_witness_closed_limit R hR I X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ, hX, cumulativeHierarchy_isTransitive hδ.1, hClosed⟩

theorem exists_cumulativeHierarchy_witness_closed_limit
    (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      IsWitnessClosed R (cumulativeHierarchy δ) := by
  letI := hR
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ :=
    exists_cumulativeHierarchy_family_witness_closed_limit
      (fun _ t w ↦ R t w) (by definability) {(∅ : V)} X hβ
  exact ⟨δ, hδ, hβδ, hXδ, fun t ht hEx ↦ hClosed ∅ (by simp) t ht hEx⟩

theorem exists_transitive_witness_closed_hull
    (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ IsWitnessClosed R H := by
  obtain ⟨δ, hδ, _, hX, hClosed⟩ :=
    exists_cumulativeHierarchy_witness_closed_limit R hR X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ, hX, cumulativeHierarchy_isTransitive hδ.1, hClosed⟩

end LO.FirstOrder.SetTheory
