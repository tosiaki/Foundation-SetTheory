module

public import Foundation.FirstOrder.SetTheory.PartitionCoding
public import Foundation.FirstOrder.SetTheory.PartitionThinning

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Choose the member with least ordinal code. CH supplies the code;
this does not use an object-level choice axiom. -/
noncomputable def leastCodedSubset (e D : V) : V := (inverse e) ‘ (⋂ˢ (image e D))

instance leastCodedSubset.definable : ℒₛₑₜ-function₂[V] leastCodedSubset := by
  unfold leastCodedSubset
  definability

lemma leastCodedSubset_mem {e D : V} (he : Bijective e (℘ (ω : V)) (hartogs (ω : V)))
    (hD : D ⊆ ℘ (ω : V)) (hNe : IsNonempty D) : leastCodedSubset e D ∈ D := by
  have hImageNe : IsNonempty (image e D) := by
    obtain ⟨A, hA⟩ := hNe
    obtain ⟨a, _, hAa⟩ := exists_of_mem_function he.mem_function A (hD A hA)
    exact ⟨a, mem_image_iff.mpr ⟨A, hA, hAa⟩⟩
  letI := hImageNe
  have hMin : ⋂ˢ (image e D) ∈ image e D := IsOrdinal.sInter_mem
    (fun a ha ↦ (hartogs_isOrdinal (ω : V)).of_mem (image_subset_of_mem_function he.mem_function a ha))
  obtain ⟨A, hA, hAa⟩ := mem_image_iff.mp hMin
  have hv : leastCodedSubset e D = A :=
    value_eq_of_kpair_mem he.symm.mem_function (kpair_mem_inverse_iff.mpr hAa)
  exact hv.symm ▸ hA

noncomputable def ramseyStageCandidates (H A P : V) : V :=
  {B ∈ ℘ (ω : V) ; ¬ IsFinite B ∧ (∀ C ∈ H, AlmostSubset B C) ∧
    (B ⊆ A ∨ B ⊆ ω \ A) ∧
    (IsPartitionOn P ω → (∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_ramseyStageCandidates {H A P B : V} : B ∈ ramseyStageCandidates H A P ↔
    B ⊆ (ω : V) ∧ ¬ IsFinite B ∧ (∀ C ∈ H, AlmostSubset B C) ∧
    (B ⊆ A ∨ B ⊆ ω \ A) ∧
    (IsPartitionOn P ω → (∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P) := by
  simp only [ramseyStageCandidates, mem_sep_iff, mem_power_iff]

instance ramseyStageCandidates.definable : ℒₛₑₜ-function₃[V] ramseyStageCandidates := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D H A P ↦ ∀ B, B ∈ D ↔ B ⊆ (ω : V) ∧ ¬ IsFinite B ∧
      (∀ C ∈ H, AlmostSubset B C) ∧ (B ⊆ A ∨ B ⊆ ω \ A) ∧
      (IsPartitionOn P ω → (∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ramseyStageCandidates (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_ramseyStageCandidates]

lemma ramseyStageCandidates_nonempty {H A P : V} (hCount : H ≤# (ω : V))
    (hHω : ∀ B ∈ H, B ⊆ (ω : V)) (hInf : ∀ B ∈ H, ¬ IsFinite B)
    (hDir : ∀ B ∈ H, ∀ C ∈ H, ∃ D ∈ H, AlmostSubset D B ∧ AlmostSubset D C) :
    IsNonempty (ramseyStageCandidates H A P) := by
  have hPseudo : ∃ B : V, B ⊆ (ω : V) ∧ ¬ IsFinite B ∧ ∀ C ∈ H, AlmostSubset B C := by
    rcases eq_empty_or_isNonempty H with he | hNe
    · exact ⟨ω, subset_refl _, fun h ↦ h.not_cardLE_of_omega_subset (subset_refl _) (CardLE.refl _),
        by simp [he]⟩
    · exact exists_pseudointersection_of_almostDirected hNe hCount hHω hInf hDir
  obtain ⟨B, hBω, hBInf, hBH⟩ := hPseudo
  have hDecide : ∃ C : V, C ⊆ B ∧ ¬ IsFinite C ∧ (C ⊆ A ∨ C ⊆ ω \ A) := by
    by_cases h : IsFinite (B ∩ A)
    · have hDiff : ¬ IsFinite (B \ A) := by
        intro hd
        apply hBInf (IsFinite.of_subset (Y := (B ∩ A) ∪ (B \ A)) ?_ (h.union hd))
        intro x hx
        by_cases hxA : x ∈ A
        · exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hx, hxA⟩))
        · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hx, hxA⟩))
      exact ⟨B \ A, fun x hx ↦ (mem_sdiff_iff.mp hx).1, hDiff, Or.inr (by
        intro x hx
        obtain ⟨hxB, hxA⟩ := mem_sdiff_iff.mp hx
        exact mem_sdiff_iff.mpr ⟨hBω x hxB, hxA⟩)⟩
    · exact ⟨B ∩ A, fun x hx ↦ (mem_inter_iff.mp hx).1, h,
        Or.inl (fun x hx ↦ (mem_inter_iff.mp hx).2)⟩
  obtain ⟨C, hCB, hCInf, hCDec⟩ := hDecide
  have hCω := subset_trans hCB hBω
  have hThin : ∃ D : V, D ⊆ C ∧ ¬ IsFinite D ∧
      (IsPartitionOn P ω → (∃ E ∈ P, D ⊆ E) ∨ IsPartialSelector D P) := by
    by_cases hP : IsPartitionOn P ω
    · obtain ⟨D, hDC, hDInf, hD⟩ := exists_infinite_partition_thinning hP hCω hCInf
      exact ⟨D, hDC, hDInf, fun _ ↦ hD⟩
    · exact ⟨C, subset_refl _, hCInf, fun h ↦ (hP h).elim⟩
  obtain ⟨D, hDC, hDInf, hDP⟩ := hThin
  exact ⟨D, mem_ramseyStageCandidates.mpr ⟨subset_trans hDC hCω, hDInf,
    fun E hE ↦ (AlmostSubset.of_subset (subset_trans hDC hCB)).trans (hBH E hE),
    hCDec.elim (fun h ↦ Or.inl (subset_trans hDC h)) (fun h ↦ Or.inr (subset_trans hDC h)), hDP⟩⟩

/-- At each stage we decide one subset and handle one partition. A
partition code unused at that stage imposes no partition requirement. -/
noncomputable def ramseyRecursionStep (e q r : V) : V :=
  leastCodedSubset e (ramseyStageCandidates (range r)
    ((inverse e) ‘ (domain r)) ((inverse q) ‘ (domain r)))

instance ramseyRecursionStep.definable : ℒₛₑₜ-function₃[V] ramseyRecursionStep := by
  unfold ramseyRecursionStep
  definability

def IsRamseyStage (e q α B : V) : Prop :=
  B ⊆ (ω : V) ∧ ¬ IsFinite B ∧
    (B ⊆ (inverse e) ‘ α ∨ B ⊆ ω \ ((inverse e) ‘ α)) ∧
    (IsPartitionOn ((inverse q) ‘ α) ω →
      (∃ C ∈ (inverse q) ‘ α, B ⊆ C) ∨ IsPartialSelector B ((inverse q) ‘ α))

instance IsRamseyStage.definable : ℒₛₑₜ-relation₄[V] IsRamseyStage := by
  unfold IsRamseyStage
  definability

/-- The complete internal ω₁ recursion. Limit stages use the countable
pseudointersection lemma; all selections use the one CH well-ordering. -/
theorem exists_ramseyUltrafilter_of_codes {e q : V}
    (he : Bijective e (℘ (ω : V)) (hartogs (ω : V)))
    (hq : q ∈ (hartogs (ω : V)) ^ (partitionsOn (ω : V))) (hqInj : Injective q) :
    ∃ U : V, IsRamseyUltrafilter U := by
  let θ : V := hartogs ω
  have hθ : IsOrdinal θ := hartogs_isOrdinal _
  let F : V → V := ramseyRecursionStep e q
  have hF : ℒₛₑₜ-function₁[V] F := by dsimp [F]; definability
  let a : V → V := IsOrdinal.transfiniteRecursionValueFn F
  letI : ℒₛₑₜ-function₁[V] a := IsOrdinal.transfiniteRecursionValueFn_definable F hF
  have hGood : ∀ α : Ordinal V, α.val ∈ θ → IsRamseyStage e q α.val (a α.val) ∧
      ∀ β ∈ α.val, AlmostSubset (a α.val) (a β) := by
    apply transfinite_induction (P := fun α : V ↦ α ∈ θ → IsRamseyStage e q α (a α) ∧
      ∀ β ∈ α, AlmostSubset (a α) (a β)) (by definability)
    intro α ih hαθ
    have hPrev : ∀ β ∈ α.val, IsRamseyStage e q β (a β) ∧ ∀ γ ∈ β, AlmostSubset (a β) (a γ) := by
      intro β hβα
      exact ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) (hθ.transitive _ hαθ _ hβα)
    let r := IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF α.val
    have hrSpec := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec F hF α.val
    change IsFunction r ∧ domain r = α.val ∧ ∀ β ∈ α.val, ∀ y, ⟨β, y⟩ₖ ∈ r ↔ y = a β at hrSpec
    letI : IsFunction r := hrSpec.1
    have hr : r ∈ (range r) ^ α.val := by simpa only [hrSpec.2.1] using IsFunction.mem_function r
    have hValues : ∀ B ∈ range r, ∃ β ∈ α.val, B = a β := by
      intro B hB
      obtain ⟨β, hβB⟩ := mem_range_iff.mp hB
      have hβα := (mem_of_mem_functions hr hβB).1
      exact ⟨β, hβα, (hrSpec.2.2 β hβα B).mp hβB⟩
    have hCount : range r ≤# (ω : V) := range_cardLE_omega_of_mem_function_of_cardLE_omega
      (cardLE_of_mem_hartogs hαθ) hr
    have hRω : ∀ B ∈ range r, B ⊆ (ω : V) := by
      intro B hB
      obtain ⟨β, hβ, rfl⟩ := hValues B hB
      exact (hPrev β hβ).1.1
    have hRInf : ∀ B ∈ range r, ¬ IsFinite B := by
      intro B hB
      obtain ⟨β, hβ, rfl⟩ := hValues B hB
      exact (hPrev β hβ).1.2.1
    have hDir : ∀ B ∈ range r, ∀ C ∈ range r, ∃ D ∈ range r, AlmostSubset D B ∧ AlmostSubset D C := by
      intro B hB C hC
      obtain ⟨β, hβ, rfl⟩ := hValues B hB
      obtain ⟨γ, hγ, rfl⟩ := hValues C hC
      letI : IsOrdinal β := α.ordinal.of_mem hβ
      letI : IsOrdinal γ := α.ordinal.of_mem hγ
      rcases IsOrdinal.mem_trichotomy (α := β) (β := γ) with hβγ | heq | hγβ
      · exact ⟨a γ, hC, (hPrev γ hγ).2 β hβγ, AlmostSubset.refl _⟩
      · exact ⟨a β, hB, AlmostSubset.refl _, heq ▸ AlmostSubset.refl (a γ)⟩
      · exact ⟨a β, hB, AlmostSubset.refl _, (hPrev β hβ).2 γ hγβ⟩
    have hNonempty := ramseyStageCandidates_nonempty (A := (inverse e) ‘ α.val)
      (P := (inverse q) ‘ α.val) hCount hRω hRInf hDir
    have hSelected := leastCodedSubset_mem he (show ramseyStageCandidates (range r)
      ((inverse e) ‘ α.val) ((inverse q) ‘ α.val) ⊆ ℘ (ω : V) from sep_subset) hNonempty
    have hEq : F r = a α.val := IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal F hF α.ordinal
    have hMem : a α.val ∈ ramseyStageCandidates (range r) ((inverse e) ‘ α.val) ((inverse q) ‘ α.val) := by
      rw [← hEq]
      simpa only [F, ramseyRecursionStep, hrSpec.2.1] using hSelected
    obtain ⟨hAω, hAInf, hHist, hDec, hPart⟩ := mem_ramseyStageCandidates.mp hMem
    refine ⟨⟨hAω, hAInf, hDec, hPart⟩, ?_⟩
    intro β hβ
    exact hHist _ (mem_range_of_kpair_mem ((hrSpec.2.2 β hβ _).mpr rfl))
  have hStage : ∀ α ∈ θ, IsRamseyStage e q α (a α) ∧ ∀ β ∈ α, AlmostSubset (a α) (a β) :=
    fun α hα ↦ hGood ⟨α, hθ.of_mem hα⟩ hα
  let r := IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF θ
  have hrSpec := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec F hF θ
  change IsFunction r ∧ domain r = θ ∧ ∀ α ∈ θ, ∀ B, ⟨α, B⟩ₖ ∈ r ↔ B = a α at hrSpec
  letI : IsFunction r := hrSpec.1
  have hr : r ∈ (range r) ^ θ := by simpa only [hrSpec.2.1] using IsFunction.mem_function r
  have hValues : ∀ B ∈ range r, ∃ α ∈ θ, B = a α := by
    intro B hB
    obtain ⟨α, hαB⟩ := mem_range_iff.mp hB
    have hα := (mem_of_mem_functions hr hαB).1
    exact ⟨α, hα, (hrSpec.2.2 α hα B).mp hαB⟩
  have hMember : ∀ α ∈ θ, a α ∈ range r := fun α hα ↦
    mem_range_of_kpair_mem ((hrSpec.2.2 α hα _).mpr rfl)
  have h0θ : (0 : V) ∈ θ := hθ.transitive _
    (hartogs_least_cardinal_above_of_isCardinal (V := V) isCardinal_ω).2.1 _ zero_mem_ω
  have hRω : ∀ B ∈ range r, B ⊆ (ω : V) := by
    intro B hB; obtain ⟨α, hα, rfl⟩ := hValues B hB; exact (hStage α hα).1.1
  have hRInf : ∀ B ∈ range r, ¬ IsFinite B := by
    intro B hB; obtain ⟨α, hα, rfl⟩ := hValues B hB; exact (hStage α hα).1.2.1
  refine ⟨almostGeneratedFilter (range r) ω, ramseyUltrafilter_of_almostDirected_family
    ⟨a 0, hMember 0 h0θ⟩ hRω hRInf ?_ ?_ ?_⟩
  · intro B hB C hC
    obtain ⟨β, hβ, rfl⟩ := hValues B hB
    obtain ⟨γ, hγ, rfl⟩ := hValues C hC
    letI : IsOrdinal β := hθ.of_mem hβ
    letI : IsOrdinal γ := hθ.of_mem hγ
    rcases IsOrdinal.mem_trichotomy (α := β) (β := γ) with hβγ | heq | hγβ
    · exact ⟨a γ, hC, (hStage γ hγ).2 β hβγ, AlmostSubset.refl _⟩
    · exact ⟨a β, hB, AlmostSubset.refl _, heq ▸ AlmostSubset.refl (a γ)⟩
    · exact ⟨a β, hB, AlmostSubset.refl _, (hStage β hβ).2 γ hγβ⟩
  · intro A hA
    obtain ⟨α, hα, hAα⟩ := exists_of_mem_function he.mem_function A (mem_power_iff.mpr hA)
    have hInv : (inverse e) ‘ α = A := value_eq_of_kpair_mem he.symm.mem_function (kpair_mem_inverse_iff.mpr hAα)
    have hDec := (hStage α hα).1.2.2.1
    rw [hInv] at hDec
    exact ⟨a α, hMember α hα, hDec.elim
      (fun h ↦ Or.inl (AlmostSubset.of_subset h)) (fun h ↦ Or.inr (AlmostSubset.of_subset h))⟩
  · intro P hP
    obtain ⟨α, hα, hPα⟩ := exists_of_mem_function hq P (mem_partitionsOn.mpr hP.1)
    have hInv : (inverse q) ‘ α = P := value_eq_of_kpair_mem
      (inverse_mem_function_of_mem_function_of_injective hq hqInj) (kpair_mem_inverse_iff.mpr hPα)
    have hPart := (hStage α hα).1.2.2.2
    rw [hInv] at hPart
    rcases hPart hP.1 with ⟨C, hC, hAC⟩ | hSel
    · exact Or.inl ⟨C, hC, a α, hMember α hα, AlmostSubset.of_subset hAC⟩
    · exact Or.inr ⟨a α, hMember α hα, hSel⟩

/-- CH, in the equinumerosity form ℘ω ≋ ω₁, implies a Ramsey
ultrafilter. Full AC is not an additional hypothesis. -/
theorem exists_ramseyUltrafilter_of_CH (hCH : ℘ (ω : V) ≋ hartogs (ω : V)) :
    ∃ U : V, IsRamseyUltrafilter U := by
  obtain ⟨e, he⟩ := hCH.exists_bijective
  obtain ⟨q, hq, hqInj⟩ := partitionsOn_omega_cardLE_omegaOne_of_CH hCH
  exact exists_ramseyUltrafilter_of_codes he hq hqInj

theorem exists_pPoint_of_CH (hCH : ℘ (ω : V) ≋ hartogs (ω : V)) :
    ∃ U : V, IsPPoint U := by
  obtain ⟨U, hU⟩ := exists_ramseyUltrafilter_of_CH hCH
  exact ⟨U, hU.isPPoint⟩

/-- The function-space form of the continuum hypothesis. -/
theorem exists_ramseyUltrafilter_of_binary_CH (hCH : (2 : V) ^ (ω : V) ≋ hartogs (ω : V)) :
    ∃ U : V, IsRamseyUltrafilter U :=
  exists_ramseyUltrafilter_of_CH ((two_pow_cardEQ_power (ω : V)).symm.trans hCH)

end LO.FirstOrder.SetTheory
