module

public import Foundation.FirstOrder.SetTheory.IndependentFamilyExistence
public import Foundation.FirstOrder.SetTheory.SmallSubsets

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

lemma relative_complement_complement {X A : V} (hA : A ⊆ X) : X \ (X \ A) = A := by
  ext x
  simp only [mem_sdiff_iff]
  constructor
  · tauto
  · intro hx; exact ⟨hA x hx, by tauto⟩

noncomputable def coSmallFilter (κ : V) : V := {A ∈ ℘ κ ; κ \ A <# κ}

@[simp] lemma mem_coSmallFilter {κ A : V} : A ∈ coSmallFilter κ ↔ A ⊆ κ ∧ κ \ A <# κ := by
  simp only [coSmallFilter, mem_sep_iff, mem_power_iff]

instance coSmallFilter.definable : ℒₛₑₜ-function₁[V] coSmallFilter := by
  have hd : ℒₛₑₜ-relation[V] (fun F κ ↦ ∀ A, A ∈ F ↔ A ⊆ κ ∧ κ \ A <# κ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = coSmallFilter (v 1) ↔ _
  simp only [mem_ext_iff, mem_coSmallFilter]

noncomputable def signedFilterBase (κ S T : V) : V :=
  {A ∈ ℘ κ ; κ \ A <# κ ∨ A ∈ T ∨ ∃ B ∈ S \ T, A = κ \ B}

@[simp] lemma mem_signedFilterBase {κ S T A : V} : A ∈ signedFilterBase κ S T ↔
    A ⊆ κ ∧ (κ \ A <# κ ∨ A ∈ T ∨ ∃ B ∈ S \ T, A = κ \ B) := by
  simp only [signedFilterBase, mem_sep_iff, mem_power_iff]

instance signedFilterBase.definable : ℒₛₑₜ-function₃[V] signedFilterBase := by
  have hd : ℒₛₑₜ-relation₄[V] (fun F κ S T ↦ ∀ A, A ∈ F ↔ A ⊆ κ ∧
      (κ \ A <# κ ∨ A ∈ T ∨ ∃ B ∈ S \ T, A = κ \ B)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = signedFilterBase (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_signedFilterBase]

variable [V ⊧ₘ* 𝗭𝗙]

lemma CardEQ.nonempty_of_omega_subset {A κ : V} (hA : A ≋ κ) (hωκ : (ω : V) ⊆ κ) :
    IsNonempty A := by
  apply ne_empty_iff_isNonempty.mp
  intro he
  have hFin : IsFinite A := he ▸ IsFinite.of_mem_ω zero_mem_ω
  exact hFin.not_cardLE_of_omega_subset hωκ hA.ge

lemma HasChoice.coSmallFilter_isFilter (hAC : HasChoice V) {κ : V} (hωκ : (ω : V) ⊆ κ) :
    IsFilterOn (coSmallFilter κ) κ := by
  constructor
  · exact fun A hA ↦ (mem_coSmallFilter.mp hA).1
  · apply mem_coSmallFilter.mpr
    have he : κ \ κ = ∅ := by ext x; simp
    refine ⟨subset_refl _, ?_⟩
    rw [he]
    have hFin : IsFinite (∅ : V) := IsFinite.of_mem_ω zero_mem_ω
    exact ⟨hFin.cardLE_of_omega_subset hωκ, hFin.not_cardLE_of_omega_subset hωκ⟩
  · intro h
    have hh := (mem_coSmallFilter.mp h).2
    have he : κ \ (∅ : V) = κ := by ext x; simp
    rw [he] at hh
    exact hh.2 (CardLE.refl κ)
  · intro A hA B hB
    have ha := mem_coSmallFilter.mp hA
    have hb := mem_coSmallFilter.mp hB
    refine mem_coSmallFilter.mpr ⟨fun x hx ↦ ha.1 x (mem_inter_iff.mp hx).1, ?_⟩
    have he : κ \ (A ∩ B) = (κ \ A) ∪ (κ \ B) := by ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
    rw [he]
    exact hAC.union_cardLT hωκ ha.2 hb.2
  · intro A hA B hAB hBκ
    have ha := (mem_coSmallFilter.mp hA).2
    have hSub : κ \ B ⊆ κ \ A := by
      intro x hx
      obtain ⟨hxκ, hxB⟩ := mem_sdiff_iff.mp hx
      exact mem_sdiff_iff.mpr ⟨hxκ, fun hxA ↦ hxB (hAB x hxA)⟩
    have hle := cardLE_of_subset hSub
    exact mem_coSmallFilter.mpr ⟨hBκ, hle.trans ha.1, fun h ↦ ha.2 (h.trans hle)⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A proper filter containing every co-small set is uniform. -/
theorem IsFilterOn.uniform_of_coSmall {F κ : V} (hF : IsFilterOn F κ)
    (hCo : coSmallFilter κ ⊆ F) : IsUniformFamilyOn F κ := by
  intro A hA
  have hAκ := hF.subset_space A hA
  have hle := cardLE_of_subset hAκ
  refine ⟨hAκ, hle, ?_⟩
  by_contra hNo
  apply hF.complement_not_mem hA
  apply hCo
  apply mem_coSmallFilter.mpr
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  rw [relative_complement_complement hAκ]
  exact ⟨hle, hNo⟩

theorem HasChoice.signedFilterBase_fip (hAC : HasChoice V) {κ S T : V}
    (hωκ : (ω : V) ⊆ κ) (hS : IsIndependentFamilyOn S κ) (hTS : T ⊆ S) :
    HasFiniteIntersectionProperty (signedFilterBase κ S T) := by
  intro H hH hHF hHne
  let C : V := {A ∈ H ; κ \ A <# κ}
  let P : V := {A ∈ H ; A ∈ T}
  let N : V := {B ∈ S \ T ; κ \ B ∈ H}
  have hC : C ⊆ coSmallFilter κ := by
    intro A hA
    obtain ⟨hAH, hSmall⟩ := mem_sep_iff.mp hA
    exact mem_coSmallFilter.mpr ⟨(mem_signedFilterBase.mp (hH A hAH)).1, hSmall⟩
  obtain ⟨U, hU, hUC⟩ := (hAC.coSmallFilter_isFilter hωκ).finite_lower_bound hC (IsFinite.of_subset sep_subset hHF)
  have hP : P ⊆ S := fun A hA ↦ hTS A (mem_sep_iff.mp hA).2
  have hN : N ⊆ S := fun B hB ↦ (mem_sdiff_iff.mp (mem_sep_iff.mp hB).1).1
  have hNF : IsFinite N := by
    obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction N H (fun B ↦ κ \ B)
      (by definability) (fun B hB ↦ (mem_sep_iff.mp hB).2)
    apply hHF.of_cardLE
    refine ⟨g, hg, ?_⟩
    intro A B D hAD hBD
    have hA := (mem_of_mem_functions hg hAD).1
    have hB := (mem_of_mem_functions hg hBD).1
    have he := ((hGraph A hA D).mp hAD).symm.trans ((hGraph B hB D).mp hBD)
    have he' : κ \ (κ \ A) = κ \ (κ \ B) := congrArg (fun Z ↦ κ \ Z) he
    simpa only [relative_complement_complement (hS.1 A (hN A hA)),
      relative_complement_complement (hS.1 B (hN B hB))] using he'
  have hDisj : P ∩ N = ∅ := by
    apply subset_empty_iff_eq_empty.mp
    intro A hA
    obtain ⟨hAP, hAN⟩ := mem_inter_iff.mp hA
    exact ((mem_sdiff_iff.mp (mem_sep_iff.mp hAN).1).2 (mem_sep_iff.mp hAP).2).elim
  have hCell := hS.2 P N hP hN (IsFinite.of_subset sep_subset hHF) hNF hDisj
  have hRest := hAC.sdiff_cardEQ_of_small hωκ hCell (mem_coSmallFilter.mp hU).2
  obtain ⟨x, hx⟩ := hRest.nonempty_of_omega_subset hωκ
  obtain ⟨hxCell, hxNot⟩ := mem_sdiff_iff.mp hx
  obtain ⟨hxκ, hxP, hxN⟩ := mem_independentCell.mp hxCell
  have hxU : x ∈ U := by by_contra h; exact hxNot (mem_sdiff_iff.mpr ⟨hxκ, h⟩)
  have hAll : ∀ A ∈ H, x ∈ A := by
    intro A hAH
    rcases (mem_signedFilterBase.mp (hH A hAH)).2 with hSmall | hPos | ⟨B, hB, rfl⟩
    · exact hUC A (mem_sep_iff.mpr ⟨hAH, hSmall⟩) x hxU
    · exact hxP A (mem_sep_iff.mpr ⟨hAH, hPos⟩)
    · exact mem_sdiff_iff.mpr ⟨hxκ, hxN B (mem_sep_iff.mpr ⟨hB, hAH⟩)⟩
  letI := hHne
  exact ⟨x, mem_sInter_iff_of_nonempty.mpr hAll⟩

theorem exists_uniformUltrafilter_for_signing [V ⊧ₘ* 𝗔𝗖] {κ S T : V}
    (hωκ : (ω : V) ⊆ κ) (hS : IsIndependentFamilyOn S κ) (hTS : T ⊆ S) :
    ∃ U : V, IsUniformUltrafilterOn U κ ∧
      (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U := by
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  have hNe : IsNonempty κ := ⟨0, hωκ 0 zero_mem_ω⟩
  obtain ⟨U, hU, hSub⟩ := exists_ultrafilter_of_finiteIntersectionProperty hNe
    (fun A hA ↦ (mem_signedFilterBase.mp hA).1) (hAC.signedFilterBase_fip hωκ hS hTS)
  have hCo : coSmallFilter κ ⊆ U := by
    intro A hA
    have ha := mem_coSmallFilter.mp hA
    exact hSub A (mem_signedFilterBase.mpr ⟨ha.1, Or.inl ha.2⟩)
  refine ⟨U, ⟨hU, hU.1.uniform_of_coSmall hCo⟩, ?_, ?_⟩
  · intro A hA
    exact hSub A (mem_signedFilterBase.mpr ⟨hS.1 A (hTS A hA), Or.inr (Or.inl hA)⟩)
  · intro A hA
    exact hSub _ (mem_signedFilterBase.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1,
      Or.inr (Or.inr ⟨A, hA, rfl⟩)⟩)

/-- A single set of candidate ultrafilters for a signing. This bound
allows the final simultaneous selection to be an internal AC application. -/
noncomputable def signingUltrafilterCandidates (κ S T : V) : V :=
  {U ∈ uniformUltrafilters κ ; (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U}

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_signingUltrafilterCandidates {κ S T U : V} :
    U ∈ signingUltrafilterCandidates κ S T ↔ IsUniformUltrafilterOn U κ ∧
      (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U := by
  simp only [signingUltrafilterCandidates, mem_sep_iff, mem_uniformUltrafilters]

instance signingUltrafilterCandidates.definable : ℒₛₑₜ-function₃[V] signingUltrafilterCandidates := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C κ S T ↦ ∀ U, U ∈ C ↔ IsUniformUltrafilterOn U κ ∧
      (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U) := by definability
  apply hd.of_iff
  intro v
  change v 0 = signingUltrafilterCandidates (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_signingUltrafilterCandidates]

theorem power_independentFamily_cardLE_uniformUltrafilters [V ⊧ₘ* 𝗔𝗖] {κ S : V}
    (hωκ : (ω : V) ⊆ κ) (hS : IsIndependentFamilyOn S κ) :
    ℘ S ≤# uniformUltrafilters κ := by
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (℘ (℘ κ))
  let U : V → V := fun T ↦ c ‘ (signingUltrafilterCandidates κ S T)
  have hChosen : ∀ T ∈ ℘ S, IsUniformUltrafilterOn (U T) κ ∧
      (∀ A ∈ T, A ∈ U T) ∧ ∀ A ∈ S \ T, κ \ A ∈ U T := by
    intro T hT
    have hSub : signingUltrafilterCandidates κ S T ⊆ ℘ (℘ κ) := by
      intro F hF
      have hUF := (mem_signingUltrafilterCandidates.mp hF).1.1.1
      exact mem_power_iff.mpr (fun A hA ↦ mem_power_iff.mpr (hUF.subset_space A hA))
    have hNe : IsNonempty (signingUltrafilterCandidates κ S T) := by
      obtain ⟨F, hF⟩ := exists_uniformUltrafilter_for_signing hωκ hS (mem_power_iff.mp hT)
      exact ⟨F, mem_signingUltrafilterCandidates.mpr hF⟩
    exact mem_signingUltrafilterCandidates.mp (hc _ hSub hNe)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction (℘ S) (uniformUltrafilters κ)
    U (by dsimp [U]; definability) (fun T hT ↦ mem_uniformUltrafilters.mpr (hChosen T hT).1)
  refine ⟨f, hf, ?_⟩
  intro T R F hTF hRF
  have hT := (mem_of_mem_functions hf hTF).1
  have hR := (mem_of_mem_functions hf hRF).1
  have he : U T = U R := ((hGraph T hT F).mp hTF).symm.trans ((hGraph R hR F).mp hRF)
  have hSub : ∀ P Q : V, P ∈ ℘ S → Q ∈ ℘ S → U P = U Q → P ⊆ Q := by
    intro P Q hP hQ hEq A hAP
    by_contra hAQ
    have hAU := (hChosen P hP).2.1 A hAP
    have hAc := (hChosen Q hQ).2.2 A (mem_sdiff_iff.mpr ⟨mem_power_iff.mp hP A hAP, hAQ⟩)
    exact (hChosen Q hQ).1.1.1.complement_not_mem (hEq ▸ hAU) hAc
  exact subset_antisymm (hSub T R hT hR he) (hSub R T hR hT he.symm)

/-- There are exactly 2^(2^κ) uniform ultrafilters on each infinite
cardinal κ, under AC. Both bounds are injections between internal sets. -/
theorem uniformUltrafilters_cardEQ_doublePower [V ⊧ₘ* 𝗔𝗖] {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    uniformUltrafilters κ ≋ ℘ (℘ κ) := by
  obtain ⟨S, hS, hSize⟩ := exists_independentFamily_of_infinite_cardinal hκ hωκ
  exact ⟨uniformUltrafilters_cardLE_doublePower κ,
    hSize.ge.power.trans (power_independentFamily_cardLE_uniformUltrafilters hωκ hS)⟩

theorem uniformUltrafilters_cardEQ_two_pow_two_pow [V ⊧ₘ* 𝗔𝗖] {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    uniformUltrafilters κ ≋ (2 : V) ^ ((2 : V) ^ κ) := by
  have h := two_pow_cardEQ_power κ
  have hp : ℘ (℘ κ) ≋ ℘ ((2 : V) ^ κ) := ⟨h.ge.power, h.le.power⟩
  exact (uniformUltrafilters_cardEQ_doublePower hκ hωκ).trans
    (hp.trans (two_pow_cardEQ_power ((2 : V) ^ κ)).symm)

end LO.FirstOrder.SetTheory
