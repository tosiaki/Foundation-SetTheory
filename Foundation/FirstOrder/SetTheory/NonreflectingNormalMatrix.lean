module

public import Foundation.FirstOrder.SetTheory.OrdinalFunctionClosure
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.NormalFunctionRange

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsNormalAvoidingOn (f α S : V) : Prop :=
  IsNormalOrdinalFunction f α α ∧ ∀ i ∈ α, f ‘ i ∉ S

instance IsNormalAvoidingOn.definable : ℒₛₑₜ-relation₃[V] IsNormalAvoidingOn := by
  unfold IsNormalAvoidingOn
  definability

theorem IsNormalAvoidingOn.mem_function {f α S : V} (h : IsNormalAvoidingOn f α S) :
    f ∈ α ^ α := h.1.2.2.1.1

theorem IsNormalAvoidingOn.value_mem {f α S i : V} (h : IsNormalAvoidingOn f α S) (hi : i ∈ α) :
    f ‘ i ∈ α := range_subset_of_mem_function h.mem_function _ (value_mem_range h.mem_function hi)

theorem exists_nonreflecting_normal_matrix (hAC : HasChoice V) {S κ : V}
    (hκ : IsOrdinal κ) (hS : S ⊆ κ)
    (hReg : ∀ α ∈ S, IsCardinal α ∧ IsRegular α ∧ (ω : V) ∈ α)
    (hNon : ∀ α ∈ S, ¬ IsStationaryInOrdinal (S ∩ α) α) :
    ∃ F ∈ (℘ (κ ×ˢ κ)) ^ S, ∀ α ∈ S, IsNormalAvoidingOn (F ‘ α) α S := by
  apply hAC.select_definable_relation S (℘ (κ ×ˢ κ))
    (fun α f ↦ IsNormalAvoidingOn f α S) (by definability)
  intro α hα
  obtain ⟨hαcard, hαreg, hωα⟩ := hReg α hα
  have hNS := (nonstationary_iff_not_stationary hαcard.1
    (fun x hx ↦ (mem_inter_iff.mp hx).2)).mpr (hNon α hα)
  obtain ⟨_, C, hC, hDis⟩ := mem_nonstationaryIdeal_iff.mp hNS
  obtain ⟨f, hf, hIso⟩ := hC.exists_normal_enumeration hαcard hαreg (hαcard.1.transitive _ hωα)
  have hFun := hf.2.2.2.1.1
  refine ⟨f, mem_power_iff.mpr ?_, hf.2, ?_⟩
  · intro p hp
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hFun p hp)
    exact kpair_mem_iff.mpr ⟨hκ.transitive α (hS α hα) i hi, hκ.transitive α (hS α hα) j hj⟩
  · intro i hi hfiS
    have hfiC := range_subset_of_mem_function hIso.mem_function _ (value_mem_range hIso.mem_function hi)
    exact not_mem_empty (hDis ▸ mem_inter_iff.mpr ⟨hfiC,
      mem_inter_iff.mpr ⟨hfiS, hC.1.2.1 _ hfiC⟩⟩)

/-- The i-th column is considered only in rows whose length exceeds i. -/
noncomputable def normalMatrixTail (F S i b : V) : V :=
  sep S (fun α ↦ i ∈ α ∧ b ∈ (F ‘ α) ‘ i) (by definability)

@[simp] theorem mem_normalMatrixTail {F S i b α : V} :
    α ∈ normalMatrixTail F S i b ↔ α ∈ S ∧ i ∈ α ∧ b ∈ (F ‘ α) ‘ i := mem_sep_iff

instance normalMatrixTail.definable : ℒₛₑₜ-function₄[V] normalMatrixTail := by
  have hd : ℒₛₑₜ-relation₅[V] (fun A F S i b ↦ ∀ α, α ∈ A ↔
      α ∈ S ∧ i ∈ α ∧ b ∈ (F ‘ α) ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = normalMatrixTail (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_normalMatrixTail]

/-- Solovay's uniform-column argument: diagonal normality and closure points
would otherwise force a normal row to take a forbidden value in S. -/
theorem normal_matrix_uniform_coordinate (hAC : HasChoice V) {F S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hLim : ∀ α ∈ S, IsLimitOrdinal α)
    (hF : ∀ α ∈ S, IsNormalAvoidingOn (F ‘ α) α S) :
    ∃ i ∈ κ, ∀ b ∈ κ, IsStationaryInOrdinal (normalMatrixTail F S i b) κ := by
  by_contra hn
  push_neg at hn
  obtain ⟨q, hq, hBound⟩ := hAC.select_definable_relation κ κ
    (fun i b ↦ ¬ IsStationaryInOrdinal (normalMatrixTail F S i b) κ) (by
      apply Language.Definable.not
      apply Language.DefinableRel.comp (P := IsStationaryInOrdinal)
      · exact Language.DefinableFunction₄.comp (F := normalMatrixTail)
          (by definability) (by definability) (by definability) (by definability)
      · definability) hn
  obtain ⟨D, hD, hSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ κ)
    (fun i ↦ normalMatrixTail F S i (q ‘ i)) (by
      exact Language.DefinableFunction₄.comp (F := normalMatrixTail)
        (by definability) (by definability) (by definability) (by definability))
    (fun i _ ↦ mem_power_iff.mpr (fun x hx ↦ hS.2.1 x (mem_normalMatrixTail.mp hx).1))
  have hv (i : V) (hi : i ∈ κ) : D ‘ i = normalMatrixTail F S i (q ‘ i) :=
    value_eq_of_kpair_mem hD ((hSpec i hi _).mpr rfl)
  have hNS := diagonalUnion_nonstationary hAC hκ hreg hω (fun i hi ↦ (hv i hi).symm ▸
    (nonstationary_iff_not_stationary hκ.1
      (fun x hx ↦ hS.2.1 x (mem_normalMatrixTail.mp hx).1)).mpr (hBound i hi))
  have hT := (hS.sdiff_nonstationary hNS hκ hreg hω).inter_club
    (ordinalFunctionClosurePoints_club hAC hκ hreg hω hq) hκ hreg hω
  obtain ⟨α, hαT, _⟩ := hT.exists_above hκ hω hω
  obtain ⟨β, hβT, hαβ⟩ := hT.exists_above hκ hω (hT.2.1 α hαT)
  have hαS := (mem_sdiff_iff.mp (mem_inter_iff.mp hαT).1).1
  have hβS := (mem_sdiff_iff.mp (mem_inter_iff.mp hβT).1).1
  have hβNo := (mem_sdiff_iff.mp (mem_inter_iff.mp hβT).1).2
  have hClose := (mem_ordinalFunctionClosurePoints.mp (mem_inter_iff.mp hαT).2).2
  have hαord := (hLim α hαS).1
  have hβord := (hLim β hβS).1
  have hValues (i : V) (hi : i ∈ α) : (F ‘ β) ‘ i ∈ α := by
    have hiβ := hβord.transitive α hαβ i hi
    have hiκ := hκ.1.transitive α (hS.2.1 α hαS) i hi
    have hNo : ¬ q ‘ i ∈ (F ‘ β) ‘ i := by
      intro hh
      apply hβNo
      exact mem_diagonalUnion.mpr ⟨hS.2.1 β hβS, i, hiβ,
        (hv i hiκ).symm ▸ mem_normalMatrixTail.mpr ⟨hβS, hiβ, hh⟩⟩
    have hqi := hClose i hi
    letI := hαord.of_mem hqi
    letI := hβord.of_mem ((hF β hβS).value_mem hiβ)
    rcases IsOrdinal.mem_trichotomy (α := (F ‘ β) ‘ i) (β := q ‘ i) with hm | he | hm
    · exact hαord.transitive _ hqi _ hm
    · exact he.symm ▸ hqi
    · exact (hNo hm).elim
  have hUpper : (F ‘ β) ‘ α ⊆ α := by
    rw [(hF β hβS).1.2.2.2 α hαβ (hLim α hαS)]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiy⟩ := mem_image_iff.mp hy
    have he := value_eq_of_kpair_mem (hF β hβS).mem_function hiy
    exact hαord.transitive y (he ▸ hValues i hi) x hxy
  have hLower := (hF β hβS).1.2.2.1.index_subset_value hβord hβord hαβ
  have he : (F ‘ β) ‘ α = α := subset_antisymm hUpper hLower
  exact (hF β hβS).2 α hαβ (he.symm ▸ hαS)

end LO.FirstOrder.SetTheory
