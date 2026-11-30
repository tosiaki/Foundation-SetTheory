module

public import Foundation.FirstOrder.SetTheory.Diamond
public import Foundation.FirstOrder.SetTheory.ConstructibleDiamondFormulas
public import Foundation.FirstOrder.SetTheory.ConstructibleDiamondCollapse
public import Foundation.FirstOrder.SetTheory.ExactOrdinalRecursion
public import Foundation.FirstOrder.SetTheory.ConstructibleFormulaInterpretation

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open scoped Classical in
/-- Jensen's recursive selection step: at a limit ordinal `α = domain r`, if a
constructible counterexample pair `(a, c)` exists for `r` on `α`, select the
first coordinate of the `<_L`-least such pair; otherwise return `α` itself. -/
noncomputable def diamondStep (r : V) : V :=
  if h : IsLimitOrdinal (domain r) ∧ ∃ p : V, IsDiamondLeastBadPair (domain r) r p then
    kpair.π₁ (Classical.choose h.2)
  else
    domain r

theorem diamondStep_eq_pi1_of_least {r p : V}
    (hLim : IsLimitOrdinal (domain r)) (hLeast : IsDiamondLeastBadPair (domain r) r p) :
    diamondStep r = kpair.π₁ p := by
  have h : IsLimitOrdinal (domain r) ∧ ∃ q : V, IsDiamondLeastBadPair (domain r) r q :=
    ⟨hLim, p, hLeast⟩
  rw [diamondStep, dif_pos h]
  exact congrArg kpair.π₁ ((Classical.choose_spec h.2).unique hLeast)

theorem diamondStep_eq_domain_of_not {r : V}
    (hNot : ¬ (IsLimitOrdinal (domain r) ∧ ∃ p : V, IsDiamondLeastBadPair (domain r) r p)) :
    diamondStep r = domain r := by
  rw [diamondStep, dif_neg hNot]

theorem diamondStep_subset_domain (r : V) : diamondStep r ⊆ domain r := by
  by_cases h : IsLimitOrdinal (domain r) ∧ ∃ p : V, IsDiamondLeastBadPair (domain r) r p
  · rw [diamondStep, dif_pos h]
    obtain ⟨a, c, hPair, ha, _, _⟩ := (Classical.choose_spec h.2).2.1
    simpa [hPair] using ha
  · rw [diamondStep, dif_neg h]

instance diamondStep.definable : ℒₛₑₜ-function₁[V] diamondStep := by
  have hd : ℒₛₑₜ-relation[V] (fun y r : V ↦
      (IsLimitOrdinal (domain r) ∧
        ∃ p : V, IsDiamondLeastBadPair (domain r) r p ∧ y = kpair.π₁ p) ∨
      (¬ (IsLimitOrdinal (domain r) ∧
        ∃ p : V, IsDiamondLeastBadPair (domain r) r p) ∧ y = domain r)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = diamondStep (v 1) ↔ _
  by_cases h : IsLimitOrdinal (domain (v 1)) ∧
      ∃ p : V, IsDiamondLeastBadPair (domain (v 1)) (v 1) p
  · constructor
    · intro hEq
      exact Or.inl ⟨h.1, Classical.choose h.2, Classical.choose_spec h.2,
        by simpa [diamondStep, h] using hEq⟩
    · rintro (⟨_, p, hp, hEq⟩ | ⟨hNot, _⟩)
      · rw [diamondStep_eq_pi1_of_least h.1 hp]
        exact hEq
      · exact (hNot h).elim
  · constructor
    · intro hEq
      exact Or.inr ⟨h, by simpa [diamondStep, h] using hEq⟩
    · rintro (⟨hLim, p, hp, _⟩ | ⟨_, hEq⟩)
      · exact (h ⟨hLim, p, hp⟩).elim
      · rw [diamondStep_eq_domain_of_not h]
        exact hEq

/-- Existence of Jensen's recursively defined `ω₁`-sequence in ZF. -/
theorem exists_constructibleDiamondSequence :
    ∃ A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)),
      (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
      ∀ α ∈ hartogs (ω : V), A ‘ α = diamondStep (A ↾ α) := by
  obtain ⟨A, hA, hRec⟩ := exists_exact_bounded_ordinal_recursion diamondStep diamondStep.definable
    (hartogs_isOrdinal (ω : V)) (M := ℘ (hartogs (ω : V))) (by
      intro i hi r hr
      rw [mem_power_iff]
      have hdom : domain r = i := domain_eq_of_mem_function hr
      exact subset_trans (hdom ▸ diamondStep_subset_domain r)
        ((hartogs_isOrdinal (ω : V)).transitive i hi))
  refine ⟨A, hA, ?_, hRec⟩
  intro α hα
  rw [hRec α hα]
  have hRes := restrict_mem_function_of_subset hA ((hartogs_isOrdinal (ω : V)).transitive α hα)
  have hdom : domain (A ↾ α) = α := domain_eq_of_mem_function hRes
  simpa only [hdom] using diamondStep_subset_domain (A ↾ α)

/-- Jensen's theorem: `V = L` implies `◇`. Choice is obtained from `V = L`, not assumed. -/
theorem hasDiamond_of_constructibility (hVL : ∀ x : V, IsConstructible x) : HasDiamond V := by
  let hAC := hasChoice_of_constructibility hVL
  obtain ⟨A, hA, hASub, hARec⟩ := exists_constructibleDiamondSequence (V := V)
  refine ⟨A, isDiamondSequence_iff_clubs.mpr ⟨hA, hASub, ?_⟩⟩
  by_contra hNot
  push_neg at hNot
  obtain ⟨X₁, hX₁ω₁, C₁, hClub₁, hBad₁⟩ := hNot
  have hExBad : ∃ p : V, IsConstructible p ∧ IsDiamondBadPair (hartogs (ω : V)) A p :=
    ⟨⟨X₁, C₁⟩ₖ, hVL _, X₁, C₁, rfl, hX₁ω₁, hClub₁, hBad₁⟩
  obtain ⟨p₀, hp₀Least⟩ := exists_isDiamondLeastBadPair hExBad
  obtain ⟨X, C, hp₀Eq, hXω₁, hClub, hDis⟩ := hp₀Least.2.1
  -- Show `ω, ω₁, A, p₀` all belong to `L_{ω₂}`.
  let ω₁ : V := hartogs (ω : V)
  let ω₂ : V := hartogs ω₁
  let M : V := constructibleHierarchy ω₂
  have hM : IsTransitive M := constructibleHierarchy_isTransitive (hartogs_isOrdinal ω₁)
  have hωM : (ω : V) ∈ M :=
    ordinal_subset_constructibleHierarchy (hartogs_isOrdinal ω₁) (ω : V)
      ((hartogs_isOrdinal ω₁).transitive ω₁ hartogs_omega_mem_omega2 (ω : V)
        omega_mem_hartogs_omega)
  have hω₁M : ω₁ ∈ M :=
    ordinal_subset_constructibleHierarchy (hartogs_isOrdinal ω₁) ω₁ hartogs_omega_mem_omega2
  have hAM : A ∈ M :=
    diamondSeq_mem_constructibleHierarchy_omega2_of_constructibility hVL hA hASub
  have hXM : X ∈ M :=
    subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
      (subset_trans hXω₁ (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V))))
  have hCM : C ∈ M :=
    subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
      (subset_trans hClub.1.2.1
        (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V))))
  have hp₀M : p₀ ∈ M := hp₀Eq.symm ▸
    (constructibleHierarchy_limit_godelClosed isLimitOrdinal_omega2).kpair hXM hCM
  -- Build a countable elementary submodel `H ≺ L_{ω₂}` containing `ω ∪ {ω, ω₁, A, p₀}`.
  let S : V := insert (ω : V) (insert ω₁ (insert A (insert p₀ (ω : V))))
  have hSM : S ⊆ M := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hωM
    rcases mem_insert.mp ht with rfl | ht
    · exact hω₁M
    rcases mem_insert.mp ht with rfl | ht
    · exact hAM
    rcases mem_insert.mp ht with rfl | ht
    · exact hp₀M
    exact hM.transitive (ω : V) hωM t ht
  have hSCount : S ≤# (ω : V) := by
    have h1 : insert p₀ (ω : V) ≤# (ω : V) :=
      hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton p₀).cardLE_of_omega_subset (subset_refl _)) (CardLE.refl _)
    have h2 : insert A (insert p₀ (ω : V)) ≤# (ω : V) :=
      hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton A).cardLE_of_omega_subset (subset_refl _)) h1
    have h3 : insert ω₁ (insert A (insert p₀ (ω : V))) ≤# (ω : V) :=
      hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton ω₁).cardLE_of_omega_subset (subset_refl _)) h2
    exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
      ((IsFinite.singleton (ω : V)).cardLE_of_omega_subset (subset_refl _)) h3
  obtain ⟨H, hSH, hHBound, hElem⟩ := exists_internalSet_small_elementary_subset hAC hSM
  have hHCount : H ≤# (ω : V) :=
    hHBound.trans (hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _) hSCount (CardLE.refl _))
  have hωMem : (ω : V) ∈ H := hSH _ (mem_insert.mpr (Or.inl rfl))
  have hω₁H : ω₁ ∈ H := hSH _ (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl))))
  have hAH : A ∈ H :=
    hSH _ (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl))))))
  have hp₀H : p₀ ∈ H :=
    hSH _ (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl))))))))
  have hωH : (ω : V) ⊆ H := fun n hn ↦
    hSH n (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hn))))))))
  -- Condense `H` to `L_β` for a countable limit ordinal `β < ω₁`.
  obtain ⟨β, _, hβ, hCol⟩ := hElem.exists_collapse_stage_mem_hartogs isLimitOrdinal_omega2 hHCount
  let α : V := H ∩ ω₁
  have hαMem : α ∈ ω₁ := hull_inter_omega1_mem_omega1 hVL hElem hωH hωMem hHCount
  have hαLim : IsLimitOrdinal α := hull_inter_omega1_isLimitOrdinal hVL hElem hωH hωMem
  obtain ⟨hXH, hCH⟩ := hull_kpair_components_mem hElem hp₀H hp₀Eq
  have hαC : α ∈ C := hull_inter_omega1_mem_club hVL hElem hωH hωMem hHCount hCH hClub
  have hColω₁ : setMembershipCollapseMap H ω₁ = α :=
    hull_collapseMap_omega1 hVL hElem hωH hωMem hω₁H
  have hColA : setMembershipCollapseMap H A = A ↾ α :=
    hull_collapseMap_diamondSeq hVL hElem hωH hωMem hAH hA hASub
  have hColp₀ : setMembershipCollapseMap H p₀ = ⟨X ∩ α, C ∩ α⟩ₖ := by
    rw [hull_collapseMap_kpair hElem hp₀H hp₀Eq,
      hull_collapseMap_subset_omega1 hVL hElem hωH hωMem hXH hXω₁,
      hull_collapseMap_subset_omega1 hVL hElem hωH hωMem hCH hClub.1.2.1]
  -- Transfer the least-bad-pair formula from `L_{ω₂}` to `L_β`.
  have hLocalM : evalInSet M ![ω₁, A, p₀] Empty.elim localDiamondLeastBadPairFormula :=
    evalInSet_localDiamondLeastBadPairFormula_of_isDiamondLeastBadPair
      isLimitOrdinal_omega2 hω₁M hAM hp₀M (IsFunction.of_mem hA) (domain_eq_of_mem_function hA)
      hp₀Least
  have hLocalCol := (hElem.collapse_evalInSet_iff hM localDiamondLeastBadPairFormula
    ![ω₁, A, p₀] (Fin.cases hω₁H (Fin.cases hAH (Fin.cases hp₀H (fun i ↦ Fin.elim0 i))))).mp
      hLocalM
  have hVec : setMembershipCollapseMap H ∘ ![ω₁, A, p₀] = ![α, A ↾ α, ⟨X ∩ α, C ∩ α⟩ₖ] := by
    funext i
    fin_cases i
    · exact hColω₁
    · exact hColA
    · exact hColp₀
  rw [hCol, hVec] at hLocalCol
  -- Lift local minimality in `L_β` to global `<_L`-minimality at `α`.
  have hαβ : α ∈ constructibleHierarchy β :=
    hCol ▸ mem_setMembershipCollapse.mpr ⟨ω₁, hω₁H, hColω₁⟩
  have hResβ : A ↾ α ∈ constructibleHierarchy β :=
    hCol ▸ mem_setMembershipCollapse.mpr ⟨A, hAH, hColA⟩
  have hBarβ : ⟨X ∩ α, C ∩ α⟩ₖ ∈ constructibleHierarchy β :=
    hCol ▸ mem_setMembershipCollapse.mpr ⟨p₀, hp₀H, hColp₀⟩
  have hResFun : A ↾ α ∈ (℘ ω₁) ^ α :=
    restrict_mem_function_of_subset hA ((hartogs_isOrdinal (ω : V)).transitive α hαMem)
  have hLeastα : IsDiamondLeastBadPair α (A ↾ α) ⟨X ∩ α, C ∩ α⟩ₖ :=
    isDiamondLeastBadPair_of_evalInSet_localDiamondLeastBadPairFormula
      hβ hαβ hResβ hBarβ (IsFunction.of_mem hResFun) (domain_eq_of_mem_function hResFun)
      hLocalCol
  -- By the recursive definition of `A` at the limit ordinal `α`, `A ‘ α = X ∩ α`,
  -- contradicting `α ∈ C` and `∀ ξ ∈ C, X ∩ ξ ≠ A ‘ ξ`.
  have hdomRes : domain (A ↾ α) = α := domain_eq_of_mem_function hResFun
  have hHit : A ‘ α = X ∩ α := by
    rw [hARec α hαMem]
    have hStep := diamondStep_eq_pi1_of_least (r := A ↾ α) (p := ⟨X ∩ α, C ∩ α⟩ₖ)
      (by rwa [hdomRes]) (by rwa [hdomRes])
    simpa using hStep
  exact hDis α hαC hHit.symm

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Jensen's diamond principle holds inside `L`. -/
theorem constructible_hasDiamond : HasDiamond (Constructible V) :=
  hasDiamond_of_constructibility constructible_isInternallyConstructible

theorem constructible_modelsZFCDiamond :
    (Constructible V) ⊧ₘ* ZermeloFraenkelChoiceDiamond :=
  models_zfcDiamond_iff.mpr ⟨constructible_modelsZFC, constructible_hasDiamond⟩

end ConstructibleModel

/-- The unrelativized first-order implication `ZF ⊢ V = L → ◇`. -/
theorem zf_proves_constructibility_implies_diamond :
    𝗭𝗙 ⊢ axiomOfConstructibility ➝ Axiom.diamond := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.Imp.models_imply ..).mpr fun hVL ↦
    models_diamond_iff.mpr
      (hasDiamond_of_constructibility (eval_axiomOfConstructibility.mp hVL))

/-- The first-order assertion of `◇` with all its quantifiers relativized to `L`. -/
theorem zf_proves_constructible_diamond :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula Axiom.diamond := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI : (Constructible M) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (Constructible M) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  exact (models_constructibleRelativization_iff _).mpr
    (models_diamond_iff.mpr constructible_hasDiamond)

end LO.FirstOrder.SetTheory
