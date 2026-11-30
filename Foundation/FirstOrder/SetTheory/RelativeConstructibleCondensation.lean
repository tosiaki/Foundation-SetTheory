module

public import Foundation.FirstOrder.SetTheory.RelativeConstructiblePi2
public import Foundation.FirstOrder.SetTheory.ConstructibleCondensationCaptureBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Condensation Lemma for Relative Constructibility `L[A]`

Using the strict `Π₂` limit-stage characterization `relativeConstructibleLimitSentence` in
`ℒₛₑₜP` and Mostowski collapse preservation (`IsPredElementarySubset.collapse_setWithPredModelsSentence_iff`),
every `ℒₛₑₜP`-elementary subset `H ≺ (L_δ[A], ∈, A ∩ L_δ[A])` of a limit stage `L_δ[A]`
collapses to `L_β[π''(A ∩ H)]` for a limit ordinal `β ⊆ δ`. Whenever `H` contains a transitive
set `T` with `A ⊆ T`, the collapse fixes `A` pointwise, yielding `L_β[A]`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
/-- An `ℒₛₑₜP`-elementary subset of a nonempty set is nonempty. -/
theorem IsPredElementarySubset.isNonempty_of_isNonempty {H M A : V}
    (hH : IsPredElementarySubset H M A) (hNe : IsNonempty M) : IsNonempty H := by
  let σ : Sentence ℒₛₑₜP := ∃⁰ (.rel (Sum.inl Language.Set.Rel.eq) ![#0, #0])
  have hSat (X : V) : setWithPredModelsSentence X A σ ↔ IsNonempty X := by
    simp only [setWithPredModelsSentence, σ, evalInSetWithPred_exs, evalInSetWithPred_rel_eq,
      Semiterm.val_bvar, Matrix.cons_val_zero]
    exact ⟨fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx, trivial⟩⟩
  exact (hSat H).mp ((hH.setWithPredModelsSentence_iff σ).mpr ((hSat M).mpr hNe))

/-- In an `ℒₛₑₜP`-elementary collapse of a transitive set, ordinalhood is both preserved
and reflected. -/
theorem IsPredElementarySubset.collapseMap_isOrdinal_iff {H M A x : V}
    (hH : IsPredElementarySubset H M A) (hM : IsTransitive M) (hx : x ∈ H) :
    IsOrdinal (setMembershipCollapseMap H x) ↔ IsOrdinal x := by
  have hExt := hH.isExtensional hM
  have hIso := setMembershipCollapse_isClassMembershipIso H hExt
  have hp : setMembershipCollapseMap H x ∈ setMembershipCollapse H := hIso.mapsTo x hx
  have h := hH.collapse_evalInSetWithPred_iff hM (liftSetPred IsOrdinal.dfn) ![x]
    (Fin.cases hx (fun j ↦ Fin.elim0 j))
  have hVec : setMembershipCollapseMap H ∘ ![x] = ![setMembershipCollapseMap H x] := by
    funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hVec] at h
  have hL : evalInSetWithPred M A ![x] Empty.elim (liftSetPred IsOrdinal.dfn) ↔ IsOrdinal x := by
    rw [(liftSetPred_bounded isOrdinal_membershipBounded).evalInSetWithPred_iff (A := A) hM
      ![x] Empty.elim (Fin.cases (hH.1 x hx) (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j),
      evalAmbientWithPred_liftSetPred]
    simp [IsOrdinal.defined.iff]
  have hR : evalInSetWithPred (setMembershipCollapse H) (collapsePredImage H A)
      ![setMembershipCollapseMap H x] Empty.elim (liftSetPred IsOrdinal.dfn) ↔
      IsOrdinal (setMembershipCollapseMap H x) := by
    rw [(liftSetPred_bounded isOrdinal_membershipBounded).evalInSetWithPred_iff
      (A := collapsePredImage H A) (setMembershipCollapse_isTransitive H)
      ![setMembershipCollapseMap H x] Empty.elim (Fin.cases hp (fun j ↦ Fin.elim0 j))
      (fun j ↦ nomatch j), evalAmbientWithPred_liftSetPred]
    simp [IsOrdinal.defined.iff]
  exact (hR.symm.trans (h.symm.trans hL))

/-- The ordinal height of the collapse of an `ℒₛₑₜP`-elementary subset of a transitive set
cannot exceed any ordinal bounding all ordinals of the ambient set. -/
theorem IsPredElementarySubset.collapse_ordinalPart_subset {H M A α : V}
    (hH : IsPredElementarySubset H M A) (hM : IsTransitive M) (hα : IsOrdinal α)
    (hBound : ∀ x ∈ M, IsOrdinal x → x ∈ α) :
    ordinalPart (setMembershipCollapse H) ⊆ α := by
  intro β hβ
  obtain ⟨hβC, hβOrd⟩ := mem_ordinalPart.mp hβ
  obtain ⟨x, hxH, hEq⟩ := mem_setMembershipCollapse.mp hβC
  have hxOrd := (hH.collapseMap_isOrdinal_iff hM hxH).mp (hEq.symm ▸ hβOrd)
  have hxα := hBound x (hH.1 x hxH) hxOrd
  have hSub : β ⊆ x := hEq ▸ setMembershipCollapseMap_subset_of_isOrdinal hxH hxOrd
  letI := hβOrd
  letI := hxOrd
  rcases IsOrdinal.subset_iff.mp hSub with hβx | hβx
  · exact hβx ▸ hxα
  · exact hα.transitive x hxα β hβx

/-- **Condensation Lemma for `L[A]` (General Form):**
For any limit ordinal `δ` and any `ℒₛₑₜP`-elementary subset `H ≺ (L_δ[A], ∈, A ∩ L_δ[A])`,
the Mostowski collapse of `H` equals `L_β[collapsePredImage H A]` for a limit ordinal `β ⊆ δ`. -/
theorem relativeConstructible_condensation {A δ H : V}
    (hδ : IsLimitOrdinal δ)
    (hH : IsPredElementarySubset H (relativeConstructibleHierarchy A δ) A) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧
      setMembershipCollapse H = relativeConstructibleHierarchy (collapsePredImage H A) β := by
  have hMTrans := relativeConstructibleHierarchy_isTransitive A hδ.1
  have hMNe : IsNonempty (relativeConstructibleHierarchy A δ) :=
    ⟨(0 : V), ordinal_subset_relativeConstructibleHierarchy A hδ.1 0
      (hδ.omega_subset 0 zero_mem_ω)⟩
  have hMSat : setWithPredModelsSentence (relativeConstructibleHierarchy A δ) A
      relativeConstructibleLimitSentence :=
    (setWithPredModelsSentence_relativeConstructibleLimitSentence_iff A hMTrans hMNe).mpr
      ⟨δ, hδ, rfl⟩
  have hCSat : setWithPredModelsSentence (setMembershipCollapse H) (collapsePredImage H A)
      relativeConstructibleLimitSentence :=
    (hH.collapse_setWithPredModelsSentence_iff hMTrans relativeConstructibleLimitSentence).mp hMSat
  have hHNe : IsNonempty H := hH.isNonempty_of_isNonempty hMNe
  have hCNe : IsNonempty (setMembershipCollapse H) := by
    obtain ⟨x, hx⟩ := hHNe
    exact ⟨setMembershipCollapseMap H x, mem_setMembershipCollapse.mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨β, hβLim, hCEq⟩ :=
    (setWithPredModelsSentence_relativeConstructibleLimitSentence_iff
      (collapsePredImage H A) (setMembershipCollapse_isTransitive H) hCNe).mp hCSat
  have hβSub : β ⊆ δ := by
    have hOrdPart : ordinalPart (setMembershipCollapse H) = β := by
      rw [hCEq]
      exact ordinalPart_relativeConstructibleHierarchy (collapsePredImage H A) hβLim.1
    rw [← hOrdPart]
    exact hH.collapse_ordinalPart_subset hMTrans hδ.1 fun x hxM hxOrd ↦
      (ordinal_mem_relativeConstructibleHierarchy_iff A hδ.1 hxOrd).mp hxM
  exact ⟨β, hβLim, hβSub, hCEq⟩

/-- **Condensation Lemma for `L[A]` (Fixed-Predicate Form):**
Whenever `H ≺ (L_δ[A], ∈, A ∩ L_δ[A])` contains a transitive set `T` with `A ⊆ T`,
the collapse fixes `A` pointwise and collapses `H` to `L_β[A]` for a limit ordinal `β ⊆ δ`. -/
theorem relativeConstructible_condensation_of_transitive_subset {A δ H T : V}
    (hδ : IsLimitOrdinal δ)
    (hH : IsPredElementarySubset H (relativeConstructibleHierarchy A δ) A)
    (hT : IsTransitive T) (hTH : T ⊆ H) (hAT : A ⊆ T) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧
      setMembershipCollapse H = relativeConstructibleHierarchy A β := by
  obtain ⟨β, hβLim, hβSub, hCEq⟩ := relativeConstructible_condensation hδ hH
  rw [collapsePredImage_eq_self_of_transitive_subset hT hTH hAT] at hCEq
  exact ⟨β, hβLim, hβSub, hCEq⟩

/-- A small `ℒₛₑₜP`-elementary subset of a limit stage `L_δ[A]` containing a transitive
superset of `A` collapses to `L_β[A]` for a limit ordinal `β ∈ hartogs K`. -/
theorem IsPredElementarySubset.exists_collapse_stage_mem_hartogs {A δ H K T : V}
    (hH : IsPredElementarySubset H (relativeConstructibleHierarchy A δ) A)
    (hδ : IsLimitOrdinal δ) (hSize : H ≤# K)
    (hT : IsTransitive T) (hTH : T ⊆ H) (hAT : A ⊆ T) :
    ∃ β ∈ hartogs K, IsLimitOrdinal β ∧
      setMembershipCollapse H = relativeConstructibleHierarchy A β := by
  obtain ⟨β, hβLim, _, hCEq⟩ :=
    relativeConstructible_condensation_of_transitive_subset hδ hH hT hTH hAT
  have hCardEq := setMembershipCollapse_cardEQ
    (hH.isExtensional (relativeConstructibleHierarchy_isTransitive A hδ.1))
  rw [hCEq] at hCardEq
  have hBound : β ≤# K :=
    (cardLE_of_subset (ordinal_subset_relativeConstructibleHierarchy A hβLim.1)).trans
      (hCardEq.ge.trans hSize)
  exact ⟨β, hβLim.1.mem_hartogs_of_cardLE hBound, hβLim, hCEq⟩

end LO.FirstOrder.SetTheory
