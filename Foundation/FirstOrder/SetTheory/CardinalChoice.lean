module

public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Cardinal bounds and successor regularity under choice

All functions and selections below are internal sets. In particular, a uniform
family of injections is obtained from one object-level choice function, not by
choosing separately in the Lean metatheory. A uniform bound on member sizes is
used instead of assuming that a maximum member cardinality exists.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A surjection from a well-orderable set has an injective right inverse:
select the least point in each fiber. -/
lemma IsWellOrderOn.cardLE_of_surjective {R f X Y : V} (hR : IsWellOrderOn R X)
    (hf : f ∈ Y ^ X) (hOnto : range f = Y) : Y ≤# X := by
  let g : V := {p ∈ Y ×ˢ X ; ⟨kpair.π₂ p, kpair.π₁ p⟩ₖ ∈ f ∧
    ∀ z ∈ X, ⟨z, kpair.π₁ p⟩ₖ ∈ f → z = kpair.π₂ p ∨ ⟨kpair.π₂ p, z⟩ₖ ∈ R}
  have hPair : ∀ y x : V, ⟨y, x⟩ₖ ∈ g ↔ y ∈ Y ∧ x ∈ X ∧ ⟨x, y⟩ₖ ∈ f ∧
      ∀ z ∈ X, ⟨z, y⟩ₖ ∈ f → z = x ∨ ⟨x, z⟩ₖ ∈ R := by
    intro y x
    simp [g, and_assoc]
  have hg : g ∈ X ^ Y := by
    apply mem_function.intro sep_subset
    intro y hy
    let A : V := {x ∈ X ; ⟨x, y⟩ₖ ∈ f}
    have hA : A ≠ ∅ := by
      have hyR : y ∈ range f := hOnto.symm ▸ hy
      rcases mem_range_iff.mp hyR with ⟨x, hxy⟩
      apply ne_empty_iff_isNonempty.mpr
      exact ⟨x, mem_sep_iff.mpr ⟨(mem_of_mem_functions hf hxy).1, hxy⟩⟩
    rcases hR.2 A sep_subset hA with ⟨x, hx⟩
    have hxSpec := mem_sep_iff.mp hx.1
    refine ⟨x, (hPair y x).mpr ⟨hy, hxSpec.1, hxSpec.2,
      fun z hz hzy ↦ hx.2 z (mem_sep_iff.mpr ⟨hz, hzy⟩)⟩, ?_⟩
    intro z hz
    have hzSpec := (hPair y z).mp hz
    apply IsLeastOf.unique hR.1 (show A ⊆ X from sep_subset) _ hx
    exact ⟨mem_sep_iff.mpr ⟨hzSpec.2.1, hzSpec.2.2.1⟩,
      fun a ha ↦ hzSpec.2.2.2 a (mem_sep_iff.mp ha).1 (mem_sep_iff.mp ha).2⟩
  refine ⟨g, hg, ?_⟩
  intro y z x hyx hzx
  letI : IsFunction f := IsFunction.of_mem hf
  exact IsFunction.unique ((hPair y x).mp hyx).2.2.1 ((hPair z x).mp hzx).2.2.1

lemma HasWellOrdering.cardLE_of_surjective (hWO : HasWellOrdering V)
    {f X Y : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y) : Y ≤# X := by
  rcases hWO X with ⟨R, hR⟩
  exact hR.cardLE_of_surjective hf hOnto

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

lemma CardLE.prod {X X' Y Y' : V} (hX : X ≤# X') (hY : Y ≤# Y') :
    X ×ˢ Y ≤# X' ×ˢ Y' := by
  rcases hX with ⟨f, hf, hfInj⟩
  rcases hY with ⟨g, hg, hgInj⟩
  have hXE : X ≋ range f := CardEQ.of_bijective
    ⟨mem_function_range_of_mem_function hf, hfInj, rfl⟩
  have hYE : Y ≋ range g := CardEQ.of_bijective
    ⟨mem_function_range_of_mem_function hg, hgInj, rfl⟩
  exact (hXE.prod hYE).le.trans (cardLE_of_subset
    (prod_subset_prod_of_subset (range_subset_of_mem_function hf) (range_subset_of_mem_function hg)))

lemma HasChoice.cardLE_of_surjective (hAC : HasChoice V)
    {f X Y : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y) : Y ≤# X :=
  hAC.hasWellOrdering.cardLE_of_surjective hf hOnto

lemma HasChoice.range_cardLE (hAC : HasChoice V) {f X Y : V} (hf : f ∈ Y ^ X) :
    range f ≤# X := hAC.cardLE_of_surjective (mem_function_range_of_mem_function hf) rfl

lemma HasChoice.exists_isCardinal_cardEQ (hAC : HasChoice V) (X : V) :
    ∃ κ, IsCardinal κ ∧ κ ≋ X := by
  rcases hAC.hasWellOrdering X with ⟨R, hR⟩
  exact exists_isCardinal_cardEQ_of_wellOrderOn hR

lemma HasChoice.card_spec (hAC : HasChoice V) (X : V) : IsCardinal (card X) ∧ card X ≋ X :=
  SetTheory.card_spec (hAC.exists_isCardinal_cardEQ X)

/-- The set of all injections from `A` into a fixed size bound `K`. -/
noncomputable def injectionCandidates (K A : V) : V := {f ∈ K ^ A ; Injective f}

def injectionCandidates.dfn : Semisentence ℒₛₑₜ 3 := f“C K A.
  ∀ f, f ∈ C ↔ f ∈ !function.dfn K A ∧ !Injective.dfn f”

instance injectionCandidates.defined : ℒₛₑₜ-function₂[V] injectionCandidates via injectionCandidates.dfn :=
  ⟨fun v ↦ by
    simp [injectionCandidates.dfn, injectionCandidates]; simp only [mem_ext_iff, mem_sep_iff]⟩
instance injectionCandidates.definable : ℒₛₑₜ-function₂[V] injectionCandidates :=
  injectionCandidates.defined.to_definable

omit [V ⊧ₘ* 𝗭𝗙] in
/-- One choice function simultaneously selects injections for the whole family.
Every candidate graph lies in the single set `℘ ((⋃ˢ H) ×ˢ K)`. -/
lemma HasChoice.exists_uniform_injections (hAC : HasChoice V) {H K : V}
    (hBound : ∀ A ∈ H, A ≤# K) :
    ∃ c : V, ∀ A ∈ H, c ‘ (injectionCandidates K A) ∈ K ^ A ∧
      Injective (c ‘ (injectionCandidates K A)) := by
  rcases hAC.exists_power_choiceFunction (℘ ((⋃ˢ H) ×ˢ K)) with ⟨c, _hcFun, hc⟩
  refine ⟨c, ?_⟩
  intro A hA
  have hSub : injectionCandidates K A ⊆ ℘ ((⋃ˢ H) ×ˢ K) := by
    intro f hf
    have hfFun := (mem_sep_iff.mp hf).1
    apply mem_power_iff.mpr
    exact subset_trans (subset_prod_of_mem_function hfFun)
      (prod_subset_prod_of_subset (subset_sUnion_of_mem hA) (subset_refl K))
  have hNe : IsNonempty (injectionCandidates K A) := by
    rcases hBound A hA with ⟨f, hf, hInj⟩
    exact ⟨f, mem_sep_iff.mpr ⟨hf, hInj⟩⟩
  exact mem_sep_iff.mp (hc _ hSub hNe)

/-- Enumerate a member by inverting its chosen injection. Unused indices map
to one fixed point of the union. This gives a total map on the full product. -/
noncomputable def unionEnumerationValue (c K x₀ p : V) : V := by
  classical
  let e := c ‘ (injectionCandidates K (kpair.π₁ p))
  exact if kpair.π₂ p ∈ range e then (inverse e) ‘ (kpair.π₂ p) else x₀

instance unionEnumerationValue_definable (c K x₀ : V) :
    ℒₛₑₜ-function₁[V] (unionEnumerationValue c K x₀) := by
  classical
  show ℒₛₑₜ-relation[V] (fun y p ↦ y = unionEnumerationValue c K x₀ p)
  have hEq : (fun y p ↦ y = unionEnumerationValue c K x₀ p) =
      (fun y p ↦
        (kpair.π₂ p ∈ range (c ‘ (injectionCandidates K (kpair.π₁ p))) ∧
          y = (inverse (c ‘ (injectionCandidates K (kpair.π₁ p)))) ‘ (kpair.π₂ p)) ∨
        (kpair.π₂ p ∉ range (c ‘ (injectionCandidates K (kpair.π₁ p))) ∧ y = x₀)) := by
    funext y p
    apply propext
    dsimp [unionEnumerationValue]
    split <;> simp_all
  rw [hEq]
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
/-- For a nonempty union there is a surjection from `H ×ˢ K` onto `⋃ˢ H`.
Nonemptiness is needed only for padding unused indices of the product. -/
lemma HasChoice.exists_union_surjection (hAC : HasChoice V) {H K : V}
    (hBound : ∀ A ∈ H, A ≤# K) (hNe : IsNonempty (⋃ˢ H)) :
    ∃ f ∈ (⋃ˢ H) ^ (H ×ˢ K), range f = ⋃ˢ H := by
  rcases hAC.exists_uniform_injections hBound with ⟨c, hc⟩
  rcases hNe with ⟨x₀, hx₀⟩
  let F := unionEnumerationValue c K x₀
  have hValues : ∀ p ∈ H ×ˢ K, F p ∈ ⋃ˢ H := by
    intro p hp
    rcases mem_prod_iff.mp hp with ⟨A, hA, i, _hi, rfl⟩
    have he := hc A hA
    have hInv := inverse_mem_function_of_mem_function_of_injective he.1 he.2
    by_cases hiR : i ∈ range (c ‘ (injectionCandidates K A))
    · have hv := range_subset_of_mem_function hInv _ (value_mem_range hInv hiR)
      simpa [F, unionEnumerationValue, hiR] using mem_sUnion_iff.mpr ⟨A, hA, hv⟩
    · simpa [F, unionEnumerationValue, hiR] using hx₀
  rcases graph_exists_mem_function_of_definableFunction (H ×ˢ K) (⋃ˢ H) F
    (by dsimp [F]; infer_instance) hValues with ⟨f, hf, hGraph⟩
  refine ⟨f, hf, subset_antisymm (range_subset_of_mem_function hf) ?_⟩
  intro x hx
  rcases mem_sUnion_iff.mp hx with ⟨A, hA, hxA⟩
  have he := hc A hA
  rcases exists_of_mem_function he.1 x hxA with ⟨i, hi, hxi⟩
  have hiR := mem_range_of_kpair_mem hxi
  have hInv := inverse_mem_function_of_mem_function_of_injective he.1 he.2
  have hVal := value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hxi)
  have hF : F ⟨A, i⟩ₖ = x := by simp [F, unionEnumerationValue, hiR, hVal]
  exact mem_range_of_kpair_mem ((hGraph _ (kpair_mem_iff.mpr ⟨hA, hi⟩) x).mpr hF.symm)

/-- Union bound for any uniform size bound, including empty families and
families of empty sets. -/
lemma HasChoice.sUnion_cardLE_prod (hAC : HasChoice V) {H K : V}
    (hBound : ∀ A ∈ H, A ≤# K) : ⋃ˢ H ≤# H ×ˢ K := by
  by_cases hNe : IsNonempty (⋃ˢ H)
  · rcases hAC.exists_union_surjection hBound hNe with ⟨f, hf, hOnto⟩
    exact hAC.cardLE_of_surjective hf hOnto
  · have hEmpty : ⋃ˢ H = ∅ := by
      by_contra hn
      exact hNe (ne_empty_iff_isNonempty.mp hn)
    rw [hEmpty]
    exact cardLE_empty _

/-- At most `κ` sets of size at most an infinite cardinal `κ` have union
of size at most `κ`. -/
lemma HasChoice.sUnion_cardLE_of_bound (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hH : H ≤# κ) (hBound : ∀ A ∈ H, A ≤# κ) : ⋃ˢ H ≤# κ :=
  (hAC.sUnion_cardLE_prod hBound).trans ((hH.prod (CardLE.refl κ)).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le)

/-- The cardinal-valued union inequality `|⋃ H| ≤ |H| · κ`.
Any common bound on the member cardinalities can be used for `κ`. -/
lemma HasChoice.card_sUnion_subset_cardMul (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hBound : ∀ A ∈ H, card A ⊆ κ) :
    card (⋃ˢ H) ⊆ cardMul (card H) κ := by
  have hU := hAC.card_spec (⋃ˢ H)
  have hH := hAC.card_spec H
  have hM := cardMul_spec_of_isOrdinal hH.1.1 hκ.1
  apply (cardLE_iff_subset_of_isCardinal hU.1 hM.1).mp
  apply hU.2.le.trans
  apply (hAC.sUnion_cardLE_prod (K := κ) (fun A hA ↦
    (hAC.card_spec A).2.ge.trans (cardLE_of_subset (hBound A hA)))).trans
  exact (hH.2.ge.prod (CardLE.refl κ)).trans hM.2.ge

/-- All ordinals below Hartogs' ordinal inject into the original set. -/
lemma cardLE_of_mem_hartogs {α X : V} (hα : α ∈ hartogs X) : α ≤# X := by
  by_contra hNo
  have hSub := hartogs_least X α ((hartogs_isOrdinal X).of_mem hα) hNo
  exact mem_irrefl α (hSub α hα)

/-- Under choice, a set smaller than `κ⁺` has size at most `κ`. -/
lemma HasChoice.cardLE_of_cardLT_hartogs (hAC : HasChoice V) {A κ : V}
    (hSmall : A <# hartogs κ) : A ≤# κ := by
  have hA := hAC.card_spec A
  by_contra hNo
  have hCardNo : ¬ card A ≤# κ := fun h ↦ hNo (hA.2.ge.trans h)
  have hSub := hartogs_least κ (card A) hA.1.1 hCardNo
  exact hSmall.2 ((cardLE_of_subset hSub).trans hA.2.le)

/-- A successor of an infinite cardinal cannot be covered by at most `κ`
sets each of cardinality at most `κ`. -/
lemma HasChoice.not_sUnion_eq_hartogs (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hH : H ≤# κ) (hBound : ∀ A ∈ H, A ≤# κ) : ⋃ˢ H ≠ hartogs κ := by
  intro hEq
  have hU := hAC.sUnion_cardLE_of_bound hκ hωκ hH hBound
  exact hartogs_not_cardLE κ (hEq ▸ hU)

lemma HasChoice.not_smallCoveringFunction_hartogs (hAC : HasChoice V) {κ α f : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hα : α ≤# κ) :
    ¬ IsSmallCoveringFunction f α (hartogs κ) := by
  intro hf
  exact hAC.not_sUnion_eq_hartogs hκ hωκ ((hAC.range_cardLE hf.1).trans hα)
    (fun A hA ↦ hAC.cardLE_of_cardLT_hartogs (hf.2.1 A hA)) hf.2.2

/-- The covering number of an infinite successor cardinal is itself. -/
lemma HasChoice.coveringNumber_hartogs_eq (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    coveringNumber (hartogs κ) = hartogs κ := by
  have hθ := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωθ : (ω : V) ⊆ hartogs κ := subset_trans hωκ (hθ.1.1.transitive κ hθ.2.1)
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hθ.1 hωθ
  have hHas := hasSmallCoveringFunction_of_isCardinal_of_ω_subset hθ.1 hωθ
  have hSub : coveringNumber (hartogs κ) ⊆ hartogs κ :=
    subset_trans (coveringNumber_subset_cofinality_of_isCardinal_of_ω_subset hθ.1 hωθ)
      (cofinality_subset_of_isLimitOrdinal hLim)
  letI : IsOrdinal (hartogs κ) := hθ.1.1
  letI : IsOrdinal (coveringNumber (hartogs κ)) := coveringNumber_isOrdinal hHas
  rcases IsOrdinal.subset_iff.mp hSub with heq | hlt
  · exact heq
  · rcases coveringNumber_hasFunction hHas with ⟨f, hf⟩
    exact (hAC.not_smallCoveringFunction_hartogs hκ hωκ (cardLE_of_mem_hartogs hlt) hf).elim

/-- Every successor of an infinite cardinal is regular under AC. Here
`hartogs κ` is the successor cardinal, not the ordinal successor `succ κ`. -/
theorem HasChoice.hartogs_isRegular (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : IsRegular (hartogs κ) := by
  have hθ := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωθ : (ω : V) ⊆ hartogs κ := subset_trans hωκ (hθ.1.1.transitive κ hθ.2.1)
  change cofinality (hartogs κ) = hartogs κ
  rw [← coveringNumber_eq_cofinality_of_isCardinal_of_ω_subset hθ.1 hωθ]
  exact hAC.coveringNumber_hartogs_eq hκ hωκ

lemma omega_subset_alephValue {α : V} (hα : IsOrdinal α) : (ω : V) ⊆ alephValue α := by
  letI : IsOrdinal α := hα
  rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with hPos | hZero | hNeg
  · have hω : (ω : V) ∈ alephValue α := by
      simpa using alephValue_strictIncreasing hα hPos
    exact (alephValue_isOrdinal hα).transitive _ hω
  · simp [← hZero]
  · exfalso
    simpa [zero_def] using hNeg

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

lemma cardLE_of_surjective_of_choice {f X Y : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y) :
    Y ≤# X := (models_AC_iff.mp inferInstance).cardLE_of_surjective hf hOnto

lemma sUnion_cardLE_prod_of_choice {H K : V} (hBound : ∀ A ∈ H, A ≤# K) :
    ⋃ˢ H ≤# H ×ˢ K := (models_AC_iff.mp inferInstance).sUnion_cardLE_prod hBound

theorem isRegular_hartogs_of_choice {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsRegular (hartogs κ) := (models_AC_iff.mp inferInstance).hartogs_isRegular hκ hωκ

/-- In particular, `ℵ_(α+1)` is regular for every ordinal `α`. -/
theorem isRegular_alephValue_succ_of_choice {α : V} (hα : IsOrdinal α) :
    IsRegular (alephValue (succ α)) := by
  rw [alephValue_succ α hα]
  exact isRegular_hartogs_of_choice (alephValue_isCardinal hα) (omega_subset_alephValue hα)

end ZFC

end ZF
end LO.FirstOrder.SetTheory
