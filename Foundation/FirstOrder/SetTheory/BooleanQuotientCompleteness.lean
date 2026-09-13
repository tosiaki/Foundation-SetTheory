module

public import Foundation.FirstOrder.SetTheory.BooleanCompleteness
public import Foundation.FirstOrder.SetTheory.BooleanQuotient

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Images of well-orderably small domains are small in ZF; no choice of
representatives is needed because least preimages can be used. -/
theorem range_cardLT_of_domain_cardLT {f X Y κ : V} (hκ : IsCardinal κ)
    (hf : f ∈ Y ^ X) (hX : X <# κ) : range f <# κ := by
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hX.1
  have hle := hR.cardLE_of_surjective (mem_function_range_of_mem_function hf) rfl
  exact ⟨hle.trans hX.1, fun hBack ↦ hX.2 (hBack.trans hle)⟩

/-- The dual arbitrary distributive law: subtracting a meet from a fixed
element gives the join of the corresponding differences. -/
theorem IsBooleanAlgebraOn.booleanMeet_difference_image {B j m c z o H a b g : V}
    (h : IsBooleanAlgebraOn B j m c z o) (hHB : H ⊆ B)
    (ha : IsBooleanMeet B m c z H a) (hb : b ∈ B)
    (hg : g ∈ B ^ H) (hgv : ∀ x ∈ H, g ‘ x = booleanDifference m c b x) :
    IsBooleanJoin B m c z (range g) (booleanDifference m c b a) := by
  letI := h.carrierAlgebra
  refine ⟨⟨h.difference_mem hb ha.1.1, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := function_range_preimage hg hy
    rw [hgv x hx]
    change (⟨b, hb⟩ : {x : V // x ∈ B}) ⊓ (⟨x, hHB x hx⟩ : {x : V // x ∈ B})ᶜ ≤
      (⟨b, hb⟩ : {x : V // x ∈ B}) ⊓ (⟨a, ha.1.1⟩ : {x : V // x ∈ B})ᶜ
    exact sdiff_le_sdiff_left (c := (⟨b, hb⟩ : {x : V // x ∈ B}))
      (show (⟨a, ha.1.1⟩ : {x : V // x ∈ B}) ≤ ⟨x, hHB x hx⟩ from ha.1.2 x hx)
  · intro d hd
    apply (sdiff_le_comm (a := (⟨b, hb⟩ : {x : V // x ∈ B}))
      (b := ⟨a, ha.1.1⟩) (c := ⟨d, hd.1⟩)).mpr
    apply ha.2 _ ⟨h.difference_mem hb hd.1, ?_⟩
    intro x hx
    apply (sdiff_le_comm (a := (⟨b, hb⟩ : {x : V // x ∈ B}))
      (b := ⟨d, hd.1⟩) (c := ⟨x, hHB x hx⟩)).mpr
    change ⟨booleanDifference m c b x, d⟩ₖ ∈ booleanOrder B m c z
    rw [← hgv x hx]
    exact hd.2 _ (value_mem_range hg hx)

namespace IsBooleanHomomorphism
variable {f B D j m c z o J M C Z O κ : V}
variable (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
variable (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O)
include hf hB hD

theorem difference_mem_kernel_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    booleanDifference m c a b ∈ booleanKernel f B Z ↔
      ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z := by
  rw [mem_booleanKernel, mem_booleanOrder]
  have he : f ‘ (booleanDifference m c a b) = booleanDifference M C (f ‘ a) (f ‘ b) := by
    unfold booleanDifference
    rw [hf.map_meet ha (hB.compl_mem hb), hf.map_compl hb]
  simp only [hB.difference_mem ha hb, hf.value_mem ha, hf.value_mem hb, true_and, he]

/-- An onto homomorphism with a κ-complete kernel preserves each existing
join of a small family of source elements. This theorem is in ZF. -/
theorem preserves_small_join (hOnto : range f = D) (hκ : IsCardinal κ)
    (hI : IsCardinalCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o κ)
    {H s : V} (hHB : H ⊆ B) (hSmall : H <# κ) (hs : IsBooleanJoin B m c z H s) :
    IsBooleanJoin D M C Z (f “ H) (f ‘ s) := by
  refine ⟨⟨hf.value_mem hs.1.1, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hf.mem_function hay]
    exact hf.preserves_order hB hD (hHB a ha) hs.1.1 (hs.1.2 a ha)
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hOnto.symm ▸ hy.1)
    obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction H B
      (fun a ↦ booleanDifference m c a b) (by unfold booleanDifference; definability)
      (fun a ha ↦ hB.difference_mem (hHB a ha) hb)
    have hgv : ∀ a ∈ H, g ‘ a = booleanDifference m c a b :=
      fun a ha ↦ value_eq_of_kpair_mem hg ((hgg a ha _).mpr rfl)
    have hSub : range g ⊆ booleanKernel f B Z := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hg ht
      rw [hgv a ha, hf.difference_mem_kernel_iff hB hD (hHB a ha) hb]
      obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function hf.mem_function a (hHB a ha)
      have he := value_eq_of_kpair_mem hf.mem_function hv
      apply hy.2
      exact mem_image_iff.mpr ⟨a, ha, he.symm ▸ hv⟩
    exact (hf.difference_mem_kernel_iff hB hD hs.1.1 hb).mp
      (hI.2 _ hSub (range_cardLT_of_domain_cardLT hκ hg hSmall) _
        (hB.booleanJoin_difference_image hHB hs hb hg hgv))

/-- Small meets of representatives are preserved without object-level AC. -/
theorem preserves_small_meet (hOnto : range f = D) (hκ : IsCardinal κ)
    (hI : IsCardinalCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o κ)
    {H s : V} (hHB : H ⊆ B) (hSmall : H <# κ) (hs : IsBooleanMeet B m c z H s) :
    IsBooleanMeet D M C Z (f “ H) (f ‘ s) := by
  refine ⟨⟨hf.value_mem hs.1.1, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hf.mem_function hay]
    exact hf.preserves_order hB hD hs.1.1 (hHB a ha) (hs.1.2 a ha)
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hOnto.symm ▸ hy.1)
    obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction H B
      (fun a ↦ booleanDifference m c b a) (by unfold booleanDifference; definability)
      (fun a ha ↦ hB.difference_mem hb (hHB a ha))
    have hgv : ∀ a ∈ H, g ‘ a = booleanDifference m c b a :=
      fun a ha ↦ value_eq_of_kpair_mem hg ((hgg a ha _).mpr rfl)
    have hSub : range g ⊆ booleanKernel f B Z := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hg ht
      rw [hgv a ha, hf.difference_mem_kernel_iff hB hD hb (hHB a ha)]
      obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function hf.mem_function a (hHB a ha)
      have he := value_eq_of_kpair_mem hf.mem_function hv
      apply hy.2
      exact mem_image_iff.mpr ⟨a, ha, he.symm ▸ hv⟩
    exact (hf.difference_mem_kernel_iff hB hD hb hs.1.1).mp
      (hI.2 _ hSub (range_cardLT_of_domain_cardLT hκ hg hSmall) _
        (hB.booleanMeet_difference_image hHB hs hb hg hgv))

end IsBooleanHomomorphism

/-- Choice-free quotient construction preserving all existing small joins
and meets of source representatives. Completeness of the whole quotient
is deliberately not asserted here. -/
theorem IsCardinalCompleteBooleanIdealOn.quotient_preserving_bounds
    {I B j m c z o κ : V} (hI : IsCardinalCompleteBooleanIdealOn I B j m c z o κ)
    (hB : IsBooleanAlgebraOn B j m c z o) (hκ : IsCardinal κ) :
    let R := booleanIdealRelation I B j m c
    let Q := booleanQuotient I B j m c
    ∃ J M C π,
      IsBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) ∧
      IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) ∧
      range π = Q ∧ (∀ a ∈ B, π ‘ a = eqClass R B a) ∧
      booleanKernel π B (eqClass R B z) = I ∧
      ∀ H, H ⊆ B → H <# κ → ∀ s,
        (IsBooleanJoin B m c z H s → IsBooleanJoin Q M C (eqClass R B z) (π “ H) (π ‘ s)) ∧
        (IsBooleanMeet B m c z H s → IsBooleanMeet Q M C (eqClass R B z) (π “ H) (π ‘ s)) := by
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer⟩ := hB.quotient_exists hI.1
  refine ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer, ?_⟩
  intro H hHB hSmall s
  exact ⟨hπ.preserves_small_join hB hQ hOnto hκ (hKer.symm ▸ hI) hHB hSmall,
    hπ.preserves_small_meet hB hQ hOnto hκ (hKer.symm ▸ hI) hHB hSmall⟩

/-- Object-level AC supplies one set-coded section of an onto function. -/
theorem HasChoice.exists_function_section (hAC : HasChoice V) {f X Y : V}
    (hf : f ∈ Y ^ X) (hOnto : range f = Y) :
    ∃ g, g ∈ X ^ Y ∧ ∀ y ∈ Y, f ‘ (g ‘ y) = y := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction X
  let fiber : V → V := fun y ↦ {x ∈ X ; f ‘ x = y}
  have hFiber : ∀ y ∈ Y, c ‘ (fiber y) ∈ fiber y := by
    intro y hy
    apply hc _ sep_subset
    obtain ⟨x, hx, hxy⟩ := function_range_preimage hf (hOnto.symm ▸ hy)
    exact ⟨x, mem_sep_iff.mpr ⟨hx, hxy⟩⟩
  letI hFiberDef : ℒₛₑₜ-function₁[V] fiber := by
    have hd : ℒₛₑₜ-relation[V] (fun A y : V ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ f ‘ x = y) := by
      definability
    apply hd.of_iff
    intro v
    change v 0 = fiber (v 1) ↔ _
    simp only [mem_ext_iff, fiber, mem_sep_iff]
  have hDef : ℒₛₑₜ-function₁[V] (fun y ↦ c ‘ (fiber y)) := by
    definability
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction Y X
    (fun y ↦ c ‘ (fiber y)) hDef (fun y hy ↦ (mem_sep_iff.mp (hFiber y hy)).1)
  refine ⟨g, hg, ?_⟩
  intro y hy
  rw [value_eq_of_kpair_mem hg ((hgg y hy _).mpr rfl)]
  exact (mem_sep_iff.mp (hFiber y hy)).2

/-- The additional choice step: lift a small family in the codomain to a
small family in the domain. All witnesses here are internal sets. -/
theorem HasChoice.exists_small_preimage (hAC : HasChoice V) {f X Y H κ : V}
    (hf : f ∈ Y ^ X) (hOnto : range f = Y) (hHY : H ⊆ Y) (hH : H <# κ) :
    ∃ A, A ⊆ X ∧ A <# κ ∧ (f “ A) = H := by
  obtain ⟨g, hg, hgf⟩ := hAC.exists_function_section hf hOnto
  have hgH := restrict_mem_function_of_mapsTo hg hHY
    (fun y hy ↦ (range_subset_of_mem_function hg) _ (value_mem_range hg (hHY y hy)))
  have hle : (g “ H) ≤# H := hAC.range_cardLE hgH
  refine ⟨g “ H, image_subset_of_mem_function hg,
    ⟨hle.trans hH.1, fun hBack ↦ hH.2 (hBack.trans hle)⟩, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨t, ht, htx⟩ := mem_image_iff.mp hx
    have htxv := value_eq_of_kpair_mem hg htx
    have hxyv := value_eq_of_kpair_mem hf hxy
    have he : y = t := hxyv.symm.trans ((congrArg (fun x ↦ f ‘ x) htxv.symm).trans (hgf t (hHY t ht)))
    exact he.symm ▸ ht
  · intro hy
    obtain ⟨x, hx, _⟩ := exists_unique_of_mem_function hg y (hHY y hy)
    have hxv := value_eq_of_kpair_mem hg hx
    have hxX := (mem_of_mem_functions hg hx).2
    obtain ⟨t, ht, _⟩ := exists_unique_of_mem_function hf x hxX
    have htv := value_eq_of_kpair_mem hf ht
    have he : t = y := htv.symm.trans ((congrArg (fun x ↦ f ‘ x) hxv.symm).trans (hgf y (hHY y hy)))
    exact mem_image_iff.mpr ⟨x, mem_image_iff.mpr ⟨y, hy, hx⟩, he ▸ ht⟩

/-- A small-complete algebra modulo a small-complete kernel has a
small-complete homomorphic image, using AC only to lift families. -/
theorem IsBooleanHomomorphism.cardinalComplete_of_surjective
    {f B D j m c z o J M C Z O κ : V}
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hAC : HasChoice V) (hκ : IsCardinal κ)
    (hB : IsCardinalCompleteBooleanAlgebraOn B j m c z o κ)
    (hD : IsBooleanAlgebraOn D J M C Z O) (hOnto : range f = D)
    (hI : IsCardinalCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o κ) :
    IsCardinalCompleteBooleanAlgebraOn D J M C Z O κ := by
  refine ⟨hD, ?_⟩
  intro H hHD hSmall
  obtain ⟨A, hAB, hASmall, hAH⟩ := hAC.exists_small_preimage hf.mem_function hOnto hHD hSmall
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hB.2 A hAB hASmall
  exact ⟨⟨f ‘ s, hAH ▸ hf.preserves_small_join hB.1 hD hOnto hκ hI hAB hASmall hs⟩,
    ⟨f ‘ t, hAH ▸ hf.preserves_small_meet hB.1 hD hOnto hκ hI hAB hASmall ht⟩⟩

/-- The κ-complete quotient theorem under object-level AC, with the
canonical map and its kernel retained in the conclusion. -/
theorem IsCardinalCompleteBooleanAlgebraOn.quotient_exists
    {I B j m c z o κ : V} (hB : IsCardinalCompleteBooleanAlgebraOn B j m c z o κ)
    (hAC : HasChoice V) (hκ : IsCardinal κ)
    (hI : IsCardinalCompleteBooleanIdealOn I B j m c z o κ) :
    let R := booleanIdealRelation I B j m c
    let Q := booleanQuotient I B j m c
    ∃ J M C π,
      IsCardinalCompleteBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) κ ∧
      IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) ∧
      range π = Q ∧ (∀ a ∈ B, π ‘ a = eqClass R B a) ∧
      booleanKernel π B (eqClass R B z) = I := by
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer⟩ := hB.1.quotient_exists hI.1
  exact ⟨J, M, C, π,
    hπ.cardinalComplete_of_surjective hAC hκ hB hQ hOnto (hKer.symm ▸ hI),
    hπ, hOnto, hVal, hKer⟩

end LO.FirstOrder.SetTheory
