module

public import Foundation.FirstOrder.SetTheory.MonotoneClubMap

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def finiteClubStageValues (r C s : V) : V :=
  sep C (fun b ↦ ∃ n ∈ (ω : V), b = (r ‘ n) ‘ s) (by definability)

@[simp] theorem mem_finiteClubStageValues {r C s b : V} :
    b ∈ finiteClubStageValues r C s ↔ b ∈ C ∧ ∃ n ∈ (ω : V), b = (r ‘ n) ‘ s := mem_sep_iff

instance finiteClubStageValues.definable : ℒₛₑₜ-function₃[V] finiteClubStageValues := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B r C s ↦ ∀ b, b ∈ B ↔
      b ∈ C ∧ ∃ n ∈ (ω : V), b = (r ‘ n) ‘ s) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteClubStageValues (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_finiteClubStageValues]

private theorem finiteClubStep_definable (q : V) :
    ℒₛₑₜ-function₂[V] (fun g s ↦ q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s)))) := by
  apply Language.DefinableFunction₂.comp (F := value)
  · exact Language.DefinableFunction.const q
  · apply Language.DefinableFunction₂.comp (F := Union.union)
    · exact Language.DefinableFunction.projection 1
    · apply Language.DefinableFunction₁.comp (F := sUnion)
      apply Language.DefinableFunction₂.comp (F := image)
      · exact Language.DefinableFunction.projection 0
      · exact Language.DefinableFunction₁.comp (F := finiteSubsets)
          (Language.DefinableFunction.projection 1)

/-- A monotone club-valued assignment covering every finite input. -/
theorem IsClubInSmallSubsets.exists_monotone_finite_map (hAC : HasChoice V) {C X κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) : ∃ f ∈ C ^ (finiteSubsets X),
      (∀ s ∈ finiteSubsets X, s ⊆ f ‘ s) ∧
      ∀ s ∈ finiteSubsets X, ∀ t ∈ finiteSubsets X, s ⊆ t → f ‘ s ⊆ f ‘ t := by
  let P := subsetsBelowCardinality X κ
  let I := finiteSubsets X
  have hIP : I ⊆ P := by
    intro s hs
    obtain ⟨hsX, hsFin⟩ := mem_finiteSubsets.mp hs
    exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr ⟨hsX,
      hsFin.cardLE_of_omega_subset (hκ.1.transitive _ hω),
      hsFin.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  obtain ⟨q, hq, hqCover⟩ := hAC.select_definable_relation P C (fun a b ↦ a ⊆ b)
    (by infer_instance) (fun a ha ↦ hC.2.2 a ha)
  letI := finiteClubStep_definable q
  have hqC (a : V) (ha : a ∈ P) : q ‘ a ∈ C :=
    range_subset_of_mem_function hq _ (value_mem_range hq ha)
  obtain ⟨g₀, hg₀, hg₀g⟩ := graph_exists_mem_function_of_definableFunction I C
    (fun s ↦ q ‘ s)
    (Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction.const q) (Language.DefinableFunction.projection 0))
    (fun s hs ↦ hqC s (hIP s hs))
  have hg₀v (s : V) (hs : s ∈ I) : g₀ ‘ s = q ‘ s :=
    value_eq_of_kpair_mem hg₀ ((hg₀g s hs _).mpr rfl)
  let Z := C ^ I
  have hArg (g s : V) (hg : g ∈ Z) (hs : s ∈ I) :
      s ∪ ⋃ˢ (image g (finiteSubsets s)) ∈ P :=
    finiteSubsetFunction_step_mem hAC hκ hr hω
      (mem_function_of_mem_function_of_subset hg hC.1.1) (hIP s hs)
  obtain ⟨Q, hQ, hQSpec⟩ := hAC.select_definable_relation Z Z
    (fun g h ↦ ∀ s ∈ I, h ‘ s = q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s)))) (by
      apply Language.Definable.all
      apply Language.Definable.imp
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const I) (Language.DefinableFunction.projection 0)
      · exact Language.DefinableRel.comp (P := Eq)
          (Language.DefinableFunction₂.comp (F := value)
            (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0))
          (Language.DefinableFunction₂.comp
            (F := fun g s ↦ q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s))))
            (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0))) (by
      intro g hg
      obtain ⟨h, hh, hhg⟩ := graph_exists_mem_function_of_definableFunction I C
        (fun s ↦ q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s))))
        (Language.DefinableFunction₂.comp
          (F := fun g s ↦ q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s))))
          (Language.DefinableFunction.const g) (Language.DefinableFunction.projection 0))
        (fun s hs ↦ hqC _ (hArg g s hg hs))
      exact ⟨h, hh, fun s hs ↦ value_eq_of_kpair_mem hh ((hhg s hs _).mpr rfl)⟩)
  obtain ⟨r, hrFun, hr0, hrs⟩ := exists_bounded_omega_iteration (fun g ↦ Q ‘ g)
    (Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction.const Q) (Language.DefinableFunction.projection 0))
    hg₀ (fun g hg ↦ range_subset_of_mem_function hQ _ (value_mem_range hQ hg))
  have hrn (n : V) (hn : n ∈ (ω : V)) : r ‘ n ∈ Z :=
    range_subset_of_mem_function hrFun _ (value_mem_range hrFun hn)
  have hVal (n s : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) : (r ‘ n) ‘ s ∈ C :=
    range_subset_of_mem_function (hrn n hn) _ (value_mem_range (hrn n hn) hs)
  have hNext (n s : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) :
      (r ‘ (succ n)) ‘ s = q ‘ (s ∪ ⋃ˢ (image (r ‘ n) (finiteSubsets s))) := by
    rw [hrs n hn]
    exact hQSpec _ (hrn n hn) s hs
  have hCross (n s t : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) (ht : t ∈ I)
      (hst : s ⊆ t) : (r ‘ n) ‘ s ⊆ (r ‘ (succ n)) ‘ t := by
    have hsFin := (mem_finiteSubsets.mp hs).2
    have hImage : (r ‘ n) ‘ s ∈ image (r ‘ n) (finiteSubsets t) := by
      obtain ⟨b, _, hsb⟩ := exists_of_mem_function (hrn n hn) s hs
      exact (value_eq_of_kpair_mem (hrn n hn) hsb).symm ▸ mem_image_iff.mpr
        ⟨s, mem_finiteSubsets.mpr ⟨hst, hsFin⟩, hsb⟩
    rw [hNext n t hn ht]
    exact subset_trans (subset_sUnion_of_mem hImage)
      (subset_trans (subset_union_right _ _) (hqCover _ (hArg _ t (hrn n hn) ht)))
  let U : V → V := fun s ↦ ⋃ˢ finiteClubStageValues r C s
  have hUd : ℒₛₑₜ-function₁[V] U :=
    Language.DefinableFunction₁.comp (F := sUnion)
      (Language.DefinableFunction₃.comp (F := finiteClubStageValues)
        (Language.DefinableFunction.const r) (Language.DefinableFunction.const C)
        (Language.DefinableFunction.projection 0))
  have hInto (n s : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) : (r ‘ n) ‘ s ⊆ U s :=
    subset_sUnion_of_mem (mem_finiteClubStageValues.mpr ⟨hVal n s hn hs, n, hn, rfl⟩)
  have hUC (s : V) (hs : s ∈ I) : U s ∈ C := by
    obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) C
      (fun n ↦ (r ‘ n) ‘ s)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const r) (Language.DefinableFunction.projection 0))
        (Language.DefinableFunction.const s))
      (fun n hn ↦ hVal n s hn hs)
    have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = (r ‘ n) ‘ s :=
      value_eq_of_kpair_mem hg ((hgg n hn _).mpr rfl)
    have hInc := subsetIncreasing_omega_of_successor hg (fun n hn ↦ by
      rw [hgv n hn, hgv (succ n) (ω_succ_closed hn)]
      exact hCross n s s hn hs hs (subset_refl s))
    have he : range g = finiteClubStageValues r C s := by
      apply mem_ext
      intro b
      constructor
      · intro hb
        obtain ⟨n, hnb⟩ := mem_range_iff.mp hb
        have hn := (mem_of_mem_functions hg hnb).1
        exact mem_finiteClubStageValues.mpr ⟨range_subset_of_mem_function hg b hb, n, hn,
          (value_eq_of_kpair_mem hg hnb).symm.trans (hgv n hn)⟩
      · intro hb
        obtain ⟨_, n, hn, he⟩ := mem_finiteClubStageValues.mp hb
        exact he.symm ▸ (hgv n hn ▸ value_mem_range hg hn)
    have hh := hC.1.2 ω hω (by intro he; exact not_mem_empty (he ▸ zero_mem_ω)) g hInc
    change ⋃ˢ finiteClubStageValues r C s ∈ C
    exact he ▸ hh
  have hCover (s : V) (hs : s ∈ I) : s ⊆ U s := by
    have hFirst : s ⊆ (r ‘ 0) ‘ s := by
      rw [hr0, hg₀v s hs]
      exact hqCover s (hIP s hs)
    exact subset_trans hFirst (hInto 0 s zero_mem_ω hs)
  have hMono (s : V) (hs : s ∈ I) (t : V) (ht : t ∈ I) (hst : s ⊆ t) : U s ⊆ U t := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
    obtain ⟨_, n, hn, he⟩ := mem_finiteClubStageValues.mp hb
    exact hInto (succ n) t (ω_succ_closed hn) ht x (hCross n s t hn hs ht hst x (he ▸ hxb))
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction I C U hUd hUC
  have hfv (s : V) (hs : s ∈ I) : f ‘ s = U s := value_eq_of_kpair_mem hf ((hfg s hs _).mpr rfl)
  exact ⟨f, hf, fun s hs ↦ (hfv s hs).symm ▸ hCover s hs,
    fun s hs t ht hst ↦ by rw [hfv s hs, hfv t ht]; exact hMono s hs t ht hst⟩

/-- Every club contains a club defined by closure under a finite-subset function. -/
theorem IsClubInSmallSubsets.exists_finite_function_subclub (hAC : HasChoice V) {C X κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) :
    ∃ f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X),
      finiteSubsetFunctionClosedSets f X κ ⊆ C ∧
      IsClubInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ := by
  obtain ⟨f, hf, hCover, hMono⟩ := hC.exists_monotone_finite_map hAC hκ hr hω
  have hfP := mem_function_of_mem_function_of_subset hf hC.1.1
  exact ⟨f, hfP, closedSets_subset_of_monotone_club_map hAC hκ hω hC.1 hf hCover hMono,
    finiteSubsetFunctionClosedSets_club hAC hκ hr hω hfP⟩

end LO.FirstOrder.SetTheory
