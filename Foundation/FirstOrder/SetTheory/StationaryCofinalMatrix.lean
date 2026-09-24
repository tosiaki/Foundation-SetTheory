module

public import Foundation.FirstOrder.SetTheory.StationaryBasics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Internal choice for a definable relation with a fixed set of possible values. -/
theorem HasChoice.select_definable_relation (hAC : HasChoice V) (X Y : V)
    (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (h : ∀ x ∈ X, ∃ y ∈ Y, R x y) :
    ∃ f ∈ Y ^ X, ∀ x ∈ X, R x (f ‘ x) := by
  letI := hR
  let W : V → V := fun x ↦ sep Y (R x) (by definability)
  have hWd : ℒₛₑₜ-function₁[V] W := by
    have hd : ℒₛₑₜ-relation[V] (fun A x ↦ ∀ y, y ∈ A ↔ y ∈ Y ∧ R x y) := by definability
    apply hd.of_iff
    intro v
    change v 0 = W (v 1) ↔ _
    simp only [mem_ext_iff, W, mem_sep_iff]
  letI := hWd
  obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction Y
  have hv (x : V) (hx : x ∈ X) : q ‘ (W x) ∈ Y ∧ R x (q ‘ (W x)) := by
    apply mem_sep_iff.mp
    apply hq _ sep_subset
    obtain ⟨y, hy, hr⟩ := h x hx
    exact ⟨y, mem_sep_iff.mpr ⟨hy, hr⟩⟩
  obtain ⟨f, hf, hSpec⟩ := graph_exists_mem_function_of_definableFunction X Y
    (fun x ↦ q ‘ (W x)) (by definability) (fun x hx ↦ (hv x hx).1)
  exact ⟨f, hf, fun x hx ↦ (value_eq_of_kpair_mem hf ((hSpec x hx _).mpr rfl)).symm ▸ (hv x hx).2⟩

theorem exists_fixed_cofinal_matrix (hAC : HasChoice V) {S μ κ : V}
    (hκ : IsOrdinal κ) (hS : S ⊆ κ) (hlim : ∀ x ∈ S, IsLimitOrdinal x)
    (hcf : ∀ x ∈ S, cofinality x = μ) :
    ∃ F ∈ (κ ^ μ) ^ S, ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x := by
  apply hAC.select_definable_relation S (κ ^ μ)
    (fun x g ↦ IsCofinalFunction g μ x) (by definability)
  intro x hx
  obtain ⟨g, hg⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal (hlim x hx))
  rw [hcf x hx] at hg
  exact ⟨g, mem_function_of_mem_function_of_subset hg.mem_function (hκ.transitive x (hS x hx)), hg⟩

noncomputable def cofinalMatrixTail (F S i b : V) : V :=
  sep S (fun x ↦ b ∈ (F ‘ x) ‘ i) (by definability)

@[simp] theorem mem_cofinalMatrixTail {F S i b x : V} :
    x ∈ cofinalMatrixTail F S i b ↔ x ∈ S ∧ b ∈ (F ‘ x) ‘ i := mem_sep_iff

instance cofinalMatrixTail.definable : ℒₛₑₜ-function₄[V] cofinalMatrixTail := by
  have hd : ℒₛₑₜ-relation₅[V] (fun A F S i b ↦ ∀ x, x ∈ A ↔ x ∈ S ∧ b ∈ (F ‘ x) ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = cofinalMatrixTail (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_cofinalMatrixTail]

theorem cofinal_matrix_stationary_tail (hAC : HasChoice V) {F S μ κ b : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hμ : μ ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hAbove : ∀ x ∈ S, μ ∈ x)
    (hF : ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x) (hb : b ∈ κ) :
    ∃ i ∈ μ, IsStationaryInOrdinal (cofinalMatrixTail F S i b) κ := by
  have hT := hS.above hκ hreg hω hb
  obtain ⟨g, hg, hChoice⟩ := hAC.select_definable_relation (S \ succ b) μ
    (fun x i ↦ b ∈ (F ‘ x) ‘ i) (by definability) (by
      intro x hx
      obtain ⟨hxs, hn⟩ := mem_sdiff_iff.mp hx
      have hbx : b ∈ x := by
        letI := hκ.1.of_mem hb
        letI := hκ.1.of_mem (hS.2.1 x hxs)
        rcases IsOrdinal.mem_trichotomy (α := b) (β := x) with hm | he | hm
        · exact hm
        · exact (hn (mem_succ_iff.mpr (Or.inl he.symm))).elim
        · exact (hn (mem_succ_iff.mpr (Or.inr hm))).elim
      obtain ⟨y, hy, hby⟩ := mem_sUnion_iff.mp ((hF x hxs).isCofinal.2.symm ▸ hbx)
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      refine ⟨i, (mem_of_mem_functions (hF x hxs).mem_function hiy).1, ?_⟩
      change b ∈ ((F ‘ x) ‘ i)
      rw [value_eq_of_kpair_mem (hF x hxs).mem_function hiy]
      exact hby)
  have hgκ := mem_function_of_mem_function_of_subset hg (hκ.1.transitive _ hμ)
  have hgr : IsRegressiveOn g (S \ succ b) κ := ⟨hgκ, fun x hx ↦
    (hκ.1.of_mem (hT.2.1 x hx)).transitive μ (hAbove x (mem_sdiff_iff.mp hx).1) _
      (range_subset_of_mem_function hg _ (value_mem_range hg hx))⟩
  obtain ⟨i, _, hiStat⟩ := pressingDown_stationary_level hAC hκ hreg hω hT hgr
  obtain ⟨x, hx, _⟩ := hiStat.exists_above hκ hω hω
  have hiμ : i ∈ μ := (mem_functionLevelSet.mp hx).2 ▸
    range_subset_of_mem_function hg _ (value_mem_range hg (mem_functionLevelSet.mp hx).1)
  refine ⟨i, hiμ, hiStat.mono ?_ (fun x hx ↦ hS.2.1 x (mem_cofinalMatrixTail.mp hx).1)⟩
  intro x hx
  obtain ⟨hxt, he⟩ := mem_functionLevelSet.mp hx
  exact mem_cofinalMatrixTail.mpr ⟨(mem_sdiff_iff.mp hxt).1, he ▸ hChoice x hxt⟩

theorem cofinal_matrix_uniform_coordinate (hAC : HasChoice V) {F S μ κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hμ : μ ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hAbove : ∀ x ∈ S, μ ∈ x)
    (hF : ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x) :
    ∃ i ∈ μ, ∀ b ∈ κ, IsStationaryInOrdinal (cofinalMatrixTail F S i b) κ := by
  have hK := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)).club_self.stationary hκ hreg hω
  have hT := hK.above hκ hreg hω hμ
  obtain ⟨g, hg, hChoice⟩ := hAC.select_definable_relation (κ \ succ μ) μ
    (fun b i ↦ IsStationaryInOrdinal (cofinalMatrixTail F S i b) κ) (by
      apply Language.DefinableRel.comp (P := IsStationaryInOrdinal)
      · exact Language.DefinableFunction₄.comp (F := cofinalMatrixTail)
          (by definability) (by definability) (by definability) (by definability)
      · definability)
    (fun b hb ↦ cofinal_matrix_stationary_tail hAC hκ hreg hω hμ hS hAbove hF (mem_sdiff_iff.mp hb).1)
  have hgr : IsRegressiveOn g (κ \ succ μ) κ := by
    refine ⟨mem_function_of_mem_function_of_subset hg (hκ.1.transitive _ hμ), fun b hb ↦ ?_⟩
    obtain ⟨hbκ, hn⟩ := mem_sdiff_iff.mp hb
    have hμb : μ ∈ b := by
      letI := hκ.1.of_mem hμ
      letI := hκ.1.of_mem hbκ
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := b) with hm | he | hm
      · exact hm
      · exact (hn (mem_succ_iff.mpr (Or.inl he.symm))).elim
      · exact (hn (mem_succ_iff.mpr (Or.inr hm))).elim
    exact (hκ.1.of_mem hbκ).transitive μ hμb _ (range_subset_of_mem_function hg _
      (value_mem_range hg (mem_sdiff_iff.mpr ⟨hbκ, hn⟩)))
  obtain ⟨i, _, hiStat⟩ := pressingDown_stationary_level hAC hκ hreg hω hT hgr
  obtain ⟨t, ht, _⟩ := hiStat.exists_above hκ hω hω
  have hiμ : i ∈ μ := (mem_functionLevelSet.mp ht).2 ▸
    range_subset_of_mem_function hg _ (value_mem_range hg (mem_functionLevelSet.mp ht).1)
  refine ⟨i, hiμ, fun b hb ↦ ?_⟩
  obtain ⟨t, ht, hbt⟩ := hiStat.exists_above hκ hω hb
  obtain ⟨htT, he⟩ := mem_functionLevelSet.mp ht
  have hTail : IsStationaryInOrdinal (cofinalMatrixTail F S i t) κ := he ▸ hChoice t htT
  apply hTail.mono
  · intro x hx
    obtain ⟨hxS, htx⟩ := mem_cofinalMatrixTail.mp hx
    have hvx := (hF x hxS).isCofinal.1 _ (value_mem_range (hF x hxS).mem_function hiμ)
    exact mem_cofinalMatrixTail.mpr ⟨hxS,
      ((hκ.1.of_mem (hS.2.1 x hxS)).of_mem hvx).transitive t htx b hbt⟩
  · exact fun x hx ↦ hS.2.1 x (mem_cofinalMatrixTail.mp hx).1

end LO.FirstOrder.SetTheory
