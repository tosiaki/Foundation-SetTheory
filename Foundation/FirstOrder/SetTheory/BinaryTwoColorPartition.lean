module

public import Foundation.FirstOrder.SetTheory.BinaryLexicographicDepth
public import Foundation.FirstOrder.SetTheory.BinaryPairPartition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsWellOrderOn.restrict_subset {R X H : V} (hR : IsWellOrderOn R X) (hH : H ⊆ X) :
    IsWellOrderOn (R ∩ (H ×ˢ H)) H := by
  have hp (x y : V) : ⟨x,y⟩ₖ ∈ R ∩ (H ×ˢ H) ↔ ⟨x,y⟩ₖ ∈ R ∧ x ∈ H ∧ y ∈ H := by simp
  refine ⟨⟨fun _ h ↦ (mem_inter_iff.mp h).2, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hh
    exact hR.1.irrefl (hH _ hx) ((hp x x).mp hh).1
  · intro x hx y hy z hz hxy hyz
    exact (hp x z).mpr ⟨hR.1.trans (hH _ hx) (hH _ hy) (hH _ hz)
      ((hp x y).mp hxy).1 ((hp y z).mp hyz).1,hx,hz⟩
  · intro x hx y hy
    rcases hR.1.trichotomy (hH _ hx) (hH _ hy) with h | h | h
    · exact Or.inl ((hp x y).mpr ⟨h,hx,hy⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hp y x).mpr ⟨h,hy,hx⟩))
  · intro A hA hn
    obtain ⟨m,hm⟩ := hR.2 A (subset_trans hA hH) hn
    refine ⟨m,hm.1,fun a ha ↦ ?_⟩
    rcases hm.2 a ha with he | hr
    · exact Or.inl he
    · exact Or.inr ((hp m a).mpr ⟨hr,hA _ hm.1,hA _ ha⟩)

/-- A cardinal-sized subset of a well-order contains an increasing sequence
of that cardinal length (without any further use of choice). -/
lemma IsWellOrderOn.exists_cardinal_sequence {R X H μ : V}
    (hR : IsWellOrderOn R X) (hH : H ⊆ X) (hμ : IsCardinal μ) (hSize : μ ≋ H) :
    ∃ f ∈ H ^ μ, ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → ⟨f ‘ i,f ‘ j⟩ₖ ∈ R := by
  obtain ⟨hα,e,he⟩ := Ordinal.wellOrderTypeVal_spec _ _ (hR.restrict_subset hH)
  have hSub := hμ.subset_of_cardEQ_of_isOrdinal hα (hSize.trans (CardEQ.of_bijective he.bijective).symm)
  obtain ⟨f,hf,hGraph⟩ := graph_exists_mem_function_of_definableFunction μ H (fun i ↦ e ‘ i)
    (by definability) (fun i hi ↦ range_subset_of_mem_function he.mem_function _
      (value_mem_range he.mem_function (hSub _ hi)))
  have hv i (hi : i ∈ μ) : f ‘ i = e ‘ i :=
    value_eq_of_kpair_mem hf ((hGraph i hi _).mpr rfl)
  refine ⟨f,hf,fun i hi j hj hij ↦ ?_⟩
  rw [hv i hi,hv j hj]
  exact (mem_inter_iff.mp ((he.rel_iff (hSub _ hi) (hSub _ hj)).mp
    (IsOrdinal.kpair_mem_memRelOn_iff.mpr ⟨hSub _ hi,hSub _ hj,hij⟩))).1

noncomputable def binaryAgreementPairs (κ R : V) : V :=
  {p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2 ;
    ∃ f ∈ p, ∃ g ∈ p, ⟨f,g⟩ₖ ∈ R ∧ BinaryLexLT κ f g}

lemma pair_mem_binaryAgreementPairs {κ R f g : V}
    (hR : IsStrictLinearOrderOn R ((2 : V) ^ κ))
    (hf : f ∈ (2 : V) ^ κ) (hg : g ∈ (2 : V) ^ κ) (hfg : ⟨f,g⟩ₖ ∈ R) :
    insert f ({g} : V) ∈ binaryAgreementPairs κ R ↔ BinaryLexLT κ f g := by
  have hn : f ≠ g := by intro h; subst g; exact hR.irrefl hf hfg
  constructor
  · intro h
    obtain ⟨_,a,ha,b,hb,hab,hlex⟩ := mem_sep_iff.mp h
    simp only [mem_insert, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hR.irrefl hf hab)
    · exact hlex
    · exact False.elim (hR.asymm hf hg hfg hab)
    · exact False.elim (hR.irrefl hg hab)
  · intro h
    exact mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two hf hg hn,
      f,by simp,g,by simp,hfg,h⟩

/-- Both colors occur on every successor-cardinal-sized subset. -/
theorem binaryAgreementPairs_splits (hAC : HasChoice V) {κ R H : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hR : IsWellOrderOn R ((2 : V) ^ κ)) (hH : H ⊆ (2 : V) ^ κ)
    (hSize : H ≋ hartogs κ) :
    (∃ p ∈ subsetsOfCardinality H 2, p ∈ binaryAgreementPairs κ R) ∧
    (∃ p ∈ subsetsOfCardinality H 2, p ∉ binaryAgreementPairs κ R) := by
  classical
  obtain ⟨f,hf,hOrd⟩ := hR.exists_cardinal_sequence hH
    (hartogs_least_cardinal_above_of_isCardinal hκ).1 hSize.symm
  have hv i (hi : i ∈ hartogs κ) : f ‘ i ∈ H :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  have hp i (hi : i ∈ hartogs κ) j (hj : j ∈ hartogs κ) (hij : i ∈ j) :
      insert (f ‘ i) ({f ‘ j} : V) ∈ subsetsOfCardinality H 2 := by
    apply pair_mem_subsetsOfCardinality_two (hv i hi) (hv j hj)
    intro he
    exact hR.1.irrefl (hH _ (hv i hi)) (he.symm ▸ hOrd i hi j hj hij)
  have hc i (hi : i ∈ hartogs κ) j (hj : j ∈ hartogs κ) (hij : i ∈ j) :=
    pair_mem_binaryAgreementPairs hR.1 (hH _ (hv i hi)) (hH _ (hv j hj)) (hOrd i hi j hj hij)
  have hf' := mem_function_of_mem_function_of_subset hf hH
  constructor
  · by_contra hn
    apply no_binaryLex_successor_cardinal_sequence hAC hκ hωκ
    refine ⟨f,Or.inr ⟨hf',fun i hi j hj hij ↦ ?_⟩⟩
    rcases binaryLexLT_trichotomy hκ.1 (hH _ (hv i hi)) (hH _ (hv j hj)) with hl | he | hl
    · exact False.elim (hn ⟨_,hp i hi j hj hij,(hc i hi j hj hij).mpr hl⟩)
    · exact False.elim (hR.1.irrefl (hH _ (hv i hi)) (he.symm ▸ hOrd i hi j hj hij))
    · exact hl
  · by_contra hn
    apply no_binaryLex_successor_cardinal_sequence hAC hκ hωκ
    refine ⟨f,Or.inl ⟨hf',fun i hi j hj hij ↦ ?_⟩⟩
    apply (hc i hi j hj hij).mp
    by_contra hh
    exact hn ⟨_,hp i hi j hj hij,hh⟩

/-- Sierpinski's two-color partition: no subset of size κ⁺ is homogeneous. -/
theorem exists_binary_two_color_partition (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    ∃ P, IsPartitionOn P (subsetsOfCardinality ((2 : V) ^ κ) 2) ∧ P ≋ (2 : V) ∧
      ∀ H ⊆ (2 : V) ^ κ, H ≋ hartogs κ →
        ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
          ∃ B ∈ P, ∃ D ∈ P, B ≠ D ∧ p ∈ B ∧ q ∈ D := by
  classical
  obtain ⟨R,hR⟩ := hAC.hasWellOrdering ((2 : V) ^ κ)
  let Q := subsetsOfCardinality ((2 : V) ^ κ) 2
  let A := binaryAgreementPairs κ R
  let B := Q \ A
  have hAQ : A ⊆ Q := sep_subset
  have hBQ : B ⊆ Q := fun _ h ↦ (mem_sdiff_iff.mp h).1
  have hSize := hAC.card_spec ((2 : V) ^ κ)
  have hLE : hartogs κ ≤# ((2 : V) ^ κ) := by
    apply (cardLE_of_subset (hartogs_least κ _ hSize.1.1 ?_)).trans hSize.2.le
    intro h
    exact (cardLT_power κ).2 ((two_pow_cardEQ_power κ).ge.trans (hSize.2.ge.trans h))
  obtain ⟨H,hH⟩ := isNonempty_subsetsOfCardinality_iff.mpr hLE
  have hHs := mem_subsetsOfCardinality.mp hH
  obtain ⟨⟨p,hp,hpA⟩,⟨q,hq,hqA⟩⟩ := binaryAgreementPairs_splits hAC hκ hωκ hR hHs.1 hHs.2
  have hLift {H p : V} (hH : H ⊆ (2 : V) ^ κ) (hp : p ∈ subsetsOfCardinality H 2) : p ∈ Q := by
    have hh := mem_subsetsOfCardinality.mp hp
    exact mem_subsetsOfCardinality.mpr ⟨subset_trans hh.1 hH,hh.2⟩
  have hqB : q ∈ B := mem_sdiff_iff.mpr ⟨hLift hHs.1 hq,hqA⟩
  have hn : A ≠ B := by
    intro he
    exact (mem_sdiff_iff.mp (he ▸ (show p ∈ A from hpA))).2 hpA
  have hDis : A ∩ B = ∅ := by
    apply subset_empty_iff_eq_empty.mp
    intro x hx
    have hh := mem_inter_iff.mp hx
    exact False.elim ((mem_sdiff_iff.mp hh.2).2 hh.1)
  refine ⟨insert A ({B} : V), ?_, pair_cardEQ_two hn, ?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro C hC
      rcases mem_insert.mp hC with he | he
      · subst C; exact ⟨hAQ,⟨p,hpA⟩⟩
      · have he := mem_singleton_iff.mp he
        subst C; exact ⟨hBQ,⟨q,hqB⟩⟩
    · apply subset_antisymm
      · intro x hx
        obtain ⟨C,hC,hxC⟩ := mem_sUnion_iff.mp hx
        rcases mem_insert.mp hC with he | he
        · exact hAQ _ (he ▸ hxC)
        · exact hBQ _ ((mem_singleton_iff.mp he) ▸ hxC)
      · intro x hx
        by_cases ha : x ∈ A
        · exact mem_sUnion_iff.mpr ⟨A,by simp,ha⟩
        · exact mem_sUnion_iff.mpr ⟨B,by simp,mem_sdiff_iff.mpr ⟨hx,ha⟩⟩
    · intro C hC D hD hne
      simp only [mem_insert,mem_singleton_iff] at hC hD
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact False.elim (hne rfl)
      · exact hDis
      · simpa [inter_comm] using hDis
      · exact False.elim (hne rfl)
  · intro H hH hSize
    obtain ⟨⟨p,hp,hpa⟩,⟨q,hq,hqa⟩⟩ := binaryAgreementPairs_splits hAC hκ hωκ hR hH hSize
    exact ⟨p,hp,q,hq,A,by simp,B,by simp,hn,hpa,mem_sdiff_iff.mpr ⟨hLift hH hq,hqa⟩⟩

end LO.FirstOrder.SetTheory
