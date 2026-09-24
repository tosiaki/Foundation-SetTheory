module

public import Foundation.FirstOrder.SetTheory.NormalOrdinalFunction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsStrictIncreasingFunction.index_subset_value {f α β : V}
    (hf : IsStrictIncreasingFunction f α β) (hα : IsOrdinal α) (hβ : IsOrdinal β)
    {i : V} (hi : i ∈ α) : i ⊆ f ‘ i := by
  have hd : ℒₛₑₜ-predicate[V] (fun i ↦ i ∈ α → i ⊆ f ‘ i) := by definability
  have hall : ∀ i : Ordinal V, i.val ∈ α → i.val ⊆ f ‘ i.val := by
    apply transfinite_induction (P := fun i ↦ i ∈ α → i ⊆ f ‘ i) hd
    intro i ih hi j hji
    have hj := hα.transitive i.val hi j hji
    have hjord := hα.of_mem hj
    have hjSub := ih ⟨j, hjord⟩ (Ordinal.lt_def.mpr hji) hj
    have hfjfi := hf.2 j hj i.val hi hji
    have hfiord := hβ.of_mem (range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi))
    letI := hjord
    letI := hβ.of_mem (range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hj))
    rcases IsOrdinal.subset_iff.mp hjSub with he | hm
    · change j = f ‘ j at he
      rw [he]
      exact hfjfi
    · exact hfiord.transitive _ hfjfi j hm
  exact hall ⟨i, hα.of_mem hi⟩ hi

theorem IsStrictIncreasingFunction.cofinal_self {f κ : V}
    (hf : IsStrictIncreasingFunction f κ κ) (hκ : IsLimitOrdinal κ) : IsCofinal (range f) κ := by
  refine ⟨range_subset_of_mem_function hf.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (range_subset_of_mem_function hf.1 y hy) x hxy
  · intro x hx
    have hs := hκ.succ_mem hx
    exact mem_sUnion_iff.mpr ⟨f ‘ (succ x), value_mem_range hf.1 hs,
      hf.index_subset_value hκ.1 hκ.1 hs x (mem_succ_self x)⟩

/-- A continuous increasing cofinal ordinal map has closed range. -/
theorem IsNormalOrdinalFunction.closed_range {f α κ : V}
    (h : IsNormalOrdinalFunction f α κ) (hCof : IsCofinal (range f) κ) :
    IsClosedInOrdinal (range f) κ := by
  obtain ⟨hα, hκ, hf, hcont⟩ := h
  have hval (i : V) (hi : i ∈ α) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi)
  refine ⟨hκ, hCof.1, ?_⟩
  intro δ hδ hlim
  let I := sep α (fun i ↦ δ ⊆ f ‘ i) (by definability)
  have hINe : IsNonempty I := by
    obtain ⟨y, hy, hδy⟩ := mem_sUnion_iff.mp (hCof.2.symm ▸ hδ)
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
    have hi := (mem_of_mem_functions hf.1 hiy).1
    have he := value_eq_of_kpair_mem hf.1 hiy
    exact ⟨i, mem_sep_iff.mpr ⟨hi, (hκ.of_mem (hval i hi)).transitive δ (he.symm ▸ hδy)⟩⟩
  letI := hINe
  let b := ⋂ˢ I
  have hbI : b ∈ I := IsOrdinal.sInter_mem (fun i hi ↦ hα.of_mem (mem_sep_iff.mp hi).1)
  have hb := (mem_sep_iff.mp hbI).1
  have hδfb := (mem_sep_iff.mp hbI).2
  have hbefore (i : V) (hib : i ∈ b) : f ‘ i ∈ δ := by
    have hi := hα.transitive b hb i hib
    have hn : ¬ δ ⊆ f ‘ i := by
      intro hh
      have hiI : i ∈ I := mem_sep_iff.mpr ⟨hi, hh⟩
      exact mem_irrefl i (sInter_subset_of_mem_of_nonempty hiI i hib)
    letI := hκ.of_mem (hval i hi)
    letI := hlim.1
    rcases IsOrdinal.mem_trichotomy (α := f ‘ i) (β := δ) with hm | he | hm
    · exact hm
    · exact (hn (he.symm ▸ subset_refl δ)).elim
    · exact (hn ((hκ.of_mem (hval i hi)).transitive δ hm)).elim
  have himage : (f “ b) = range f ∩ δ := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨i, hib, hiy⟩ := mem_image_iff.mp hy
      exact mem_inter_iff.mpr ⟨mem_range_iff.mpr ⟨i, hiy⟩,
        value_eq_of_kpair_mem hf.1 hiy ▸ hbefore i hib⟩
    · intro hy
      obtain ⟨hyr, hyδ⟩ := mem_inter_iff.mp hy
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hyr
      have hi := (mem_of_mem_functions hf.1 hiy).1
      have he := value_eq_of_kpair_mem hf.1 hiy
      letI := hα.of_mem hi
      letI := hα.of_mem hb
      have hib : i ∈ b := by
        rcases IsOrdinal.mem_trichotomy (α := i) (β := b) with hm | heib | hm
        · exact hm
        · have hyfb : y ∈ f ‘ b := hδfb y hyδ
          have heyb : y = f ‘ b := he.symm.trans (congrArg (fun k ↦ f ‘ k) heib)
          exact (mem_irrefl y (heyb.symm ▸ hyfb)).elim
        · have hfbfi := hf.2 b hb i hi hm
          have hyfb := hδfb y hyδ
          have hyy : y ∈ y := he ▸ (hκ.of_mem (hval i hi)).transitive _ hfbfi y hyfb
          exact (mem_irrefl y hyy).elim
      exact mem_image_iff.mpr ⟨i, hib, hiy⟩
  have hsup : ⋃ˢ (f “ b) = δ := by rw [himage]; exact hlim.2.2
  have hbLim : IsLimitOrdinal b := by
    refine ⟨hα.of_mem hb, ?_, ?_⟩
    · intro he
      have hEmpty : (f “ b) = ∅ := by
        apply mem_ext
        intro y
        constructor
        · intro hy
          obtain ⟨i, hi, _⟩ := mem_image_iff.mp hy
          simpa [he, zero_def] using hi
        · intro hy
          exact (not_mem_empty hy).elim
      apply hlim.2.1
      simpa [hEmpty, zero_def] using hsup.symm
    · rintro ⟨j, he⟩
      have hjb : j ∈ b := he.symm ▸ mem_succ_self j
      have hj := hα.transitive b hb j hjb
      have hbound : ⋃ˢ (f “ b) ⊆ f ‘ j := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
        obtain ⟨i, hib, hiy⟩ := mem_image_iff.mp hy
        have hi := hα.transitive b hb i hib
        have hvaleq := value_eq_of_kpair_mem hf.1 hiy
        rw [he] at hib
        rcases mem_succ_iff.mp hib with hij | hij
        · have hyj : y = f ‘ j := hvaleq.symm.trans (congrArg (fun k ↦ f ‘ k) hij)
          rw [hyj] at hxy
          exact hxy
        · exact (hκ.of_mem (hval j hj)).transitive _ (hvaleq ▸ hf.2 i hi j hj hij) x hxy
      have hfbδ := hbefore j hjb
      exact mem_irrefl (f ‘ j) (hbound _ (hsup.symm ▸ hfbδ))
  have he : f ‘ b = δ := (hcont b hb hbLim).trans hsup
  exact he ▸ value_mem_range hf.1 hb

theorem IsNormalOnCardinal.range_club {f κ : V} (h : IsNormalOnCardinal f κ)
    (hω : (ω : V) ⊆ κ) : IsClubInOrdinal (range f) κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset h.1 hω
  have hCof := h.2.2.2.1.cofinal_self hlim
  exact ⟨h.2.closed_range hCof, h.1.1, hCof⟩

theorem club_iff_range_normal {C κ : V} (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ⊆ κ) :
    IsClubInOrdinal C κ ↔ ∃ f : V, IsNormalOnCardinal f κ ∧ range f = C := by
  constructor
  · intro hC
    obtain ⟨f, hf, hiso⟩ := hC.exists_normal_enumeration hκ hreg hω
    exact ⟨f, hf, hiso.range_eq⟩
  · rintro ⟨f, hf, he⟩
    exact he ▸ hf.range_club hω

end LO.FirstOrder.SetTheory
