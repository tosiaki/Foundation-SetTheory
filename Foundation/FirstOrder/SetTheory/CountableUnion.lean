module

public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countably many countable sets have countable union under countable choice.
The chosen injections are internal; least natural-number indices assign each
point to one member of the family without any further choice. -/
theorem HasCountableChoice.sUnion_countable (hCC : HasCountableChoice V)
    {H : V} (hH : H ≤# (ω : V)) (hCount : ∀ A ∈ H, A ≤# (ω : V)) :
    ⋃ˢ H ≤# (ω : V) := by
  obtain ⟨g, hg, hgSpec⟩ := hCC.select_definable_relation
    (Y := ℘ ((⋃ˢ H) ×ˢ (ω : V))) hH
    (fun A f ↦ f ∈ (ω : V) ^ A ∧ Injective f) (by definability) (by
      intro A hA
      obtain ⟨f, hf, hfi⟩ := hCount A hA
      exact ⟨f, mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function hf)
        (prod_subset_prod_of_subset (subset_sUnion_of_mem hA) (subset_refl _))), hf, hfi⟩)
  obtain ⟨e, he, hei⟩ := hH
  let N : V → V := fun x ↦ {n ∈ (ω : V); ∃ A ∈ H, ⟨A, n⟩ₖ ∈ e ∧ x ∈ A}
  have hNd : ℒₛₑₜ-function₁[V] N := by
    have hd : ℒₛₑₜ-relation[V] (fun B x ↦ ∀ n, n ∈ B ↔
      n ∈ (ω : V) ∧ ∃ A ∈ H, ⟨A, n⟩ₖ ∈ e ∧ x ∈ A) := by definability
    apply hd.of_iff
    intro v
    change v 0 = N (v 1) ↔ _
    simp only [N, mem_ext_iff, mem_sep_iff]
  have hLeast (x : V) (hx : x ∈ ⋃ˢ H) : ⋂ˢ (N x) ∈ N x := by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hn, hAn⟩ := exists_of_mem_function he A hA
    letI : IsNonempty (N x) := ⟨n, mem_sep_iff.mpr ⟨hn, A, hA, hAn, hxA⟩⟩
    exact IsOrdinal.sInter_mem (fun n hn ↦ IsOrdinal.nat (mem_sep_iff.mp hn).1)
  let L : V → V := fun x ↦ ⋂ˢ (N x)
  have hLd : ℒₛₑₜ-function₁[V] L :=
    Language.DefinableFunction₁.comp (F := sInter) hNd
  let A : V → V := fun x ↦ (inverse e) ‘ (L x)
  have hAd : ℒₛₑₜ-function₁[V] A :=
    Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction.const (inverse e)) hLd
  have hOwner (x : V) (hx : x ∈ ⋃ˢ H) : A x ∈ H ∧ x ∈ A x := by
    obtain ⟨_, B, hB, hBn, hxB⟩ := mem_sep_iff.mp (hLeast x hx)
    have hInv := inverse_mem_function_of_mem_function_of_injective he hei
    have hv : A x = B := value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hBn)
    exact hv.symm ▸ ⟨hB, hxB⟩
  let F : V → V := fun x ↦ ⟨L x, (g ‘ (A x)) ‘ x⟩ₖ
  have hFd : ℒₛₑₜ-function₁[V] F :=
    Language.DefinableFunction₂.comp (F := kpair) hLd
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const g) hAd)
        (Language.DefinableFunction.projection 0))
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction
    (⋃ˢ H) ((ω : V) ×ˢ (ω : V)) F hFd (by
      intro x hx
      have ho := hOwner x hx
      have hi := (hgSpec (A x) ho.1).1
      exact kpair_mem_iff.mpr ⟨(mem_sep_iff.mp (hLeast x hx)).1,
        range_subset_of_mem_function hi _ (value_mem_range hi ho.2)⟩)
  have hInj : Injective f := by
    intro x y p hxp hyp
    have hx := (mem_of_mem_functions hf hxp).1
    have hy := (mem_of_mem_functions hf hyp).1
    have hxy : F x = F y := ((hfg x hx p).mp hxp).symm.trans ((hfg y hy p).mp hyp)
    have hL : L x = L y := by simpa only [F, kpair.π₁_kpair] using congrArg kpair.π₁ hxy
    have hA : A x = A y := congrArg (fun n ↦ (inverse e) ‘ n) hL
    have hValue : (g ‘ (A x)) ‘ x = (g ‘ (A x)) ‘ y := by
      have hh : (g ‘ (A x)) ‘ x = (g ‘ (A y)) ‘ y := by
        simpa only [F, kpair.π₂_kpair] using congrArg kpair.π₂ hxy
      rwa [← hA] at hh
    have ho := hOwner x hx
    have hoy : y ∈ A x := hA.symm ▸ (hOwner y hy).2
    obtain ⟨hi, hii⟩ := hgSpec (A x) ho.1
    obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function hi x ho.2
    obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function hi y hoy
    have huv : u = v := (value_eq_of_kpair_mem hi hu).symm.trans
      (hValue.trans (value_eq_of_kpair_mem hi hv))
    subst v
    exact hii x y u hu hv
  exact (show ⋃ˢ H ≤# (ω : V) ×ˢ (ω : V) from ⟨f, hf, hInj⟩).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le

/-- Every countable subset of omega-one has its ordinal supremum below
omega-one. Here omega-one is the Hartogs ordinal of omega. -/
theorem HasCountableChoice.sUnion_mem_omegaOne (hCC : HasCountableChoice V)
    {H : V} (hH : H ⊆ hartogs (ω : V)) (hCount : H ≤# (ω : V)) :
    ⋃ˢ H ∈ hartogs (ω : V) := by
  have hOrd : IsOrdinal (⋃ˢ H) :=
    IsOrdinal.sUnion (fun α hα ↦ (hartogs_isOrdinal (ω : V)).of_mem (hH α hα))
  have hSmall := hCC.sUnion_countable hCount
    (fun α hα ↦ cardLE_of_mem_hartogs (hH α hα))
  letI := hOrd
  letI := hartogs_isOrdinal (ω : V)
  rcases IsOrdinal.mem_trichotomy (⋃ˢ H) (hartogs (ω : V)) with hlt | heq | hgt
  · exact hlt
  · exact False.elim (hartogs_not_cardLE (ω : V) (heq ▸ hSmall))
  · exact False.elim (hartogs_not_cardLE (ω : V)
      ((cardLE_of_subset (hOrd.transitive _ hgt)).trans hSmall))

/-- Sequence-indexed form, allowing repetitions and empty values. -/
theorem HasCountableChoice.sUnion_range_countable (hCC : HasCountableChoice V)
    {f Y : V} (hf : f ∈ Y ^ (ω : V))
    (hCount : ∀ n ∈ (ω : V), f ‘ n ≤# (ω : V)) :
    ⋃ˢ range f ≤# (ω : V) := by
  have hRange : range f ≤# (ω : V) :=
    (IsOrdinal.wellOrderOn_memRelOn (α := (ω : V))).cardLE_of_surjective
      (mem_function_range_of_mem_function hf) rfl
  apply hCC.sUnion_countable hRange
  intro A hA
  obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
  have hn := (mem_of_mem_functions hf hnA).1
  exact value_eq_of_kpair_mem hf hnA ▸ hCount n hn

end LO.FirstOrder.SetTheory
