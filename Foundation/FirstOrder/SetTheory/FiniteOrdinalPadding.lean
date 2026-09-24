module

public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Adjoining a new point increases a finite cardinality by one. -/
theorem CardEQ.insert_succ {s n x : V} (hs : s ≋ n) (hx : x ∉ s) :
    insert x s ≋ succ n := by
  obtain ⟨e, he⟩ := hs.symm.exists_bijective
  letI : IsFunction e := IsFunction.of_mem he.mem_function
  have hn : n ∉ domain e := by rw [domain_eq_of_mem_function he.mem_function]; exact mem_irrefl n
  let g := insert ⟨n,x⟩ₖ e
  letI : IsFunction g := IsFunction.insert e n x hn
  have hg : g ∈ (insert x s) ^ (succ n) := by
    have h := IsFunction.mem_function g
    simpa only [g, domain_insert, range_insert, domain_eq_of_mem_function he.mem_function,
      he.range_eq, succ] using h
  have hInj : Injective g := by
    intro a b y ha hb
    have ha' : (a = n ∧ y = x) ∨ ⟨a,y⟩ₖ ∈ e := by simpa only [g, mem_insert, kpair_iff] using ha
    have hb' : (b = n ∧ y = x) ∨ ⟨b,y⟩ₖ ∈ e := by simpa only [g, mem_insert, kpair_iff] using hb
    rcases ha' with ⟨rfl, rfl⟩ | ha'
    · rcases hb' with ⟨rfl, _⟩ | hb'
      · rfl
      · exact (hx ((mem_of_mem_functions he.mem_function hb').2)).elim
    · rcases hb' with ⟨rfl, rfl⟩ | hb'
      · exact (hx ((mem_of_mem_functions he.mem_function ha').2)).elim
      · exact he.injective _ _ _ ha' hb'
  have hRange : range g = insert x s := by simp only [g, range_insert, he.range_eq]
  exact (CardEQ.of_bijective ⟨hg, hInj, hRange⟩).symm

/-- A nonempty set of ordinals with no largest element has a strict upper
bound within itself for each of its finite subsets. No choice is needed. -/
theorem finite_subset_has_strict_upper_bound {a s : V} (ha : IsNonempty a)
    (hOrd : ∀ x ∈ a, IsOrdinal x) (hNext : ∀ x ∈ a, ∃ y ∈ a, x ∈ y)
    (hs : IsFinite s) (hsa : s ⊆ a) : ∃ y ∈ a, ∀ x ∈ s, x ∈ y := by
  have h := finiteSet_induction
    (P := fun s : V ↦ s ⊆ a → ∃ y ∈ a, ∀ x ∈ s, x ∈ y) (by definability) ?_ ?_ hs
  · exact h hsa
  · intro _
    obtain ⟨y, hy⟩ := ha
    exact ⟨y, hy, fun x hx ↦ (not_mem_empty hx).elim⟩
  · intro x t ih hta
    have hx : x ∈ a := hta x (mem_insert.mpr (Or.inl rfl))
    obtain ⟨y, hy, hyt⟩ := ih (fun z hz ↦ hta z (mem_insert.mpr (Or.inr hz)))
    letI := hOrd x hx
    letI := hOrd y hy
    rcases IsOrdinal.subset_or_supset (α := x) (β := y) with hxy | hyx
    · obtain ⟨z, hz, hyz⟩ := hNext y hy
      have hxz : x ∈ z := by
        rcases IsOrdinal.subset_iff.mp hxy with he | hm
        · exact he.symm ▸ hyz
        · exact (hOrd z hz).transitive _ hyz _ hm
      refine ⟨z, hz, fun w hw ↦ ?_⟩
      exact (mem_insert.mp hw).elim (fun he ↦ he.symm ▸ hxz)
        (fun hm ↦ (hOrd z hz).transitive _ hyz _ (hyt w hm))
    · obtain ⟨z, hz, hxz⟩ := hNext x hx
      refine ⟨z, hz, fun w hw ↦ ?_⟩
      exact (mem_insert.mp hw).elim (fun he ↦ he.symm ▸ hxz)
        (fun hm ↦ (hOrd z hz).transitive _ hxz _ (hyx w (hyt w hm)))

/-- Pad a finite subset to any larger finite size, adding only points above
all of the original subset. The original subset is thus an initial segment. -/
theorem finite_ordinal_subset_padding {a s k n : V} (ha : IsNonempty a)
    (hOrd : ∀ x ∈ a, IsOrdinal x) (hNext : ∀ x ∈ a, ∃ y ∈ a, x ∈ y)
    (hsa : s ⊆ a) (hk : k ∈ (ω : V)) (hs : s ≋ k) (hn : n ∈ (ω : V)) (hkn : k ⊆ n) :
    ∃ t ∈ finiteSubsets a, s ⊆ t ∧ t ≋ n ∧ ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x ∈ y := by
  have h := naturalNumber_induction
    (P := fun n : V ↦ k ⊆ n →
      ∃ t ∈ finiteSubsets a, s ⊆ t ∧ t ≋ n ∧ ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x ∈ y)
    (by definability) ?_ ?_ n hn
  · exact h hkn
  · intro hk0
    have he : k = 0 := subset_empty_iff_eq_empty.mp hk0
    exact ⟨s, mem_finiteSubsets.mpr ⟨hsa, k, hk, hs⟩, subset_refl s, he ▸ hs,
      fun x hx y hy hys ↦ (hys hy).elim⟩
  · intro m hm ih hks
    letI : IsOrdinal k := IsOrdinal.nat hk
    letI : IsOrdinal m := IsOrdinal.nat hm
    by_cases he : k = succ m
    · exact ⟨s, mem_finiteSubsets.mpr ⟨hsa, k, hk, hs⟩, subset_refl s, he ▸ hs,
        fun x hx y hy hys ↦ (hys hy).elim⟩
    have hkm : k ⊆ m := by
      have hkMem := (IsOrdinal.subset_iff.mp hks).resolve_left he
      rcases mem_succ_iff.mp hkMem with he' | hm'
      · exact he' ▸ subset_refl k
      · exact (IsOrdinal.nat hm).transitive _ hm'
    obtain ⟨t, ht, hst, htm, hInitial⟩ := ih hkm
    obtain ⟨y, hy, hAbove⟩ := finite_subset_has_strict_upper_bound ha hOrd hNext
      (mem_finiteSubsets.mp ht).2 (mem_finiteSubsets.mp ht).1
    have hyt : y ∉ t := fun h ↦ mem_irrefl y (hAbove y h)
    refine ⟨insert y t, mem_finiteSubsets.mpr ⟨?_, ?_⟩, ?_, htm.insert_succ hyt, ?_⟩
    · intro z hz
      exact (mem_insert.mp hz).elim (fun he' ↦ he'.symm ▸ hy) ((mem_finiteSubsets.mp ht).1 z)
    · exact (IsFinite.singleton y).union (mem_finiteSubsets.mp ht).2
    · intro z hz
      exact mem_insert.mpr (Or.inr (hst z hz))
    · intro x hx z hz hzs
      exact (mem_insert.mp hz).elim (fun he' ↦ he'.symm ▸ hAbove x (hst x hx))
        (fun hzt ↦ hInitial x hx z hzt hzs)

/-- Equal finite cardinalities and inclusion imply equality. -/
theorem eq_of_subset_of_cardEQ_finite {s t k : V} (hk : k ∈ (ω : V))
    (hs : s ≋ k) (ht : t ≋ k) (hst : s ⊆ t) : s = t := by
  apply subset_antisymm hst
  intro x hx
  by_contra hxs
  have hInsert : insert x s ⊆ t := by
    intro y hy
    exact (mem_insert.mp hy).elim (fun he ↦ he.symm ▸ hx) (hst y)
  exact not_cardLE_succ_of_mem_ω hk
    ((hs.insert_succ hxs).ge.trans ((cardLE_of_subset hInsert).trans ht.le))

/-- An initial subset is determined by its finite cardinality. -/
theorem finite_ordinal_initial_subset_unique {s t u k : V} (hk : k ∈ (ω : V))
    (hs : s ⊆ u) (ht : t ⊆ u) (hsk : s ≋ k) (htk : t ≋ k)
    (hsInit : ∀ x ∈ s, ∀ y ∈ u, y ∉ s → x ∈ y)
    (htInit : ∀ x ∈ t, ∀ y ∈ u, y ∉ t → x ∈ y) : s = t := by
  by_cases hst : s ⊆ t
  · exact eq_of_subset_of_cardEQ_finite hk hsk htk hst
  · have hts : t ⊆ s := by
      have hWitness : ∃ x ∈ s, x ∉ t := by
        by_contra hNo
        apply hst
        intro x hx
        by_contra hxt
        exact hNo ⟨x, hx, hxt⟩
      obtain ⟨x, hxs, hxt⟩ := hWitness
      intro y hyt
      by_contra hys
      have hxy := hsInit x hxs y (ht y hyt) hys
      have hyx := htInit y hyt x (hs x hxs) hxt
      exact mem_asymm hxy hyx
    exact (eq_of_subset_of_cardEQ_finite hk htk hsk hts).symm

end LO.FirstOrder.SetTheory
