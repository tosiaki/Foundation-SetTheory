module

public import Foundation.FirstOrder.SetTheory.FiniteOrdinalPadding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem finite_ordinals_have_maximum {q : V} (hq : IsFinite q)
    (hOrd : ∀ x ∈ q, IsOrdinal x) (hNe : IsNonempty q) :
    ∃ m ∈ q, ∀ x ∈ q, x ⊆ m := by
  have hall := finiteSet_induction
    (P := fun q : V ↦ (∀ x ∈ q, IsOrdinal x) → q = ∅ ∨ ∃ m ∈ q, ∀ x ∈ q, x ⊆ m)
    (by definability) (by intro _; exact Or.inl rfl) (by
      intro x s ih hO
      have hxO := hO x (mem_insert.mpr (Or.inl rfl))
      have hsO : ∀ y ∈ s, IsOrdinal y := fun y hy ↦ hO y (mem_insert.mpr (Or.inr hy))
      rcases ih hsO with he | ⟨m,hm,hMax⟩
      · right
        refine ⟨x,by simp,fun y hy ↦ ?_⟩
        have hyx : y = x := by simpa [he] using hy
        exact hyx ▸ subset_refl x
      · letI := hxO
        letI := hsO m hm
        rcases IsOrdinal.subset_or_supset (α := x) (β := m) with hxm | hmx
        · exact Or.inr ⟨m,mem_insert.mpr (Or.inr hm),fun y hy ↦
            (mem_insert.mp hy).elim (fun he ↦ he.symm ▸ hxm) (hMax y)⟩
        · exact Or.inr ⟨x,by simp,fun y hy ↦
            (mem_insert.mp hy).elim (fun he ↦ he ▸ subset_refl x)
              (fun hy ↦ subset_trans (hMax y hy) hmx)⟩) hq hOrd
  rcases hall with he | h
  · obtain ⟨x,hx⟩ := hNe
    exact False.elim (not_mem_empty (he ▸ hx))
  · exact h

/-- Removing any point from a set of finite successor size leaves the
predecessor size; no ordering of the original set is required. -/
theorem sdiff_singleton_cardEQ_of_finite_succ {q r m : V}
    (hr : r ∈ (ω : V)) (hq : q ≋ succ r) (hm : m ∈ q) : q \ {m} ≋ r := by
  obtain ⟨e,he⟩ := hq.symm.exists_bijective
  obtain ⟨a,ham⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hm)
  have ha := (mem_of_mem_functions he.mem_function ham).1
  have hEq : (e “ (succ r \ {a})) = q \ {m} := by
    ext y
    constructor
    · intro hy
      obtain ⟨b,hb,hby⟩ := mem_image_iff.mp hy
      refine mem_sdiff_iff.mpr ⟨(mem_of_mem_functions he.mem_function hby).2,?_⟩
      intro hym
      have hey : y = m := mem_singleton_iff.mp hym
      have hba := he.injective b a m (hey ▸ hby) ham
      exact (mem_sdiff_iff.mp hb).2 (mem_singleton_iff.mpr hba)
    · intro hy
      have hyq := (mem_sdiff_iff.mp hy).1
      obtain ⟨b,hby⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hyq)
      have hb := (mem_of_mem_functions he.mem_function hby).1
      refine mem_image_iff.mpr ⟨b,mem_sdiff_iff.mpr ⟨hb,?_⟩,hby⟩
      intro hba
      have heq := mem_singleton_iff.mp hba
      have hym := (IsFunction.of_mem he.mem_function).unique (heq ▸ hby) ham
      exact (mem_sdiff_iff.mp hy).2 (mem_singleton_iff.mpr hym)
  rw [← hEq]
  exact (image_cardEQ_of_injective he.mem_function he.injective
    (fun x hx ↦ (mem_sdiff_iff.mp hx).1)).trans (succ_sdiff_singleton_cardEQ_of_mem_ω hr ha)

/-- Split off the last index of a finite nonempty subset of an ordinal. -/
theorem finite_ordinal_subset_split_last {q θ r : V} (hθ : IsOrdinal θ)
    (hr : r ∈ (ω : V)) (hqθ : q ⊆ θ) (hq : q ≋ succ r) :
    ∃ m ∈ q, ∃ s, s ⊆ q ∧ s ⊆ m ∧ s ≋ r ∧ q = insert m s := by
  have hNe : IsNonempty q := by
    obtain ⟨e,he,_⟩ := hq.ge
    obtain ⟨x,hx,_⟩ := exists_of_mem_function he r (mem_succ_self r)
    exact ⟨x,hx⟩
  obtain ⟨m,hm,hMax⟩ := finite_ordinals_have_maximum ⟨succ r,ω_succ_closed hr,hq⟩
    (fun x hx ↦ hθ.of_mem (hqθ x hx)) hNe
  refine ⟨m,hm,q \ {m},fun x hx ↦ (mem_sdiff_iff.mp hx).1,?_,
    sdiff_singleton_cardEQ_of_finite_succ hr hq hm,?_⟩
  · intro x hx
    have hxq := (mem_sdiff_iff.mp hx).1
    letI := hθ.of_mem (hqθ x hxq)
    letI := hθ.of_mem (hqθ m hm)
    rcases IsOrdinal.subset_iff.mp (hMax x hxq) with he | hxm
    · exact False.elim ((mem_sdiff_iff.mp hx).2 (mem_singleton_iff.mpr he))
    · exact hxm
  · ext x
    simp only [mem_insert,mem_sdiff_iff,mem_singleton_iff]
    constructor
    · intro hx
      by_cases he : x = m
      · exact Or.inl he
      · exact Or.inr ⟨hx,he⟩
    · rintro (rfl | hx)
      · exact hm
      · exact hx.1

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Pull a subset of an injective image back, preserving exact cardinality. -/
theorem exists_subset_preimage_of_injective {F θ X I q : V}
    (hF : F ∈ X ^ θ) (hInj : Injective F) (hq : q ⊆ (F “ I)) :
    ∃ a, a ⊆ I ∧ (F “ a) = q ∧ a ≋ q := by
  let a := image (inverse F) q
  have hqR : q ⊆ range F := by
    intro x hx
    obtain ⟨i,_,hix⟩ := mem_image_iff.mp (hq x hx)
    exact mem_range_of_kpair_mem hix
  have haI : a ⊆ I := by
    intro i hi
    obtain ⟨x,hx,hxi⟩ := mem_image_iff.mp hi
    obtain ⟨j,hj,hjx⟩ := mem_image_iff.mp (hq x hx)
    exact (hInj i j x (kpair_mem_inverse_iff.mp hxi) hjx).symm ▸ hj
  refine ⟨a,haI,?_,image_cardEQ_of_injective
    (inverse_mem_function_of_mem_function_of_injective hF hInj) (inverse_injective_of_mem_function hF) hqR⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,hiy⟩ := mem_image_iff.mp hy
    obtain ⟨x,hx,hxi⟩ := mem_image_iff.mp hi
    have he := (IsFunction.of_mem hF).unique hiy (kpair_mem_inverse_iff.mp hxi)
    exact he.symm ▸ hx
  · intro hy
    obtain ⟨i,_,hiy⟩ := mem_image_iff.mp (hq y hy)
    exact mem_image_iff.mpr ⟨i,mem_image_iff.mpr ⟨y,hy,kpair_mem_inverse_iff.mpr hiy⟩,hiy⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem image_insert_of_mem_function {F θ X i s : V} (hF : F ∈ X ^ θ) (hi : i ∈ θ) :
    (F “ (insert i s)) = insert (F ‘ i) (F “ s) := by
  ext y
  simp only [mem_image_iff,mem_insert]
  constructor
  · rintro ⟨j,hj,hjy⟩
    rcases hj with rfl | hj
    · exact Or.inl (value_eq_of_kpair_mem hF hjy).symm
    · exact Or.inr ⟨j,hj,hjy⟩
  · rintro (rfl | ⟨j,hj,hjy⟩)
    · obtain ⟨x,_,hix⟩ := exists_of_mem_function hF i hi
      exact ⟨i,Or.inl rfl,(value_eq_of_kpair_mem hF hix).symm ▸ hix⟩
    · exact ⟨j,Or.inr hj,hjy⟩

end LO.FirstOrder.SetTheory
