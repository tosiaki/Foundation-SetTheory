module

public import Foundation.FirstOrder.SetTheory.RamseyFilterBase
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def codedInitialFamily (e H n : V) : V := {B ∈ H ; e ‘ B ∈ n}

@[simp] lemma mem_codedInitialFamily {e H n B : V} :
    B ∈ codedInitialFamily e H n ↔ B ∈ H ∧ e ‘ B ∈ n := mem_sep_iff

instance codedInitialFamily.definable : ℒₛₑₜ-function₃[V] codedInitialFamily := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K e H n ↦ ∀ B, B ∈ K ↔ B ∈ H ∧ e ‘ B ∈ n) := by definability
  apply hd.of_iff
  intro v
  change v 0 = codedInitialFamily (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_codedInitialFamily]

variable [V ⊧ₘ* 𝗭𝗙]

lemma codedInitialFamily_finite {e H n : V} (he : e ∈ (ω : V) ^ H) (hInj : Injective e)
    (hn : n ∈ (ω : V)) : IsFinite (codedInitialFamily e H n) := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction (codedInitialFamily e H n) n
    (fun B ↦ e ‘ B) (by definability) (fun B hB ↦ (mem_codedInitialFamily.mp hB).2)
  apply IsFinite.of_cardLE_mem_ω (n := n) _ hn
  refine ⟨g, hg, ?_⟩
  intro A B k hA hB
  have hAK := (mem_of_mem_functions hg hA).1
  have hBK := (mem_of_mem_functions hg hB).1
  obtain ⟨a, _, hAa⟩ := exists_of_mem_function he A (mem_codedInitialFamily.mp hAK).1
  obtain ⟨b, _, hBb⟩ := exists_of_mem_function he B (mem_codedInitialFamily.mp hBK).1
  have hab : a = b := by
    rw [← value_eq_of_kpair_mem he hAa, ← value_eq_of_kpair_mem he hBb]
    exact ((hGraph A hAK k).mp hA).symm.trans ((hGraph B hBK k).mp hB)
  exact hInj A B a hAa (hab.symm ▸ hBb)

/-- A countable family of subsets of ω with the strong finite
intersection property has an infinite pseudointersection, in ZF. -/
theorem exists_infinite_pseudointersection {H : V} (hCount : H ≤# (ω : V))
    (hStrong : ∀ K : V, K ⊆ H → IsFinite K → ¬ IsFinite (intersectionWithin ω K)) :
    ∃ A : V, A ⊆ (ω : V) ∧ ¬ IsFinite A ∧ ∀ B ∈ H, AlmostSubset A B := by
  obtain ⟨e, he, heInj⟩ := hCount
  let D : V → V := fun n ↦ intersectionWithin ω (codedInitialFamily e H n) \ n
  let a : V → V := fun n ↦ ⋂ˢ D n
  have hD : ∀ n ∈ (ω : V), IsNonempty (D n) := by
    intro n hn
    apply ne_empty_iff_isNonempty.mp
    intro hz
    change intersectionWithin ω (codedInitialFamily e H n) \ n = ∅ at hz
    apply hStrong (codedInitialFamily e H n) sep_subset (codedInitialFamily_finite he heInj hn)
    apply IsFinite.of_subset (Y := n) _ (IsFinite.of_mem_ω hn)
    intro x hx
    by_contra hxn
    exact not_mem_empty (hz ▸ mem_sdiff_iff.mpr ⟨hx, hxn⟩)
  have ha : ∀ n ∈ (ω : V), a n ∈ D n := by
    intro n hn
    letI := hD n hn
    apply IsOrdinal.sInter_mem
    intro x hx
    exact IsOrdinal.nat (mem_intersectionWithin.mp (mem_sdiff_iff.mp hx).1).1
  have haω : ∀ n ∈ (ω : V), a n ∈ (ω : V) := fun n hn ↦
    (mem_intersectionWithin.mp (mem_sdiff_iff.mp (ha n hn)).1).1
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction ω ω a
    (by dsimp [a, D]; definability) haω
  have hValue : ∀ n ∈ (ω : V), g ‘ n = a n := by
    intro n hn
    exact value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
  refine ⟨range g, range_subset_of_mem_function hg, ?_, ?_⟩
  · intro hFin
    obtain ⟨n, hn, hRn⟩ := hFin.bounded_in_omega (range_subset_of_mem_function hg)
    have hmem : g ‘ n ∈ range g := SetTheory.value_mem_range hg hn
    have hNot := (mem_sdiff_iff.mp (ha n hn)).2
    exact hNot (hValue n hn ▸ hRn _ hmem)
  · intro B hBH
    have hkω : e ‘ B ∈ (ω : V) := range_subset_of_mem_function he _ (SetTheory.value_mem_range he hBH)
    have hBoundFin : IsFinite (image g (succ (e ‘ B))) :=
      (IsFinite.of_mem_ω (ω_succ_closed hkω)).image_of_mem_function hg
        (isCardinal_ω.1.transitive _ (ω_succ_closed hkω))
    apply IsFinite.of_subset (Y := image g (succ (e ‘ B))) _ hBoundFin
    intro x hx
    obtain ⟨hxR, hxB⟩ := mem_sdiff_iff.mp hx
    obtain ⟨n, hnx⟩ := mem_range_iff.mp hxR
    have hnω := (mem_of_mem_functions hg hnx).1
    have hxa : x = a n := (hGraph n hnω x).mp hnx
    have hkNot : e ‘ B ∉ n := by
      intro hk
      have hBinit := mem_codedInitialFamily.mpr ⟨hBH, hk⟩
      have hm := (mem_intersectionWithin.mp (mem_sdiff_iff.mp (ha n hnω)).1).2 B hBinit
      exact hxB (hxa.symm ▸ hm)
    letI : IsOrdinal (e ‘ B) := IsOrdinal.nat hkω
    letI : IsOrdinal n := IsOrdinal.nat hnω
    have hnBound : n ∈ succ (e ‘ B) := by
      rcases IsOrdinal.mem_trichotomy (α := e ‘ B) (β := n) with hkn | heq | hnk
      · exact (hkNot hkn).elim
      · exact heq ▸ mem_succ_self (e ‘ B)
      · exact mem_succ_iff.mpr (Or.inr hnk)
    exact mem_image_iff.mpr ⟨n, hnBound, hnx⟩

lemma AlmostSubset.infinite_of_infinite_left {A B : V} (hAB : AlmostSubset A B) (hA : ¬ IsFinite A) :
    ¬ IsFinite B := by
  intro hB
  apply hA (IsFinite.of_subset (Y := (A \ B) ∪ B) ?_ (hAB.union hB))
  intro x hx
  by_cases hxB : x ∈ B
  · exact mem_union_iff.mpr (Or.inr hxB)
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hx, hxB⟩))

/-- The form used at countable stages of the Ramsey construction. -/
theorem exists_pseudointersection_of_almostDirected {H : V} (hH : IsNonempty H)
    (hCount : H ≤# (ω : V)) (hHω : ∀ B ∈ H, B ⊆ (ω : V))
    (hInf : ∀ B ∈ H, ¬ IsFinite B)
    (hDir : ∀ B ∈ H, ∀ C ∈ H, ∃ D ∈ H, AlmostSubset D B ∧ AlmostSubset D C) :
    ∃ A : V, A ⊆ (ω : V) ∧ ¬ IsFinite A ∧ ∀ B ∈ H, AlmostSubset A B := by
  have hF := almostGeneratedFilter_isFilter hH hHω hInf hDir
  apply exists_infinite_pseudointersection hCount
  intro K hKH hKF
  have hK : K ⊆ almostGeneratedFilter H ω := fun B hB ↦
    mem_almostGeneratedFilter.mpr ⟨hHω B (hKH B hB), B, hKH B hB, AlmostSubset.refl B⟩
  obtain ⟨U, hU, hUK⟩ := hF.finite_lower_bound hK hKF
  obtain ⟨hUω, B, hBH, hBU⟩ := mem_almostGeneratedFilter.mp hU
  have hUInf := hBU.infinite_of_infinite_left (hInf B hBH)
  have hUI : U ⊆ intersectionWithin ω K := fun x hx ↦
    mem_intersectionWithin.mpr ⟨hUω x hx, fun C hC ↦ hUK C hC x hx⟩
  exact fun hFin ↦ hUInf (IsFinite.of_subset hUI hFin)

end LO.FirstOrder.SetTheory
