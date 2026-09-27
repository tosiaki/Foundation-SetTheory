module

public import Foundation.FirstOrder.SetTheory.CountableIntervalFamilies
public import Foundation.FirstOrder.SetTheory.RelationCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance orderOpenInterval.fixed_definable (R X : V) :
    ℒₛₑₜ-function₂[V] (orderOpenInterval R X) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U a b ↦ ∀ x, x ∈ U ↔
    x ∈ X ∧ ⟨a,x⟩ₖ ∈ R ∧ ⟨x,b⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = orderOpenInterval R X (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_orderOpenInterval]

/-- A well-ordered strictly increasing family in a dense ccc order is countable.
The proof uses disjoint intervals from each point to its next point. -/
theorem IsDenselyOrderedOn.countable_increasing_family {R X θ A e : V}
    (h : IsDenselyOrderedOn R X) (hCCC : HasCountableIntervalCondition R X)
    (hAC : HasChoice V) (hθ : IsOrdinal θ) (hA : A ⊆ θ) (he : e ∈ X ^ A)
    (hInc : ∀ a ∈ A, ∀ b ∈ A, a ∈ b → ⟨e ‘ a,e ‘ b⟩ₖ ∈ R) : A ≤# (ω : V) := by
  classical
  let E := {a ∈ A; ∃ b ∈ A, a ∈ b}
  have hEA : E ⊆ A := sep_subset
  let Next : V → V → Prop := fun a b ↦ a ∈ b ∧ ∀ c ∈ A, a ∈ c → b = c ∨ b ∈ c
  have hd : ℒₛₑₜ-relation[V] Next := by unfold Next; definability
  have ht : ∀ a ∈ E, ∃ b ∈ A, Next a b := by
    intro a ha
    obtain ⟨_, z, hz, haz⟩ := mem_sep_iff.mp ha
    let B := {b ∈ A; a ∈ b}
    have hBA : B ⊆ A := sep_subset
    letI := hθ
    obtain ⟨b, hb, hLeast⟩ := (IsOrdinal.wellOrderOn_memRelOn_subset (subset_trans hBA hA)).2
      B (subset_refl _) (ne_empty_iff_isNonempty.mpr ⟨z, mem_sep_iff.mpr ⟨hz, haz⟩⟩)
    have hb' := mem_sep_iff.mp hb
    refine ⟨b, hb'.1, hb'.2, ?_⟩
    intro c hc hac
    rcases hLeast c (mem_sep_iff.mpr ⟨hc, hac⟩) with heq | hbc
    · exact Or.inl heq.symm
    · exact Or.inr (IsOrdinal.kpair_mem_memRelOn_iff.mp hbc).2.2
  obtain ⟨s, hs, hNext⟩ := hAC.select_definable_relation E A Next hd ht
  have hVal a (ha : a ∈ A) : e ‘ a ∈ X :=
    range_subset_of_mem_function he _ (value_mem_range he ha)
  have hS a (ha : a ∈ E) : s ‘ a ∈ A :=
    range_subset_of_mem_function hs _ (value_mem_range hs ha)
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction E (℘ X)
    (fun a ↦ orderOpenInterval R X (e ‘ a) (e ‘ (s ‘ a))) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_orderOpenInterval.mp hx).1))
  have hgVal a (ha : a ∈ E) : g ‘ a = orderOpenInterval R X (e ‘ a) (e ‘ (s ‘ a)) :=
    value_eq_of_kpair_mem hg ((hGraph a ha _).mpr rfl)
  have hSeparate : ∀ a ∈ E, ∀ b ∈ E, a ∈ b →
      ∀ x, x ∈ g ‘ a → x ∈ g ‘ b → False := by
    intro a ha b hb hab x hxa hxb
    rw [hgVal a ha] at hxa
    rw [hgVal b hb] at hxb
    have hxa' := mem_orderOpenInterval.mp hxa
    have hxb' := mem_orderOpenInterval.mp hxb
    have hxBelow : ⟨x, e ‘ b⟩ₖ ∈ R := by
      rcases (hNext a ha).2 b (hEA _ hb) hab with heq | hlt
      · simpa only [heq] using hxa'.2.2
      · exact h.1.trans hxa'.1 (hVal _ (hS a ha)) (hVal _ (hEA _ hb))
          hxa'.2.2 (hInc _ (hS a ha) _ (hEA _ hb) hlt)
    exact h.1.asymm hxa'.1 (hVal _ (hEA _ hb)) hxBelow hxb'.2.1
  have hCount : E ≤# (ω : V) := by
    apply hCCC.countable_index_set hg
    · intro a ha
      have haX := hVal _ (hEA _ ha)
      have hsX := hVal _ (hS a ha)
      have hlt := hInc _ (hEA _ ha) _ (hS a ha) (hNext a ha).1
      obtain ⟨x, hx, hax, hxs⟩ := h.2 _ haX _ hsX hlt
      rw [hgVal a ha]
      exact ⟨⟨x, mem_orderOpenInterval.mpr ⟨hx, hax, hxs⟩⟩, _, haX, _, hsX, rfl⟩
    · intro a ha b hb hne
      ext x
      constructor
      · intro hx
        have hh := mem_inter_iff.mp hx
        rcases hθ.trichotomy a (hA _ (hEA _ ha)) b (hA _ (hEA _ hb)) with hab | heq | hba
        · exact (hSeparate a ha b hb hab x hh.1 hh.2).elim
        · exact (hne heq).elim
        · exact (hSeparate b hb a ha hba x hh.2 hh.1).elim
      · intro hx
        exact (not_mem_empty hx).elim
  by_cases hLast : ∃ m ∈ A, ∀ b ∈ A, m ∉ b
  · obtain ⟨m, hm, hMax⟩ := hLast
    have hCover : A ⊆ E ∪ {m} := by
      intro a ha
      rcases hθ.trichotomy a (hA _ ha) m (hA _ hm) with ham | heq | hma
      · exact mem_union_iff.mpr (Or.inl (mem_sep_iff.mpr ⟨ha, m, hm, ham⟩))
      · exact mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr heq))
      · exact (hMax a ha hma).elim
    exact (cardLE_of_subset hCover).trans (hAC.union_cardLE_of_bound isCardinal_ω
      (subset_refl _) hCount ((IsFinite.singleton m).cardLE_of_omega_subset (subset_refl _)))
  · apply (cardLE_of_subset (Y := E) ?_).trans hCount
    intro a ha
    apply mem_sep_iff.mpr
    refine ⟨ha, ?_⟩
    by_contra hn
    exact hLast ⟨a, ha, fun b hb hab ↦ hn ⟨b, hb, hab⟩⟩

end LO.FirstOrder.SetTheory
