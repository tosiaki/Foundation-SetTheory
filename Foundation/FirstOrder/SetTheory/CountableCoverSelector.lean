module

public import Foundation.FirstOrder.SetTheory.BaireCategory

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Enumerate every admissible witness in a countably coded set, padding
missing codes with its least admissible witness. This works for an arbitrary
set of inputs, not only a countable one, and requires no choice. -/
theorem exists_countableCoverSelector {I B e : V} {R : V → V → Prop}
    (he : e ∈ (ω : V) ^ B) (hei : Injective e) (hR : ℒₛₑₜ-relation[V] R)
    (hTotal : ∀ i ∈ I, ∃ W ∈ B, R i W) :
    ∃ f ∈ B ^ (I ×ˢ (ω : V)),
      (∀ i ∈ I, ∀ k ∈ (ω : V), R i (f ‘ ⟨i, k⟩ₖ)) ∧
      ∀ i ∈ I, ∀ W ∈ B, R i W → ∃ k ∈ (ω : V), f ‘ ⟨i, k⟩ₖ = W := by
  classical
  letI := hR
  obtain ⟨q, hq, hqR⟩ := exists_leastCodeSelector he hei hR hTotal
  have hqB : ∀ i ∈ I, q ‘ i ∈ B := fun i hi ↦
    range_subset_of_mem_function hq _ (value_mem_range hq hi)
  have hInjVal {W Z : V} (hW : W ∈ B) (hZ : Z ∈ B) (hEq : e ‘ W = e ‘ Z) : W = Z := by
    obtain ⟨u, _, hWu⟩ := exists_of_mem_function he W hW
    obtain ⟨v, _, hZv⟩ := exists_of_mem_function he Z hZ
    have huv : u = v := (value_eq_of_kpair_mem he hWu).symm.trans
      (hEq.trans (value_eq_of_kpair_mem he hZv))
    subst v
    exact hei W Z u hWu hZv
  let S : V → V → Prop := fun p W ↦
    (W ∈ B ∧ R (kpair.π₁ p) W ∧ e ‘ W = kpair.π₂ p) ∨
      ((¬ ∃ Z ∈ B, R (kpair.π₁ p) Z ∧ e ‘ Z = kpair.π₂ p) ∧ W = q ‘ (kpair.π₁ p))
  have hS : ℒₛₑₜ-relation[V] S := by dsimp [S]; definability
  have hUnique : ∀ p ∈ I ×ˢ (ω : V), ∃! W, S p W := by
    intro p hp
    obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.mp hp
    simp only [S, kpair.π₁_kpair, kpair.π₂_kpair]
    by_cases hExists : ∃ W ∈ B, R i W ∧ e ‘ W = k
    · obtain ⟨W, hW, hRW, hCode⟩ := hExists
      refine ⟨W, Or.inl ⟨hW, hRW, hCode⟩, ?_⟩
      intro Z hZ
      rcases hZ with ⟨hZ, _, hCodeZ⟩ | ⟨hNo, _⟩
      · exact hInjVal hZ hW (hCodeZ.trans hCode.symm)
      · exact (hNo ⟨W, hW, hRW, hCode⟩).elim
    · refine ⟨q ‘ i, Or.inr ⟨hExists, rfl⟩, ?_⟩
      intro W hW
      rcases hW with ⟨hW, hRW, hCode⟩ | ⟨_, hEq⟩
      · exact (hExists ⟨W, hW, hRW, hCode⟩).elim
      · exact hEq
  obtain ⟨f, hFunc, hDom, hGraph⟩ := replacement_graph_exists_on_of_definableRelation
    (I ×ˢ (ω : V)) S hS hUnique
  have hSB : ∀ p ∈ I ×ˢ (ω : V), ∀ W, S p W → W ∈ B := by
    intro p hp W hW
    rcases hW with hW | ⟨_, hW⟩
    · exact hW.1
    · rw [hW]
      obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.mp hp
      simpa only [kpair.π₁_kpair] using hqB i hi
  have hf : f ∈ B ^ (I ×ˢ (ω : V)) := by
    letI := hFunc
    apply mem_function.intro
    · intro p hp
      obtain ⟨i, hi, W, _, rfl⟩ := mem_prod_iff.mp
        (subset_prod_of_mem_function (IsFunction.mem_function f) p hp)
      have hiI : i ∈ I ×ˢ (ω : V) := by rwa [hDom] at hi
      exact kpair_mem_iff.mpr ⟨hiI, hSB i hiI W ((hGraph i hiI W).mp hp)⟩
    · intro p hp
      obtain ⟨W, hW, huniq⟩ := hUnique p hp
      exact ⟨W, (hGraph p hp W).mpr hW, fun Z hZ ↦ huniq Z ((hGraph p hp Z).mp hZ)⟩
  have hValues : ∀ p ∈ I ×ˢ (ω : V), S p (f ‘ p) := by
    intro p hp
    obtain ⟨W, _, hW⟩ := exists_of_mem_function hf p hp
    rw [value_eq_of_kpair_mem hf hW]
    exact (hGraph p hp W).mp hW
  refine ⟨f, hf, ?_, ?_⟩
  · intro i hi k hk
    have h := hValues _ (kpair_mem_iff.mpr ⟨hi, hk⟩)
    simp only [S, kpair.π₁_kpair, kpair.π₂_kpair] at h
    rcases h with h | ⟨_, hEq⟩
    · exact h.2.1
    · rw [hEq]; exact hqR i hi
  · intro i hi W hW hRW
    have hk := range_subset_of_mem_function he _ (value_mem_range he hW)
    refine ⟨e ‘ W, hk, ?_⟩
    apply value_eq_of_kpair_mem hf
    apply (hGraph _ (kpair_mem_iff.mpr ⟨hi, hk⟩) W).mpr
    simp only [S, kpair.π₁_kpair, kpair.π₂_kpair]
    exact Or.inl ⟨hW, hRW, trivial⟩

end LO.FirstOrder.SetTheory
