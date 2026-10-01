module

public import Foundation.FirstOrder.SetTheory.MeasureFiniteCutoff
public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def natCoordinateTail (F X n k : V) : V :=
  {x ∈ X; (F ‘ x) ‘ n ∉ k}

@[simp] theorem mem_natCoordinateTail {F X n k x : V} :
    x ∈ natCoordinateTail F X n k ↔ x ∈ X ∧ (F ‘ x) ‘ n ∉ k := by
  simp only [natCoordinateTail, mem_sep_iff]

instance natCoordinateTail.fixed_definable (F X : V) :
    ℒₛₑₜ-function₂[V] (natCoordinateTail F X) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A n k ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ (F ‘ x) ‘ n ∉ k) := by definability
  apply hd.of_iff
  intro v
  change v 0 = natCoordinateTail F X (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_natCoordinateTail]

theorem IsMeasureOn.exists_coordinate_cutoff {μ X F n ε : V}
    (h : IsMeasureOn μ (℘ X) X) (hF : F ∈ ((ω : V) ^ (ω : V)) ^ X)
    (hn : n ∈ (ω : V)) (hε : realLT realZero ε) :
    ∃ k ∈ (ω : V), realLT (μ ‘ (natCoordinateTail F X n k)) ε := by
  let C : V → V := fun m ↦ {x ∈ X; (F ‘ x) ‘ n = m}
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A m ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ (F ‘ x) ‘ n = m) := by definability
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (℘ X) C hCd
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_sep_iff.mp hx).1))
  have hval (m : V) (hm : m ∈ (ω : V)) : f ‘ m = C m :=
    value_eq_of_kpair_mem hf ((hg m hm _).mpr rfl)
  have hcover : ⋃ˢ (range f) = X := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
    · intro hx
      have hxF := range_subset_of_mem_function hF _ (value_mem_range hF hx)
      have hm := range_subset_of_mem_function hxF _ (value_mem_range hxF hn)
      exact mem_sUnion_iff.mpr ⟨C ((F ‘ x) ‘ n),
        (hval _ hm) ▸ value_mem_range hf hm, mem_sep_iff.mpr ⟨hx, rfl⟩⟩
  obtain ⟨k, hk, he⟩ := h.exists_finite_cutoff hf hcover hε
  have htail : X \ ⋃ˢ (f “ k) = natCoordinateTail F X n k := by
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_sdiff_iff, mem_natCoordinateTail]
    constructor
    · rintro ⟨hx, hout⟩
      refine ⟨hx, ?_⟩
      intro hm
      have hmω := IsOrdinal.ω.transitive _ hk _ hm
      have hp := (hg _ hmω (C ((F ‘ x) ‘ n))).mpr rfl
      exact hout (mem_sUnion_iff.mpr ⟨_, mem_image_iff.mpr ⟨_, hm, hp⟩, mem_sep_iff.mpr ⟨hx, rfl⟩⟩)
    · rintro ⟨hx, hout⟩
      refine ⟨hx, ?_⟩
      intro hu
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hu
      obtain ⟨m, hm, hmA⟩ := mem_image_iff.mp hA
      have heA := (hg m (IsOrdinal.ω.transitive _ hk _ hm) A).mp hmA
      exact hout ((mem_sep_iff.mp (heA ▸ hxA)).2.symm ▸ hm)
  exact ⟨k, hk, htail ▸ he⟩

theorem IsMeasureOn.exists_coordinate_cutoffs {μ X F a : V}
    (h : IsMeasureOn μ (℘ X) X) (hF : F ∈ ((ω : V) ^ (ω : V)) ^ X)
    (ha : ∀ n ∈ (ω : V), realLT realZero (a ‘ n)) (hAC : HasChoice V) :
    ∃ g ∈ (ω : V) ^ (ω : V),
      ∀ n ∈ (ω : V), realLT (μ ‘ (natCoordinateTail F X n (g ‘ n))) (a ‘ n) := by
  let C : V → V := fun n ↦ {k ∈ (ω : V); realLT (μ ‘ (natCoordinateTail F X n k)) (a ‘ n)}
  letI hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A n ↦ ∀ k, k ∈ A ↔ k ∈ (ω : V) ∧
      realLT (μ ‘ (natCoordinateTail F X n k)) (a ‘ n)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (ω : V)
  have hsel (n : V) (hn : n ∈ (ω : V)) : c ‘ (C n) ∈ C n := by
    apply hc (C n) (fun _ hk ↦ (mem_sep_iff.mp hk).1)
    obtain ⟨k, hk, he⟩ := h.exists_coordinate_cutoff hF hn (ha n hn)
    exact ⟨k, mem_sep_iff.mpr ⟨hk, he⟩⟩
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (ω : V)
    (fun n ↦ c ‘ (C n)) (by definability) (fun n hn ↦ (mem_sep_iff.mp (hsel n hn)).1)
  refine ⟨g, hg, ?_⟩
  intro n hn
  rw [value_eq_of_kpair_mem hg ((hgraph n hn _).mpr rfl)]
  exact (mem_sep_iff.mp (hsel n hn)).2

end LO.FirstOrder.SetTheory
