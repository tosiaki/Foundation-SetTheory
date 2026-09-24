module

public import Foundation.FirstOrder.SetTheory.NonstationaryIdeal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def diagonalUnion (D α : V) : V :=
  sep α (fun x ↦ ∃ i ∈ x, x ∈ D ‘ i) (by definability)

@[simp] theorem mem_diagonalUnion {D α x : V} :
    x ∈ diagonalUnion D α ↔ x ∈ α ∧ ∃ i ∈ x, x ∈ D ‘ i := mem_sep_iff

instance diagonalUnion.definable : ℒₛₑₜ-function₂[V] diagonalUnion := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U D α ↦ ∀ x, x ∈ U ↔
      x ∈ α ∧ ∃ i ∈ x, x ∈ D ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = diagonalUnion (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_diagonalUnion]

theorem compl_diagonalUnion {D E α : V} (hα : IsOrdinal α)
    (hE : ∀ i ∈ α, E ‘ i = α \ (D ‘ i)) :
    α \ diagonalUnion D α = diagonalIntersection E α := by
  ext x
  simp only [mem_sdiff_iff, mem_diagonalUnion, mem_diagonalIntersection]
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun i hi ↦ ?_⟩
    rw [hE i (hα.transitive x hx i hi)]
    exact mem_sdiff_iff.mpr ⟨hx, fun hm ↦ hn ⟨hx, i, hi, hm⟩⟩
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun hu ↦ ?_⟩
    obtain ⟨_, i, hi, hm⟩ := hu
    have hh := hall i hi
    rw [hE i (hα.transitive x hx i hi)] at hh
    exact (mem_sdiff_iff.mp hh).2 hm

variable [V ⊧ₘ* 𝗭𝗙]

theorem diagonalIntersection_mem_clubFilter (hAC : HasChoice V) {D κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, D ‘ i ∈ clubFilter κ) :
    diagonalIntersection D κ ∈ clubFilter κ := by
  obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction (℘ κ)
  have hc (i : V) (hi : i ∈ κ) :
      IsClubInOrdinal (q ‘ (clubsWithin (D ‘ i) κ)) κ ∧ (q ‘ (clubsWithin (D ‘ i) κ)) ⊆ D ‘ i := by
    obtain ⟨_, C, hC, hCD⟩ := mem_clubFilter.mp (hD i hi)
    apply mem_clubsWithin.mp
    exact hq _ (fun C hC ↦ mem_power_iff.mpr (mem_clubsWithin.mp hC).1.1.2.1)
      ⟨C, mem_clubsWithin.mpr ⟨hC, hCD⟩⟩
  obtain ⟨e, he, heSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ κ)
    (fun i ↦ q ‘ (clubsWithin (D ‘ i) κ)) (by definability)
    (fun i hi ↦ mem_power_iff.mpr (hc i hi).1.1.2.1)
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = q ‘ (clubsWithin (D ‘ i) κ) :=
    value_eq_of_kpair_mem he ((heSpec i hi _).mpr rfl)
  have hClub := diagonalIntersection_club hκ hreg hω (fun i hi ↦ (hv i hi).symm ▸ (hc i hi).1)
  refine mem_clubFilter.mpr ⟨fun x hx ↦ (mem_diagonalIntersection.mp hx).1,
    diagonalIntersection e κ, hClub, ?_⟩
  intro x hx
  obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
  refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
  have hiκ := hκ.1.transitive x hx i hi
  exact (hc i hiκ).2 x (hv i hiκ ▸ hall i hi)

theorem diagonalUnion_nonstationary (hAC : HasChoice V) {D κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, D ‘ i ∈ nonstationaryIdeal κ) :
    diagonalUnion D κ ∈ nonstationaryIdeal κ := by
  obtain ⟨e, he, heSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ κ)
    (fun i ↦ κ \ (D ‘ i)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_sdiff_iff.mp hx).1))
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = κ \ (D ‘ i) :=
    value_eq_of_kpair_mem he ((heSpec i hi _).mpr rfl)
  have hClub := diagonalIntersection_mem_clubFilter hAC hκ hreg hω
    (fun i hi ↦ (hv i hi).symm ▸ (mem_nonstationaryIdeal.mp (hD i hi)).2)
  exact mem_nonstationaryIdeal.mpr ⟨fun x hx ↦ (mem_diagonalUnion.mp hx).1,
    (compl_diagonalUnion hκ.1 hv).symm ▸ hClub⟩

/-- Every bounded subset is nonstationary. The witnessing final segment is canonical. -/
theorem bounded_nonstationary {A κ b : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hb : b ∈ κ) (hA : A ⊆ succ b) :
    A ∈ nonstationaryIdeal κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hsi := hlim.succ_mem hb
  let C := κ \ succ b
  have hC : IsClubInOrdinal C κ := by
    have hClosed : IsClosedInOrdinal C κ := by
      refine ⟨hκ.1, fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
      intro δ hδ hd
      refine mem_sdiff_iff.mpr ⟨hδ, fun hs ↦ ?_⟩
      have he : C ∩ δ = ∅ := by
        ext x
        simp only [not_mem_empty, iff_false]
        intro hx
        have hxc := mem_sdiff_iff.mp (mem_inter_iff.mp hx).1
        exact hxc.2 ((hκ.1.of_mem hsi).transitive δ hs x (mem_inter_iff.mp hx).2)
      have hh := hd.2.2
      rw [he] at hh
      exact hd.2.1 (by simpa [zero_def] using hh.symm)
    refine ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive y (hClosed.2.1 y hy) x hxy
    · intro x hx
      letI := hκ.1.of_mem hx
      letI := hκ.1.of_mem hb
      have hw (t : V) (ht : t ∈ κ) (hbt : b ⊆ t) (hxt : x ⊆ t) : x ∈ ⋃ˢ C := by
        have hst := hlim.succ_mem ht
        have hn : succ t ∉ succ b := by
          intro hh
          have hbts : b ∈ succ t := by
            letI := hκ.1.of_mem ht
            rcases IsOrdinal.subset_iff.mp hbt with he | hm
            · exact he.symm ▸ mem_succ_self t
            · exact mem_succ_iff.mpr (Or.inr hm)
          have hs : succ b ⊆ succ t := by
            intro y hy
            rcases mem_succ_iff.mp hy with he | hm
            · exact he ▸ hbts
            · exact (hκ.1.of_mem hst).transitive b hbts y hm
          exact mem_irrefl (succ t) (hs _ hh)
        have hxs : x ∈ succ t := by
          letI := hκ.1.of_mem ht
          rcases IsOrdinal.subset_iff.mp hxt with he | hm
          · exact he.symm ▸ mem_succ_self t
          · exact mem_succ_iff.mpr (Or.inr hm)
        exact mem_sUnion_iff.mpr ⟨succ t, mem_sdiff_iff.mpr ⟨hst, hn⟩, hxs⟩
      rcases IsOrdinal.subset_or_supset (α := b) (β := x) with hs | hs
      · exact hw x hx hs (subset_refl x)
      · exact hw b hb (subset_refl b) hs
  refine mem_nonstationaryIdeal_iff.mpr ⟨subset_trans hA (hκ.1.transitive _ hsi), C, hC, ?_⟩
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  exact (mem_sdiff_iff.mp (mem_inter_iff.mp hx).1).2 (hA x (mem_inter_iff.mp hx).2)

end LO.FirstOrder.SetTheory
