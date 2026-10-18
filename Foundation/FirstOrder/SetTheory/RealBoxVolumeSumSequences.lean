module

public import Foundation.FirstOrder.SetTheory.RealBoxCoordinatePartition
public import Foundation.FirstOrder.SetTheory.RealFiniteSumAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Real volumes and running sums for an internally enumerated family of boxes. -/
def IsRealBoxVolumeSumSequence (n A B s p : V) : Prop :=
  IsRealPartialSumSequence s p ∧
    ∀ m ∈ (ω : V), s ‘ m = realBoxVolume n (A ‘ m) (B ‘ m)

instance IsRealBoxVolumeSumSequence.definable :
    ℒₛₑₜ-relation₅[V] IsRealBoxVolumeSumSequence := by
  unfold IsRealBoxVolumeSumSequence
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  exact Language.Definable.substitution
    (f := ![(fun v : Fin 6 → V ↦ (v 4) ‘ (v 0)),
      (fun v ↦ realBoxVolume (v 1) ((v 2) ‘ (v 0)) ((v 3) ‘ (v 0)))])
    Language.Definable.eq (by
      intro i
      fin_cases i
      · exact Language.DefinableFunction₂.comp (F := value) (.projection 4) (.projection 0)
      · exact Language.DefinableFunction₃.comp (F := realBoxVolume) (.projection 1)
          (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.projection 0))
          (Language.DefinableFunction₂.comp (F := value) (.projection 3) (.projection 0)))

theorem exists_realBoxVolumeSumSequence {n A B : V} (hn : n ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V)) :
    ∃ s p, IsRealBoxVolumeSumSequence n A B s p := by
  have hF : ℒₛₑₜ-function₁[V] (fun m ↦ realBoxVolume n (A ‘ m) (B ‘ m)) :=
    Language.DefinableFunction₃.comp (F := realBoxVolume) (.const n)
      (Language.DefinableFunction₂.comp (F := value) (.const A) (.projection 0))
      (Language.DefinableFunction₂.comp (F := value) (.const B) (.projection 0))
  obtain ⟨s, hs, hsg⟩ := graph_exists_mem_function_of_definableFunction ω reals
    (fun m ↦ realBoxVolume n (A ‘ m) (B ‘ m)) hF (fun m hm ↦
      realBoxVolume_mem_reals hn
        (range_subset_of_mem_function hA _ (value_mem_range hA hm))
        (range_subset_of_mem_function hB _ (value_mem_range hB hm)))
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hs
  exact ⟨s, p, hp, fun m hm ↦ value_eq_of_kpair_mem hs ((hsg m hm _).mpr rfl)⟩

/-- Cutting every member of a finite box enumeration in one coordinate preserves
the total sum of volumes. The cut position may vary from box to box. -/
theorem IsRealBoxVolumeSumSequence.prefix_coordinate_cuts {n N k A B U L s p t q v r : V}
    (hOriginal : IsRealBoxVolumeSumSequence n A B s p)
    (hLeft : IsRealBoxVolumeSumSequence n A U t q)
    (hRight : IsRealBoxVolumeSumSequence n L B v r)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hk : k ∈ n)
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hU : U ∈ realCoordinateSpace n ^ (ω : V))
    (hL : L ∈ realCoordinateSpace n ^ (ω : V))
    (hAt : ∀ m ∈ N, (U ‘ m) ‘ k = (L ‘ m) ‘ k)
    (hLower : ∀ m ∈ N, realLE ((A ‘ m) ‘ k) ((U ‘ m) ‘ k))
    (hUpper : ∀ m ∈ N, realLE ((U ‘ m) ‘ k) ((B ‘ m) ‘ k))
    (hOff : ∀ m ∈ N, ∀ i ∈ n, i ≠ k →
      (U ‘ m) ‘ i = (B ‘ m) ‘ i ∧ (L ‘ m) ‘ i = (A ‘ m) ‘ i) :
    p ‘ N = realAdd (q ‘ N) (r ‘ N) := by
  apply hLeft.1.prefix_add hRight.1 hOriginal.1 hN
  intro m hm
  have hmω := IsOrdinal.ω.transitive _ hN _ hm
  rw [hOriginal.2 m hmω, hLeft.2 m hmω, hRight.2 m hmω]
  exact realBoxVolume_coordinate_cut hn hk
    (range_subset_of_mem_function hA _ (value_mem_range hA hmω))
    (range_subset_of_mem_function hB _ (value_mem_range hB hmω))
    (range_subset_of_mem_function hU _ (value_mem_range hU hmω))
    (range_subset_of_mem_function hL _ (value_mem_range hL hmω))
    (hAt m hm) (hLower m hm) (hUpper m hm) (hOff m hm)

end LO.FirstOrder.SetTheory
