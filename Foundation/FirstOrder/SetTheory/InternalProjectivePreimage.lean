module

public import Foundation.FirstOrder.SetTheory.InternalProjectivePrepend
public import Foundation.FirstOrder.SetTheory.BinaryFirstContinuous

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Continuous-preimage preservation proved by internal natural-number
induction, rather than induction over external standard numerals. -/
theorem internalProjectiveSigma_preimage_all :
    ∀ n ∈ (ω : V), ∀ f S T A,
      IsContinuousMap f S T → IsTopologicalSpace S → IsTopologicalSpace T →
      A ∈ internalProjectiveSigma T n →
      filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n := by
  let P := fun n : V ↦ ∀ f S T A,
    IsContinuousMap f S T → IsTopologicalSpace S → IsTopologicalSpace T →
    A ∈ internalProjectiveSigma T n →
    filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n
  letI : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
  have hP : ℒₛₑₜ-predicate[V] P := by
    let Body := fun n f S T A : V ↦
      ¬ IsContinuousMap f S T ∨ ¬ IsTopologicalSpace S ∨ ¬ IsTopologicalSpace T ∨
      A ∉ internalProjectiveSigma T n ∨
      filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n
    have hBody : ℒₛₑₜ-relation₅[V] Body := by
      have hCont := Language.DefinableRel₃.comp (L := ℒₛₑₜ) (P := IsContinuousMap (V := V))
        (Language.DefinableFunction.projection (k := 5) 1)
        (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)
      have hS := Language.DefinablePred.comp (L := ℒₛₑₜ) (P := IsTopologicalSpace (V := V))
        (Language.DefinableFunction.projection (k := 5) 2)
      have hT := Language.DefinablePred.comp (L := ℒₛₑₜ) (P := IsTopologicalSpace (V := V))
        (Language.DefinableFunction.projection (k := 5) 3)
      have hSigmaT := Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (F := internalProjectiveSigma (V := V))
        (Language.DefinableFunction.projection (k := 5) 3) (Language.DefinableFunction.projection 0)
      have hSigmaS := Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (F := internalProjectiveSigma (V := V))
        (Language.DefinableFunction.projection (k := 5) 2) (Language.DefinableFunction.projection 0)
      have hSpace := Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (F := Topology.space (V := V))
        (Language.DefinableFunction.projection (k := 5) 2)
      have hPull := Language.DefinableFunction₃.comp (L := ℒₛₑₜ) (F := filterPreimage (V := V))
        (Language.DefinableFunction.projection (k := 5) 1) hSpace
        (Language.DefinableFunction.projection 4)
      have hIn := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun x y : V ↦ x ∈ y)
        (Language.DefinableFunction.projection (k := 5) 4) hSigmaT
      have hOut := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun x y : V ↦ x ∈ y) hPull hSigmaS
      exact hCont.not.or (hS.not.or (hT.not.or (hIn.not.or hOut)))
    letI := hBody
    have hd : ℒₛₑₜ-predicate[V] (fun n ↦ ∀ f S T A,
        ¬ IsContinuousMap f S T ∨ ¬ IsTopologicalSpace S ∨ ¬ IsTopologicalSpace T ∨
        A ∉ internalProjectiveSigma T n ∨
        filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n) := by
      exact (Language.DefinableRel₅.comp (P := Body)
        (Language.DefinableFunction.projection (k := 5) 4)
        (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 2)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)).all.all.all.all
    apply hd.of_iff
    intro v
    dsimp only [P]
    simp only [imp_iff_not_or]
  apply naturalNumber_induction (P := P) hP
  · intro f S T A hf hS hT hA
    have hAnalytic : IsClosedBaireProjection T A := by
      simpa only [zero_def, mem_internalProjectiveSigma_zero] using hA
    obtain ⟨C, hC, rfl⟩ := hAnalytic
    rw [zero_def, mem_internalProjectiveSigma_zero]
    refine ⟨_, (hf.binaryFirstMap hS baireSpace_isTopologicalSpace).closed_preimage hC, ?_⟩
    simpa only [space_binaryProductSpace] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V))
        (R := C) hf.1
  · intro n hn ih f S T A hf hS hT hA
    rw [internalProjectiveSigma_succ hn, mem_projectionFamily] at hA
    obtain ⟨_, C, hC, rfl⟩ := hA
    let g := LO.FirstOrder.SetTheory.binaryFirstMap (Topology.space S) (Topology.space T)
      (Topology.space (baireSpace : V)) f
    have hg : IsContinuousMap g (binaryProductSpace S (baireSpace : V))
        (binaryProductSpace T (baireSpace : V)) :=
      hf.binaryFirstMap hS baireSpace_isTopologicalSpace
    have hComp := ih g _ _ _ hg
      (binaryProductSpace_isTopologicalSpace hS baireSpace_isTopologicalSpace)
      (binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace)
      (mem_internalProjectivePi.mp hC).2
    have hPull : filterPreimage g
        (Topology.space (binaryProductSpace S (baireSpace : V))) C ∈
        internalProjectivePi (binaryProductSpace S (baireSpace : V)) n := by
      apply mem_internalProjectivePi.mpr
      refine ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
      rw [← filterPreimage_complement hg.1]
      exact hComp
    rw [internalProjectiveSigma_succ hn, mem_projectionFamily]
    refine ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, _, hPull, ?_⟩
    simpa only [space_binaryProductSpace, g] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V))
        (R := C) hf.1

theorem IsContinuousMap.internalProjectiveSigma_preimage {n f S T A : V}
    (hn : n ∈ (ω : V)) (hf : IsContinuousMap f S T)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ∈ internalProjectiveSigma T n) :
    filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n :=
  internalProjectiveSigma_preimage_all n hn f S T A hf hS hT hA

theorem IsContinuousMap.internalProjectivePi_preimage {n f S T A : V}
    (hn : n ∈ (ω : V)) (hf : IsContinuousMap f S T)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ∈ internalProjectivePi T n) :
    filterPreimage f (Topology.space S) A ∈ internalProjectivePi S n := by
  apply mem_internalProjectivePi.mpr
  refine ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.internalProjectiveSigma_preimage hn hS hT (mem_internalProjectivePi.mp hA).2

end LO.FirstOrder.SetTheory
