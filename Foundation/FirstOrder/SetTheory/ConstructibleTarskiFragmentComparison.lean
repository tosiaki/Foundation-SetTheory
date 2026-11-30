module

public import Foundation.FirstOrder.SetTheory.InternalSetTarskiFragmentComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicFamilyWitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
local notation "L[" E "]" => Language.setWithRelations E
variable [s : Structure L[E] V] [Structure.Eq L[E] V] [Structure.Mem L[E] V]
    [V ⊧ₘ* (expandedSetZFAxioms E).toTheory] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The same limit stage handles all formula codes in the transitive set D
and all internal finite assignments. It suffices for the supplied truth
candidate to satisfy its clauses on that fragment, for tuples of the stage.
No truth predicate on the entire constructible universe is postulated. -/
theorem expandedSetZF_constructible_fragment_comparison
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    (X ε : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ((∀ n v, IsInternalAssignment (constructibleHierarchy δ) n v →
        NativeFragmentClausesAt IsConstructible R D X ε n v) →
       ∀ n p v, p ∈ D → IsInternalSetFormula X n p → IsInternalAssignment (constructibleHierarchy δ) n v →
        (R v p ↔ InternalSetEval (constructibleHierarchy δ) X ε v p)) := by
  letI := hR
  letI : L[E]-function₁[V] kpair.π₁ := definable_in_setExpansion hred (by infer_instance)
  letI : L[E]-function₁[V] kpair.π₂ := definable_in_setExpansion hred (by infer_instance)
  letI : L[E]-function₂[V] internalSetIntrinsicPrepend :=
    definable_in_setExpansion hred internalSetIntrinsicPrepend.definable
  let W (i v w : V) := kpair.π₁ i = (0 : V) ↔ R (internalSetIntrinsicPrepend w v) (kpair.π₂ i)
  have hW : L[E]-relation₃[V] W := by unfold W; definability
  obtain ⟨δ,hδ,hβδ,hFind⟩ := expandedSetZF_constructible_family_witness_closure hred W hW ((2 : V) ×ˢ D) hβ
  let A := constructibleHierarchy δ
  obtain ⟨T,hT⟩ := expandedSetZF_separation_definable hred (internalFiniteAssignments A ×ˢ D)
    (fun z ↦ R (kpair.π₁ z) (kpair.π₂ z)) (by definability)
  have ht (p : V) (hp : p ∈ D) (n v : V) (hv : IsInternalAssignment A n v) :
      ⟨v,p⟩ₖ ∈ T ↔ R v p := by
    rw [hT]
    simp only [kpair_mem_iff, kpair.π₁_kpair,kpair.π₂_kpair,hp,hv.mem_internalFiniteAssignments,and_self,true_and]
  refine ⟨δ,hδ,hβδ,fun hLaw n p v hDp hp hv ↦ ?_⟩
  apply nativeFragment_agrees_of_witness_closure hD IsConstructible R
    (fun w hw ↦ isConstructible_of_mem_constructibleHierarchy hδ.1 hw) ht hLaw _ hp hDp hv
  intro q hq m u hu
  have tag (j : V) (hj : j ∈ (2 : V)) :=
    hFind ⟨j,q⟩ₖ (kpair_mem_iff.mpr ⟨hj,hq⟩) m u hu
  constructor
  · simpa only [W,kpair.π₁_kpair,kpair.π₂_kpair,iff_self,true_iff] using tag 0 (by simp)
  · simpa only [W,kpair.π₁_kpair,kpair.π₂_kpair,one_ne_zero,false_iff] using tag 1 (by simp)

end LO.FirstOrder.SetTheory
