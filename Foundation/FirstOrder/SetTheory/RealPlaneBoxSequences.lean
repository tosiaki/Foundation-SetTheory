module

public import Foundation.FirstOrder.SetTheory.RealBoxVolumeRepresentation
public import Foundation.FirstOrder.SetTheory.RealPlaneSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The endpoint-pair relation uses the fixed zero tuple for an empty box.
Nonempty boxes have their unique lower and upper endpoint tuples. -/
def IsRealPlaneBoxEndpointPair (C v : V) : Prop :=
  (C = ∅ ∧ v = ⟨realPlanePoint realZero realZero, realPlanePoint realZero realZero⟩ₖ) ∨
    ∃ a ∈ realCoordinateSpace (2 : V), ∃ b ∈ realCoordinateSpace (2 : V),
      C ≠ ∅ ∧ C = realHalfOpenBox (2 : V) a b ∧ v = ⟨a, b⟩ₖ

instance IsRealPlaneBoxEndpointPair.definable :
    ℒₛₑₜ-relation[V] IsRealPlaneBoxEndpointPair := by
  unfold IsRealPlaneBoxEndpointPair
  definability

theorem IsRealPlaneBoxEndpointPair.mem_product {C v : V}
    (h : IsRealPlaneBoxEndpointPair C v) :
    v ∈ realCoordinateSpace (2 : V) ×ˢ realCoordinateSpace (2 : V) := by
  rcases h with ⟨_, rfl⟩ | ⟨a, ha, b, hb, _, _, rfl⟩
  · exact kpair_mem_iff.mpr ⟨realPlanePoint_mem realZero_mem_reals realZero_mem_reals,
      realPlanePoint_mem realZero_mem_reals realZero_mem_reals⟩
  · exact kpair_mem_iff.mpr ⟨ha, hb⟩

theorem IsRealPlaneBoxEndpointPair.box_eq {C v : V}
    (h : IsRealPlaneBoxEndpointPair C v) :
    C = realHalfOpenBox (2 : V) (kpair.π₁ v) (kpair.π₂ v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, _, b, _, _, hBox, rfl⟩
  · simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    symm
    apply realHalfOpenBox_eq_empty_of_bad_coordinate (i := (0 : V)) (by simp)
    intro hlt
    exact realLT_not_reverse_realLE hlt (realLE_refl hlt.1)
  · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hBox

/-- This is unique-witness selection, not a choice principle. -/
theorem exists_unique_realPlaneBoxEndpointPair {C : V}
    (hC : C ∈ realHalfOpenBoxes (2 : V)) :
    ∃! v, IsRealPlaneBoxEndpointPair C v := by
  classical
  by_cases hEmpty : C = ∅
  · refine ⟨⟨realPlanePoint realZero realZero, realPlanePoint realZero realZero⟩ₖ,
      Or.inl ⟨hEmpty, rfl⟩, ?_⟩
    intro v hv
    rcases hv with ⟨_, hv⟩ | ⟨a, _, b, _, hNe, _, _⟩
    · exact hv
    · exact False.elim (hNe hEmpty)
  · obtain ⟨a, ha, b, hb, hBox⟩ := (mem_realHalfOpenBoxes.mp hC).resolve_left hEmpty
    refine ⟨⟨a, b⟩ₖ, Or.inr ⟨a, ha, b, hb, hEmpty, hBox, rfl⟩, ?_⟩
    intro v hv
    rcases hv with ⟨hE, _⟩ | ⟨c, hc, d, hd, _, hOther, hv⟩
    · exact False.elim (hEmpty hE)
    · have hNeBox : realHalfOpenBox (2 : V) a b ≠ ∅ :=
        fun he ↦ hEmpty (hBox.trans he)
      obtain ⟨hac, hbd⟩ := realHalfOpenBox_endpoints_unique ha hb hc hd hNeBox
        (hBox.symm.trans hOther)
      simpa only [← hac, ← hbd] using hv

/-- Every internal family of source plane boxes admits concrete endpoint
families, on arbitrary index sets. A bounded unique-witness graph supplies
the endpoint pairs; definable projections give the two endpoint families.
The canonical pair relation is retained, including the zero tuple for empty
boxes. Even countable box covers need no endpoint-choice axiom. -/
theorem exists_realPlaneBoxCanonicalEndpointSequences {I f : V}
    (hf : f ∈ (realHalfOpenBoxes (2 : V)) ^ I) :
    ∃ a ∈ (realCoordinateSpace (2 : V)) ^ I,
      ∃ b ∈ (realCoordinateSpace (2 : V)) ^ I,
        (∀ i ∈ I, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
        (∀ i ∈ I, IsRealPlaneBoxEndpointPair (f ‘ i) ⟨a ‘ i, b ‘ i⟩ₖ) := by
  let Y := realCoordinateSpace (2 : V) ×ˢ realCoordinateSpace (2 : V)
  let e := {q ∈ I ×ˢ Y;
    IsRealPlaneBoxEndpointPair (f ‘ (kpair.π₁ q)) (kpair.π₂ q)}
  have he : e ∈ Y ^ I := by
    apply mem_function.intro sep_subset
    intro i hi
    obtain ⟨v, hv, hUnique⟩ := exists_unique_realPlaneBoxEndpointPair
      (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    refine ⟨v, ?_, ?_⟩
    · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hi, hv.mem_product⟩,
        by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hv⟩
    · intro w hw
      apply hUnique w
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hw).2
  have hPairs : ∀ i ∈ I, IsRealPlaneBoxEndpointPair (f ‘ i) (e ‘ i) := by
    intro i hi
    obtain ⟨v, _, hiv⟩ := exists_of_mem_function he i hi
    have hv : IsRealPlaneBoxEndpointPair (f ‘ i) v := by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hiv).2
    simpa only [value_eq_of_kpair_mem he hiv] using hv
  have hLower : ∀ i ∈ I, kpair.π₁ (e ‘ i) ∈ realCoordinateSpace (2 : V) := by
    intro i hi
    obtain ⟨a, ha, b, _, hPair⟩ := mem_prod_iff.mp (hPairs i hi).mem_product
    simpa only [hPair, kpair.π₁_kpair] using ha
  have hUpper : ∀ i ∈ I, kpair.π₂ (e ‘ i) ∈ realCoordinateSpace (2 : V) := by
    intro i hi
    obtain ⟨a, _, b, hb, hPair⟩ := mem_prod_iff.mp (hPairs i hi).mem_product
    simpa only [hPair, kpair.π₂_kpair] using hb
  obtain ⟨a, ha, hA⟩ := graph_exists_mem_function_of_definableFunction I
    (realCoordinateSpace (2 : V)) (fun i ↦ kpair.π₁ (e ‘ i)) (by definability) hLower
  obtain ⟨b, hb, hB⟩ := graph_exists_mem_function_of_definableFunction I
    (realCoordinateSpace (2 : V)) (fun i ↦ kpair.π₂ (e ‘ i)) (by definability) hUpper
  have hAVal i hi : a ‘ i = kpair.π₁ (e ‘ i) :=
    value_eq_of_kpair_mem ha ((hA i hi _).mpr rfl)
  have hBVal i hi : b ‘ i = kpair.π₂ (e ‘ i) :=
    value_eq_of_kpair_mem hb ((hB i hi _).mpr rfl)
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro i hi
    rw [hAVal i hi, hBVal i hi]
    exact (hPairs i hi).box_eq
  · intro i hi
    rw [hAVal i hi, hBVal i hi]
    obtain ⟨x, _, y, _, hPair⟩ := mem_prod_iff.mp (hPairs i hi).mem_product
    simpa only [hPair, kpair.π₁_kpair, kpair.π₂_kpair] using hPairs i hi

/-- Endpoint sequences for an arbitrary internal box family. This is the
original box-identity interface to the canonical endpoint construction. -/
theorem exists_realPlaneBoxEndpointSequences {I f : V}
    (hf : f ∈ (realHalfOpenBoxes (2 : V)) ^ I) :
    ∃ a ∈ (realCoordinateSpace (2 : V)) ^ I,
      ∃ b ∈ (realCoordinateSpace (2 : V)) ^ I,
        ∀ i ∈ I, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) := by
  obtain ⟨a, ha, b, hb, hBoxes, _⟩ := exists_realPlaneBoxCanonicalEndpointSequences hf
  exact ⟨a, ha, b, hb, hBoxes⟩

end LO.FirstOrder.SetTheory
