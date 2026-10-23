module

public import Foundation.FirstOrder.SetTheory.TransitiveSetCardinality
public import Foundation.FirstOrder.SetTheory.RegularityCriterion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭]

/-- Being a limit ordinal is absolute for transitive membership models.
An ambient successor predecessor already belongs to the transitive carrier. -/
theorem isLimitOrdinal_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    IsLimitOrdinal a ↔ IsLimitOrdinal a.val := by
  have hz := transitiveSubtype_zero_val hU
  constructor
  · intro ha
    refine ⟨(isOrdinal_subtype_iff hU a).mp ha.1, ?_, ?_⟩
    · intro he
      apply ha.2.1
      exact Subtype.ext (he.trans hz.symm)
    · rintro ⟨b, hb⟩
      have hba : b ∈ a.val := by rw [hb]; simp
      let bU : U := ⟨b, hU a.val a.property b hba⟩
      apply ha.2.2
      refine ⟨bU, Subtype.ext ?_⟩
      exact hb.trans (transitiveSubtype_succ_val hU bU).symm
  · intro ha
    refine ⟨(isOrdinal_subtype_iff hU a).mpr ha.1, ?_, ?_⟩
    · intro he
      exact ha.2.1 ((congrArg Subtype.val he).trans hz)
    · rintro ⟨b, hb⟩
      exact ha.2.2 ⟨b.val,
        (congrArg Subtype.val hb).trans (transitiveSubtype_succ_val hU b)⟩

/-- Native increasing cofinal maps agree with their ambient graphs.
There is no external well-foundedness or choice hypothesis. -/
theorem isCofinalFunction_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f α X : U) :
    IsCofinalFunction f α X ↔ IsCofinalFunction f.val α.val X.val := by
  have hRange := range_subtype_val hU f
  have hUnion : (⋃ˢ range f).val = ⋃ˢ range f.val :=
    (transitiveSubtype_sUnion_val hU (range f)).trans (congrArg sUnion hRange)
  constructor
  · intro hf
    refine ⟨⟨(mem_function_subtype_iff hU f α X).mp hf.mem_function, ?_⟩, ?_⟩
    · intro β hβ γ hγ hβγ
      let b : U := ⟨β, hU α.val α.property β hβ⟩
      let c : U := ⟨γ, hU α.val α.property γ hγ⟩
      have hi := hf.1.2 b hβ c hγ hβγ
      change (f ‘ b).val ∈ (f ‘ c).val at hi
      simpa only [value_subtype_val hU f b, value_subtype_val hU f c] using hi
    · refine ⟨?_, ?_⟩
      · simpa only [hRange] using (subset_subtype_iff hU (range f) X).mp hf.2.1
      · exact hUnion.symm.trans (congrArg Subtype.val hf.2.2)
  · intro hf
    refine ⟨⟨(mem_function_subtype_iff hU f α X).mpr hf.mem_function, ?_⟩, ?_⟩
    · intro β hβ γ hγ hβγ
      change (f ‘ β).val ∈ (f ‘ γ).val
      rw [value_subtype_val hU f β, value_subtype_val hU f γ]
      exact hf.1.2 β.val hβ γ.val hγ hβγ
    · refine ⟨?_, Subtype.ext ?_⟩
      · apply (subset_subtype_iff hU (range f) X).mpr
        simpa only [hRange] using hf.2.1
      · exact hUnion.trans hf.2.2

/-- Full powerset closure makes every short ambient cofinal graph available
inside the carrier. Consequently regularity of limit ordinals is absolute. -/
theorem isRegular_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (κ : U)
    (hκ : IsLimitOrdinal κ.val) : IsRegular κ ↔ IsRegular κ.val := by
  have hκU := (isLimitOrdinal_subtype_iff hU κ).mpr hκ
  rw [hκU.isRegular_iff_no_short_cofinalFunction,
    hκ.isRegular_iff_no_short_cofinalFunction]
  constructor
  · intro h β hβ f hf
    let βU : U := ⟨β, hU κ.val κ.property β hβ⟩
    have hfU : f ∈ U := mem_of_mem_function_subtype hU hPow
      (X := βU) (Y := κ) hf.mem_function
    exact h βU hβ ⟨f, hfU⟩
      ((isCofinalFunction_subtype_iff hU ⟨f, hfU⟩ βU κ).mpr hf)
  · intro h β hβ f hf
    exact h β.val hβ f.val ((isCofinalFunction_subtype_iff hU f β κ).mp hf)

end LO.FirstOrder.SetTheory
