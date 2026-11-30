module

public import Foundation.FirstOrder.SetTheory.OrderedImageWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Least valid lifted presentation of one output, with respect to the
original quotient comparison. Distinct presentations may have equal images. -/
def IsLeastLiftedFiberCode {C V : Type*} (P : C → Prop) (F : C → V → Prop)
    (lt : C → C → Prop) (c : C) (y : V) : Prop :=
  P c ∧ F c y ∧ ∀ e, P e → F e y → ¬ lt e c

section
variable {C V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Pullback of the ORIGINAL least-output-fiber condition. No injectivity,
functionhood of f, well-foundedness, or choice principle is assumed. -/
theorem isLeastLiftedFiberCode_iff {R D f : V}
    (P : C → Prop) (F : C → V → Prop) (lt : C → C → Prop) (π : C → V)
    (hR : IsStrictLinearOrderOn R D)
    (hπ : ∀ c, P c → π c ∈ D)
    (hOnto : ∀ d ∈ D, ∃ c, P c ∧ π c = d)
    (hF : ∀ c, P c → ∀ y, F c y ↔ (⟨π c,y⟩ₖ : V) ∈ f)
    (hLt : ∀ c, P c → ∀ d, P d → (lt c d ↔ (⟨π c,π d⟩ₖ : V) ∈ R))
    (c : C) (y : V) :
    IsLeastLiftedFiberCode P F lt c y ↔ P c ∧ IsLeastFiberCode R D f (π c) y := by
  constructor
  · intro h
    refine ⟨h.1,hπ c h.1,(hF c h.1 y).mp h.2.1,?_⟩
    intro z hz hzy
    obtain ⟨e,he,hπe⟩ := hOnto z hz
    have hFe : F e y := (hF e he y).mpr (by simpa only [hπe] using hzy)
    rcases hR.trichotomy (hπ c h.1) hz with hcz | hEq | hzc
    · exact Or.inr hcz
    · exact Or.inl hEq.symm
    · have hEc : lt e c := (hLt e he c h.1).mpr (by simpa only [hπe] using hzc)
      exact (h.2.2 e he hFe hEc).elim
  · rintro ⟨hc,hLeast⟩
    refine ⟨hc,(hF c hc y).mpr hLeast.2.1,?_⟩
    intro e he hFe hEc
    have hRow := (hF e he y).mp hFe
    have hEcR := (hLt e he c hc).mp hEc
    rcases hLeast.2.2 (π e) (hπ e he) hRow with hEq | hCE
    · rw [hEq] at hEcR
      exact hR.irrefl (hπ c hc) hEcR
    · exact hR.asymm (hπ e he) (hπ c hc) hEcR hCE

/-- Output comparisons can be witnessed by lifted least codes even when
many presentations denote the same original code. No syntactic tie-break
may be inserted before this original quotient comparison. -/
theorem orderedImageLt_iff_exists_liftedFiberCodes {R D f x y : V}
    (P : C → Prop) (F : C → V → Prop) (lt : C → C → Prop) (π : C → V)
    (hR : IsStrictLinearOrderOn R D)
    (hπ : ∀ c, P c → π c ∈ D)
    (hOnto : ∀ d ∈ D, ∃ c, P c ∧ π c = d)
    (hF : ∀ c, P c → ∀ y, F c y ↔ (⟨π c,y⟩ₖ : V) ∈ f)
    (hLt : ∀ c, P c → ∀ d, P d → (lt c d ↔ (⟨π c,π d⟩ₖ : V) ∈ R)) :
    orderedImageLt R D f x y ↔
      ∃ c d : C, IsLeastLiftedFiberCode P F lt c x ∧
        IsLeastLiftedFiberCode P F lt d y ∧ lt c d := by
  constructor
  · rintro ⟨a,ha,b,hb,hAx,hBy,hAB⟩
    obtain ⟨c,hc,hπc⟩ := hOnto a ha
    obtain ⟨d,hd,hπd⟩ := hOnto b hb
    have hC : IsLeastFiberCode R D f (π c) x := by
      rw [hπc]
      exact hAx
    have hD : IsLeastFiberCode R D f (π d) y := by
      rw [hπd]
      exact hBy
    refine ⟨c,d,
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt c x).mpr ⟨hc,hC⟩,
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt d y).mpr ⟨hd,hD⟩,?_⟩
    exact (hLt c hc d hd).mpr (by simpa only [hπc,hπd] using hAB)
  · rintro ⟨c,d,hC,hD,hCD⟩
    obtain ⟨hc,hcLeast⟩ :=
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt c x).mp hC
    obtain ⟨hd,hdLeast⟩ :=
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt d y).mp hD
    exact ⟨π c,hπ c hc,π d,hπ d hd,hcLeast,hdLeast,(hLt c hc d hd).mp hCD⟩

end
end LO.FirstOrder.SetTheory
