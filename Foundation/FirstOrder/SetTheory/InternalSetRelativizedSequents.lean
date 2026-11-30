module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaRelativization
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Relativize each formula of a native sequent. Replacement acts on the
actual set of formulas, not a list of quotations. -/
noncomputable def internalSetRelativizeSequent (G Γ : V) : V :=
  image (classFunctionRestriction (internalSetRelativize G) (by definability) Γ) Γ

@[simp] theorem mem_internalSetRelativizeSequent {G Γ q : V} :
    q ∈ internalSetRelativizeSequent G Γ ↔ ∃ p ∈ Γ, q = internalSetRelativize G p := by
  simp [internalSetRelativizeSequent,mem_image_iff]

instance internalSetRelativizeSequent.definable :
    ℒₛₑₜ-function₂[V] internalSetRelativizeSequent := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Δ G Γ ↦ ∀ q,
      q ∈ Δ ↔ ∃ p ∈ Γ, q = internalSetRelativize G p) := by definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff,mem_internalSetRelativizeSequent]
  rfl

theorem IsInternalSetSequent.relativize {G Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hG : IsInternalSetFormula (ω : V) (1 : V) G) :
    IsInternalSetSequent (internalSetRelativizeSequent G Γ) := by
  let f := classFunctionRestriction (internalSetRelativize G) (by definability) Γ
  have hDom : domain f = Γ := domain_classFunctionRestriction _ _ _
  refine ⟨hΓ.1.image_of_mem_function (IsFunction.mem_function f) (by rw [hDom]),?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_internalSetRelativizeSequent.mp hq
  exact (hΓ.2 p hp).relativize hG

@[simp] theorem internalSetRelativizeSequent_empty (G : V) :
    internalSetRelativizeSequent G ∅ = ∅ := by ext; simp

@[simp] theorem internalSetRelativizeSequent_insert (G p Γ : V) :
    internalSetRelativizeSequent G (insert p Γ) =
      insert (internalSetRelativize G p) (internalSetRelativizeSequent G Γ) := by
  ext q
  simp only [mem_internalSetRelativizeSequent,mem_insert]
  constructor
  · rintro ⟨r,hr,rfl⟩
    rcases hr with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr ⟨r,hr,rfl⟩
  · rintro (rfl | ⟨r,hr,rfl⟩)
    · exact ⟨p,Or.inl rfl,rfl⟩
    · exact ⟨r,Or.inr hr,rfl⟩

theorem internalSetRelativizeSequent_mono (G : V) {Γ Δ : V} (h : Γ ⊆ Δ) :
    internalSetRelativizeSequent G Γ ⊆ internalSetRelativizeSequent G Δ := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_internalSetRelativizeSequent.mp hq
  exact mem_internalSetRelativizeSequent.mpr ⟨p,h p hp,rfl⟩

/-- Extra side formulas (in particular, free-variable guards) survive
the translated cut. No bound on the external size of the sequent is used. -/
theorem InternalSetTaitProvable.relativized_cut {T G Γ Δ p : V}
    (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hΓ : IsInternalSetSequent Γ) (hΔ : IsInternalSetSequent Δ)
    (hp : IsInternalSetOpenFormula p)
    (hpos : InternalSetTaitProvable T (insert (internalSetRelativize G p)
      (internalSetRelativizeSequent G Γ ∪ Δ)))
    (hneg : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetNeg p))
      (internalSetRelativizeSequent G Γ ∪ Δ))) :
    InternalSetTaitProvable T (internalSetRelativizeSequent G Γ ∪ Δ) := by
  rw [internalSetRelativize_neg hp hG] at hneg
  exact hpos.cut hneg ((hΓ.relativize hG).union hΔ) (hp.relativize hG)

end LO.FirstOrder.SetTheory
