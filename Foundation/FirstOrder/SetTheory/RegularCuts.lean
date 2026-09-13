module

public import Foundation.FirstOrder.SetTheory.BooleanCompletion
public import Mathlib.Order.Heyting.Regular

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Only reflexivity and transitivity on P are needed for cut calculus.
For Boolean algebras P will be the nonzero elements. -/
def IsCutPreorderOn (P R : V) : Prop :=
  (∀ x ∈ P, ⟨x, x⟩ₖ ∈ R) ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ t ∈ P, ⟨x, y⟩ₖ ∈ R → ⟨y, t⟩ₖ ∈ R → ⟨x, t⟩ₖ ∈ R

def IsDownwardCut (P R U : V) : Prop :=
  U ⊆ P ∧ ∀ x ∈ U, ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U

instance IsDownwardCut.definable : ℒₛₑₜ-relation₃[V] IsDownwardCut := by
  unfold IsDownwardCut
  definability

noncomputable def principalCut (P R a : V) : V := {x ∈ P ; ⟨x, a⟩ₖ ∈ R}
@[simp] theorem mem_principalCut {P R a x : V} : x ∈ principalCut P R a ↔ x ∈ P ∧ ⟨x, a⟩ₖ ∈ R := mem_sep_iff
instance principalCut.definable : ℒₛₑₜ-function₃[V] principalCut := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U P R a : V ↦ ∀ x, x ∈ U ↔ x ∈ P ∧ ⟨x, a⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = principalCut (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_principalCut]

/-- Heyting implication for downward cuts. Its value at the empty second
argument is precisely the cut of elements incompatible with U. -/
noncomputable def cutImp (P R U W : V) : V :=
  {x ∈ P ; ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U → y ∈ W}
@[simp] theorem mem_cutImp {P R U W x : V} :
    x ∈ cutImp P R U W ↔ x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U → y ∈ W := mem_sep_iff
instance cutImp.definable : ℒₛₑₜ-function₄[V] cutImp := by
  have hd : ℒₛₑₜ-relation₅[V] (fun T P R U W : V ↦ ∀ x, x ∈ T ↔
    x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U → y ∈ W) := by definability
  apply hd.of_iff
  intro v
  change v 0 = cutImp (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_cutImp]

noncomputable def cutNeg (P R U : V) : V := cutImp P R U ∅
noncomputable def regularizeCut (P R U : V) : V := cutNeg P R (cutNeg P R U)
instance cutNeg.definable : ℒₛₑₜ-function₃[V] cutNeg := by
  unfold cutNeg
  exact Language.DefinableFunction₄.comp (F := cutImp) (by definability) (by definability)
    (by definability) (by definability)
instance regularizeCut.definable : ℒₛₑₜ-function₃[V] regularizeCut := by unfold regularizeCut; definability
@[simp] theorem mem_cutNeg {P R U x : V} :
    x ∈ cutNeg P R U ↔ x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∉ U := by
  simp [cutNeg]

/-- A regular cut is a fixed point of double incompatibility. The
equivalent nonmembership-witness characterization is proved below. -/
def IsRegularCut (P R U : V) : Prop := IsDownwardCut P R U ∧ regularizeCut P R U = U
instance IsRegularCut.definable : ℒₛₑₜ-relation₃[V] IsRegularCut := by unfold IsRegularCut; definability
noncomputable def regularCuts (P R : V) : V := {U ∈ ℘ P ; IsRegularCut P R U}
@[simp] theorem mem_regularCuts {P R U : V} : U ∈ regularCuts P R ↔ IsRegularCut P R U := by
  simp only [regularCuts, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩
instance regularCuts.definable : ℒₛₑₜ-function₂[V] regularCuts := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Q P R : V ↦ ∀ U, U ∈ Q ↔ IsRegularCut P R U) := by definability
  apply hd.of_iff
  intro v
  change v 0 = regularCuts (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_regularCuts]

namespace IsCutPreorderOn
variable {P R : V} (h : IsCutPreorderOn P R)

theorem empty_cut : IsDownwardCut P R ∅ := by
  exact ⟨empty_subset P, fun _ hx ↦ False.elim (not_mem_empty hx)⟩
theorem whole_cut : IsDownwardCut P R P := ⟨subset_refl P, fun _ _ _ hy _ ↦ hy⟩
theorem inter_cut {U W : V} (hU : IsDownwardCut P R U) (hW : IsDownwardCut P R W) :
    IsDownwardCut P R (U ∩ W) := by
  refine ⟨fun x hx ↦ hU.1 x (mem_inter_iff.mp hx).1, ?_⟩
  intro x hx y hy hyx
  exact mem_inter_iff.mpr ⟨hU.2 x (mem_inter_iff.mp hx).1 y hy hyx, hW.2 x (mem_inter_iff.mp hx).2 y hy hyx⟩
theorem union_cut {U W : V} (hU : IsDownwardCut P R U) (hW : IsDownwardCut P R W) :
    IsDownwardCut P R (U ∪ W) := by
  constructor
  · intro x hx
    exact (mem_union_iff.mp hx).elim (hU.1 x) (hW.1 x)
  · intro x hx y hy hyx
    exact mem_union_iff.mpr ((mem_union_iff.mp hx).imp (fun hx ↦ hU.2 x hx y hy hyx) (fun hx ↦ hW.2 x hx y hy hyx))
include h
theorem imp_cut (U W : V) : IsDownwardCut P R (cutImp P R U W) := by
  refine ⟨sep_subset, ?_⟩
  intro x hx y hy hyx
  obtain ⟨hxP, hx⟩ := mem_cutImp.mp hx
  exact mem_cutImp.mpr ⟨hy, fun t ht hty htU ↦ hx t ht (h.2 t ht y hy x hxP hty hyx) htU⟩

/-- Proof-only Heyting interface on internal sets. Only finite set operations
are used here; arbitrary external collections are never internalized. -/
noncomputable def cutHeyting : HeytingAlgebra {U : V // IsDownwardCut P R U} where
  le U W := U.val ⊆ W.val
  le_refl U := subset_refl U.val
  le_trans _ _ _ := subset_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (subset_antisymm h₁ h₂)
  sup U W := ⟨U.val ∪ W.val, union_cut U.property W.property⟩
  inf U W := ⟨U.val ∩ W.val, inter_cut U.property W.property⟩
  le_sup_left _ _ := fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)
  le_sup_right _ _ := fun _ hx ↦ mem_union_iff.mpr (Or.inr hx)
  sup_le _ _ _ h₁ h₂ := fun x hx ↦ (mem_union_iff.mp hx).elim (h₁ x) (h₂ x)
  inf_le_left _ _ := fun _ hx ↦ (mem_inter_iff.mp hx).1
  inf_le_right _ _ := fun _ hx ↦ (mem_inter_iff.mp hx).2
  le_inf _ _ _ h₁ h₂ := fun x hx ↦ mem_inter_iff.mpr ⟨h₁ x hx, h₂ x hx⟩
  top := ⟨P, whole_cut⟩
  le_top U := U.property.1
  bot := ⟨∅, empty_cut⟩
  bot_le U := empty_subset U.val
  himp U W := ⟨cutImp P R U.val W.val, h.imp_cut _ _⟩
  compl U := ⟨cutNeg P R U.val, h.imp_cut _ _⟩
  himp_bot _ := rfl
  le_himp_iff U W T := by
    constructor
    · intro hSub x hx
      obtain ⟨hxU, hxW⟩ := mem_inter_iff.mp hx
      exact (mem_cutImp.mp (hSub x hxU)).2 x (U.property.1 x hxU) (h.1 x (U.property.1 x hxU)) hxW
    · intro hSub x hx
      exact mem_cutImp.mpr ⟨U.property.1 x hx, fun y hy hyx hyW ↦
        hSub y (mem_inter_iff.mpr ⟨U.property.2 x hx y hy hyx, hyW⟩)⟩

theorem neg_cut (U : V) : IsDownwardCut P R (cutNeg P R U) := h.imp_cut U ∅
theorem regularize_cut (U : V) : IsDownwardCut P R (regularizeCut P R U) := h.neg_cut _

theorem subset_regularize {U : V} (hU : IsDownwardCut P R U) : U ⊆ regularizeCut P R U := by
  letI := h.cutHeyting
  exact (le_compl_compl (a := (⟨U, hU⟩ : {U : V // IsDownwardCut P R U})))

theorem regularize_mono {U W : V} (hUW : U ⊆ W) : regularizeCut P R U ⊆ regularizeCut P R W := by
  intro x hx
  obtain ⟨hxP, hx⟩ := mem_cutNeg.mp hx
  refine mem_cutNeg.mpr ⟨hxP, ?_⟩
  intro y hy hyx hyN
  apply hx y hy hyx
  exact mem_cutNeg.mpr ⟨hy, fun t ht hty htU ↦ (mem_cutNeg.mp hyN).2 t ht hty (hUW t htU)⟩

theorem neg_regular {U : V} (hU : IsDownwardCut P R U) : IsRegularCut P R (cutNeg P R U) := by
  letI := h.cutHeyting
  exact ⟨h.neg_cut U, congrArg Subtype.val (Heyting.isRegular_compl
    (⟨U, hU⟩ : {U : V // IsDownwardCut P R U}))⟩

theorem regularize_regular (U : V) : IsRegularCut P R (regularizeCut P R U) :=
  h.neg_regular (h.neg_cut U)

theorem regularize_least {U W : V} (hUW : U ⊆ W) (hW : IsRegularCut P R W) :
    regularizeCut P R U ⊆ W := hW.2 ▸ h.regularize_mono hUW

theorem regular_iff_witness {U : V} (hU : IsDownwardCut P R U) :
    IsRegularCut P R U ↔ ∀ x ∈ P, x ∉ U →
      ∃ y ∈ P, ⟨y, x⟩ₖ ∈ R ∧ y ∈ cutNeg P R U := by
  classical
  constructor
  · intro hReg x hx hxU
    have hxN : x ∉ regularizeCut P R U := hReg.2.symm ▸ hxU
    simpa only [regularizeCut, mem_cutNeg, hx, true_and, not_forall, not_not, exists_prop] using hxN
  · intro hW
    refine ⟨hU, subset_antisymm ?_ (h.subset_regularize hU)⟩
    intro x hx
    by_contra hxU
    obtain ⟨y, hy, hyx, hyN⟩ := hW x (mem_cutNeg.mp hx).1 hxU
    exact (mem_cutNeg.mp hx).2 y hy hyx hyN

theorem mem_regularize_iff {U x : V} : x ∈ regularizeCut P R U ↔
    x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → IsNonempty (principalCut P R y ∩ U) := by
  classical
  simp only [regularizeCut, mem_cutNeg, not_and, not_forall, not_not, exists_prop,
    IsNonempty, mem_inter_iff, mem_principalCut]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy hyx ↦ ?_⟩
    obtain ⟨t, ht, hty, htU⟩ := h y hy hyx hy
    exact ⟨t, mem_inter_iff.mpr ⟨mem_principalCut.mpr ⟨ht, hty⟩, htU⟩⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy hyx _ ↦ ?_⟩
    obtain ⟨t, ht⟩ := h y hy hyx
    obtain ⟨htC, htU⟩ := mem_inter_iff.mp ht
    exact ⟨t, (mem_principalCut.mp htC).1, (mem_principalCut.mp htC).2, htU⟩

theorem intersection_regular {H : V} (hH : ∀ U ∈ H, IsRegularCut P R U) :
    IsRegularCut P R (intersectionWithin P H) := by
  have hCut : IsDownwardCut P R (intersectionWithin P H) := by
    refine ⟨sep_subset, ?_⟩
    intro x hx y hy hyx
    exact mem_intersectionWithin.mpr ⟨hy, fun U hU ↦ (hH U hU).1.2 x
      ((mem_intersectionWithin.mp hx).2 U hU) y hy hyx⟩
  refine ⟨hCut, subset_antisymm ?_ (h.subset_regularize hCut)⟩
  intro x hx
  exact mem_intersectionWithin.mpr ⟨(h.regularize_cut _).1 x hx, fun U hU ↦
    h.regularize_least (fun t ht ↦ (mem_intersectionWithin.mp ht).2 U hU) (hH U hU) x hx⟩

end IsCutPreorderOn
end LO.FirstOrder.SetTheory
