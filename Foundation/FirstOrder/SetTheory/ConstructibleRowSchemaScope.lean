module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaSyntax
public import Foundation.FirstOrder.SetTheory.ConstructibleTaggedSchemaDisquotation
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedTemplateCongruence

@[expose] public section
namespace LO.FirstOrder.SetTheory.RankTaggedSchema
open InternalSetFormulaTemplate SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Terms" => internalSetTerms (ω : V) (0 : V)
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)

/-- Native state at an occurrence underneath m of the schema's binders.
The source retains the three external parameter slots; the target only
has the binders of the template. -/
structure Scope (D name : V) (m : ℕ) (Γ b f c g : V) : Prop where
  sequent : IsInternalSetSequent Γ
  source : b ∈ Terms ^ ((3+m : ℕ) : V)
  target : c ∈ Terms ^ (m : V)
  subst : f ∈ Terms ^ (ω : V)
  read : ∀ i : Fin m, b ‘ (i.val : V) = c ‘ (i.val : V)
  free : RowFreeReadbacks D Γ g (b ‘ ((paramSlot m 0).val : V))
  nameAt : RowHFNameIn Γ (b ‘ ((paramSlot m 2).val : V)) name

private theorem shiftNamed {Γ Δ t c : V} (ht : Term t) (h : RowHFNameIn Γ t c)
    (hΔ : IsInternalSetSequent Δ) (inc : internalSetShiftSequent Γ ⊆ Δ) :
    RowHFNameIn Δ (internalSetTermFreeShift t) c := by
  have hs := h.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) ht] at hs
  exact hs.weaken (hΔ.insert (hs.sequent.2 _ (by simp))) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (inc _ hx)))

theorem Scope.atSource {D name : V} {m : ℕ} {Γ b f c g : V}
    (s : Scope D name m Γ b f c g) (i : Fin (3+m)) : Term (b ‘ (i.val : V)) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function s.source _ (value_mem_range s.source ((mem_natCast_iff_exists_fin (3+m) _).mpr ⟨i,rfl⟩)))

theorem Scope.openBinder {D name : V} {m : ℕ} {Γ b f c g : V} (s : Scope D name m Γ b f c g) :
    Scope D name (m+1) (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) (internalSetOpenedBoundMap c) (internalSetOpenedFreeMap g) := by
  let Δ := insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := s.sequent.shift.insert (isInternalSetFormula_quoteSetSemisentence (ω : V) isConstructibleFormula).syntacticFree.neg
  have inc : internalSetShiftSequent Γ ⊆ Δ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  have slot (i : Fin 3) : (internalSetOpenedBoundMap b) ‘ ((paramSlot (m+1) i).val : V) =
      internalSetTermFreeShift (b ‘ ((paramSlot m i).val : V)) := by
    have he : (paramSlot (m+1) i).val = (paramSlot m i).val + 1 := by simp [paramSlot,Fin.addNat,Nat.add_assoc]
    rw [he,num_succ_def]
    exact internalSetOpenedBoundMap_succ (ofNat_mem_ω _) s.source ((mem_natCast_iff_exists_fin (3+m) _).mpr ⟨_,rfl⟩)
  refine ⟨hΔ,?_,?_,internalSetOpenedFreeMap_mem_function s.subst,?_,?_,?_⟩
  · simpa only [Nat.add_succ,num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) s.source
  · simpa only [num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) s.target
  · exact opened_agree (d := 3) (e := 0) s.source (by simpa using s.target) s.read
  · rw [slot,internalSetOpenedFreeMap_eq_freeShiftTuple s.free.1]
    exact s.free.shift_weaken hΔ inc
  · rw [slot]
    exact shiftNamed (s.atSource _) s.nameAt hΔ inc

/-- It is enough to compare each hole in a valid scope. Negative
occurrences and repeated holes do not require any additional data. -/
theorem Scope.holes {n m : ℕ} {D name T Γ b f c g : V} {H K : HoleFamily n V} (z : InternalSetFormulaTemplate n m)
    (s : Scope D name m Γ b f c g)
    (pointwise : ∀ {l : ℕ} {Γ' b' f' c' g' : V} (τ : Fin n → Fin l), Scope D name l Γ' b' f' c' g' →
      InternalSetSignedEquivalenceIn T Γ' (internalSetSubst (ω : V) 0 b' f' (H τ)) (internalSetSubst (ω : V) 0 c' g' (K τ))) :
    HoleComparisons T G H K z Γ b f c g := by
  induction z generalizing Γ b f c g with
  | rel => trivial
  | hole τ => exact pointwise τ s
  | neg _ ih => exact ih s
  | and _ _ ih jh | or _ _ ih jh => exact ⟨ih s,jh s⟩
  | all _ ih | exs _ ih => exact ih s.openBinder

theorem Scope.root {D Γ ε A p name g : V} (free : RowFreeReadbacks D Γ g ε)
    (hA : Term A) (hp : Term p) (hn : RowHFNameIn Γ p name) :
    Scope D name 0 Γ (quoteNativeTuple ![ε,A,p]) internalSetFreeIdentityMap ∅ g := by
  let b : Fin 3 → V := ![ε,A,p]
  have hb : ∀ i, Term (b i) := by simpa [b,Fin.forall_fin_succ] using And.intro free.2.1 ⟨hA,hp⟩
  refine ⟨hn.sequent.subset (by intro x hx; simp [hx]),quoteNativeTuple_mem_function b (fun i ↦ mem_internalSetTerms.mpr (hb i)),?_,internalSetFreeIdentityMap_mem_function,(fun i ↦ i.elim0),?_,?_⟩
  · simpa using (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  · rw [quoteNativeTuple_value]; exact free
  · rw [quoteNativeTuple_value]; exact hn

end LO.FirstOrder.SetTheory.RankTaggedSchema
