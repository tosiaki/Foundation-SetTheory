module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionComposition
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIdentity
public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenaming

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem empty_term_map (X n : V) :
    (∅ : V) ∈ internalSetTerms X n ^ (∅ : V) :=
  (IsInternalAssignment.empty (internalSetTerms X n)).2

/-- Fixed external renaming templates compose literally on arbitrary
native closed formula codes. Only the finite tuple maps are checked at
external indices; the formula itself is handled by native induction. -/
theorem internalSetClosedBoundRename_comp {n m l : ℕ}
    (σ : Fin n → Fin m) (τ : Fin m → Fin l) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetClosedBoundRename τ (internalSetClosedBoundRename σ p) =
      internalSetClosedBoundRename (τ ∘ σ) p := by
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (n : V) ∅ (m : V) (internalSetClosedBoundRenamingMap σ) ∅ ∅
      ∅ (l : V) (internalSetClosedBoundRenamingMap τ) ∅ ∅
      (l : V) (internalSetClosedBoundRenamingMap (τ ∘ σ)) ∅ ∅ := by
    refine ⟨ofNat_mem_ω m,ofNat_mem_ω l,ofNat_mem_ω l,
      internalSetClosedBoundRenamingMap_mem_function σ,empty_term_map _ _,
      internalSetClosedBoundRenamingMap_mem_function τ,empty_term_map _ _,
      internalSetClosedBoundRenamingMap_mem_function (τ ∘ σ),empty_term_map _ _,
      empty_subset _,empty_subset _,empty_subset _,?_,?_⟩
    · intro i hi
      obtain ⟨a,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
      rw [internalSetClosedBoundRenamingMap_value σ a,internalSetTermSubst_bvar,
        internalSetClosedBoundRenamingMap_value τ (σ a),
        internalSetClosedBoundRenamingMap_value (τ ∘ σ) a]
      rfl
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

/-- Identity of a closed finite renaming is a native syntax identity,
not merely equivalence of evaluations and not a quotation restriction. -/
theorem internalSetClosedBoundRename_id {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetClosedBoundRename (id : Fin n → Fin n) p = p := by
  have hFix : InternalSetSubstMapsFixOn (∅ : V) (n : V) ∅ (n : V)
      (internalSetClosedBoundRenamingMap (id : Fin n → Fin n)) ∅ ∅ := by
    refine ⟨ofNat_mem_ω n,internalSetClosedBoundRenamingMap_mem_function id,
      empty_term_map _ _,empty_subset _,?_,?_⟩
    · intro i hi
      obtain ⟨a,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
      exact internalSetClosedBoundRenamingMap_value id a
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_eq_self hp hFix

end LO.FirstOrder.SetTheory
