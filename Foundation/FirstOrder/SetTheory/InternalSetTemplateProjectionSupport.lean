module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeRuleProjection
public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps
public import Foundation.FirstOrder.SetTheory.NativeFiniteTupleGraphs

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private noncomputable abbrev projectionTuple {n m : ℕ} (σ : Fin n → Fin m) : V :=
  quoteNativeTuple (fun i ↦ internalSetBvar ((σ i).val : V))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem projectionTuple_typed {n m : ℕ} (σ : Fin n → Fin m) (D : V) :
    projectionTuple σ ∈ internalSetTerms D (m : V) ^ (n : V) :=
  quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
    ⟨ofNat_mem_ω m,(mem_natCast_iff_exists_fin m _).mpr ⟨σ i,rfl⟩⟩))

private theorem boundRename_on {n m : ℕ} (σ : Fin n → Fin m) {D p : V} (hD : D ⊆ (ω : V)) (hp : IsInternalSetFormula D (n : V) p) :
    internalSetBoundRename σ p = internalSetSubst D (m : V) (projectionTuple σ) (internalSetFreeIdentity D) p := by
  apply internalSetSubst_eq_of_agree hp (ofNat_mem_ω m) (ofNat_mem_ω m) (internalSetBoundRenamingMap_mem_function σ)
    (projectionTuple_typed σ D) (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m))
    (internalSetFreeIdentity_mem_function (ofNat_mem_ω m)) hD (subset_refl D)
  · intro j hj
    obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin n j).mp hj
    exact (internalSetBoundRenamingMap_value σ i).trans (quoteNativeTuple_value (fun j ↦ internalSetBvar ((σ j).val : V)) i).symm
  · intro j hj
    exact (internalSetFreeIdentityMap_value (hD j hj)).trans (internalSetFreeIdentity_value hj).symm

theorem IsInternalSetFormula.boundRename_on {n m : ℕ} {D p : V} (hp : IsInternalSetFormula D (n : V) p)
    (hD : D ⊆ (ω : V)) (σ : Fin n → Fin m) : IsInternalSetFormula D (m : V) (internalSetBoundRename σ p) := by
  rw [SetTheory.boundRename_on σ hD hp]
  exact hp.subst (ofNat_mem_ω m) (projectionTuple_typed σ D) (internalSetFreeIdentity_mem_function (ofNat_mem_ω m))

/-- A renamed native predicate reads just the selected bound arguments;
all free names may be interpreted by any zero-context term map on D. -/
theorem internalSetSubst_boundRename_select {n m : ℕ} (σ : Fin n → Fin m) {D p b f : V}
    (hp : IsInternalSetFormula D (n : V) p) (hD : D ⊆ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ (m : V)) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) :
    internalSetSubst (ω : V) 0 b f (internalSetBoundRename σ p) =
      internalSetSubst (ω : V) 0 (quoteNativeTuple (fun i ↦ b ‘ ((σ i).val : V))) f p := by
  rw [boundRename_on σ hD hp]
  apply internalSetSubst_comp hp (D₁ := D) (D₂ := D) (D₃ := D)
  have ht (i : Fin n) := range_subset_of_mem_function hb _ (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr ⟨σ i,rfl⟩))
  refine ⟨ofNat_mem_ω m,zero_mem_ω,zero_mem_ω,projectionTuple_typed σ D,internalSetFreeIdentity_mem_function (ofNat_mem_ω m),
    hb,hf,quoteNativeTuple_mem_function _ ht,hf,subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin n j).mp hj
    change internalSetTermSubst b f ((quoteNativeTuple _) ‘ (i.val : V)) = _
    rw [quoteNativeTuple_value,internalSetTermSubst_bvar,quoteNativeTuple_value]
  · intro j hj; rw [internalSetFreeIdentity_value hj,internalSetTermSubst_fvar]

end LO.FirstOrder.SetTheory
