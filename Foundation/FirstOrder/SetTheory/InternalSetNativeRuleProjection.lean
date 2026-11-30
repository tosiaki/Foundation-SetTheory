module

public import Foundation.FirstOrder.SetTheory.InternalSetSatisfactionReplay
public import Foundation.FirstOrder.SetTheory.InternalSetSchemaQuotationWithNames
public import Foundation.FirstOrder.SetTheory.InternalSetHFBoundedInstances
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Reindexing an arbitrary native formula and then opening its binders
is the same raw code as opening the original with the projected tuple.
No standardness of the formula, its free names or the terms is required. -/
theorem internalSetSubst_boundRename_project {n m : ℕ} (σ : Fin n → Fin m)
    {p b a : V} (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (ha : a ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hRead : ∀ i : Fin n, b ‘ ((σ i).val : V) = a ‘ (i.val : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetBoundRename σ p) =
      internalSetSubst (ω : V) 0 a internalSetFreeIdentityMap p := by
  apply internalSetSubst_comp hp (D₁ := ω) (D₂ := ω) (D₃ := ω)
  refine ⟨ofNat_mem_ω m,zero_mem_ω,zero_mem_ω,internalSetBoundRenamingMap_mem_function σ,
    internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m),hb,
    internalSetFreeIdentityMap_mem_function,ha,internalSetFreeIdentityMap_mem_function,
    subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
    rw [internalSetBoundRenamingMap_value,internalSetTermSubst_bvar]
    exact hRead j
  · intro x hx
    rw [internalSetFreeIdentityMap_value hx,internalSetTermSubst_fvar]
    exact internalSetFreeIdentityMap_value hx

/-- Reverse weakening for a fixed rule used with a larger native tuple. -/
theorem nativeRuleInstance_project {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence ℒₛₑₜ n) {b a : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (ha : a ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hRead : ∀ i : Fin n, b ‘ ((σ i).val : V) = a ‘ (i.val : V)) :
    nativeRuleInstance b (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) ▹ φ) =
      nativeRuleInstance a φ := by
  unfold nativeRuleInstance quoteSetSemisentence
  rw [← internalSetBoundRename_quoteFormulaWithNames σ Empty.elim (fun i ↦ i.elim)]
  exact internalSetSubst_boundRename_project σ
    (isInternalSetFormula_quoteSetSemisentence (ω : V) φ) hb ha hRead

/-- Compile a bounded fact naming only the selected slots of a native
tuple. In particular unrelated slots may denote sets which are not HF. -/
theorem nativeRuleInstance_bounded_from_selected_names {n m : ℕ} (σ : Fin n → Fin m)
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    {Γ b : V} (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (c : Fin n → V) (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) φ)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((σ i).val : V)) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b
        (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) ▹ φ)) Γ) := by
  let t (i : Fin n) := b ‘ ((σ i).val : V)
  have ht (i : Fin n) : t i ∈ internalSetTerms (ω : V) (0 : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb
      ((mem_natCast_iff_exists_fin m _).mpr ⟨σ i,rfl⟩))
  rw [nativeRuleInstance_project σ φ hb (quoteInternalAssignment_valid t ht).2
    (fun i ↦ (quoteInternalAssignment_value t ht i).symm)]
  exact internalSetZFProvable_hf_membershipBounded_instances hφ c t he
    (fun i ↦ mem_internalSetTerms.mp (ht i)) hΓ hNames

namespace SetSatisfactionNode

/-- Exactly the syntax-code slots used by the constructor, omitting all
semantic parameters and the unused slots of the nine-variable rule. -/
def constructorArity : SetSatisfactionNode → ℕ
  | .rel | .nrel => 4
  | .verum | .falsum => 1
  | .and | .or => 3
  | .all | .exs => 2

def constructorSlots : (k : SetSatisfactionNode) → Fin k.constructorArity → Fin 9
  | .rel | .nrel => ![5,6,7,8]
  | .verum | .falsum => ![5]
  | .and | .or => ![5,7,8]
  | .all | .exs => ![5,8]

def constructorMatrix : (k : SetSatisfactionNode) → Semisentence ℒₛₑₜ k.constructorArity
  | .rel => boundedInternalSetRel
  | .nrel => boundedInternalSetNRel
  | .verum => boundedInternalSetVerum
  | .falsum => boundedInternalSetFalsum
  | .and => boundedInternalSetAnd
  | .or => boundedInternalSetOr
  | .all => boundedInternalSetAll
  | .exs => boundedInternalSetExs

theorem constructorMatrix_bounded (k : SetSatisfactionNode) : IsMembershipBounded k.constructorMatrix := by
  cases k
  exacts [boundedInternalSetRel_membershipBounded,boundedInternalSetNRel_membershipBounded,
    boundedInternalSetVerum_membershipBounded,boundedInternalSetFalsum_membershipBounded,
    boundedInternalSetAnd_membershipBounded,boundedInternalSetOr_membershipBounded,
    boundedInternalSetAll_membershipBounded,boundedInternalSetExs_membershipBounded]

def constructorPremise (k : SetSatisfactionNode) : Semisentence ℒₛₑₜ 9 :=
  Rew.subst (fun i ↦ (.bvar (k.constructorSlots i) : Semiterm ℒₛₑₜ Empty 9)) ▹ k.constructorMatrix

/-- Parent typing alone bounds the children and types the atomic terms;
these facts need not be separately supplied at each recursive step. -/
def parentTyped : Semisentence ℒₛₑₜ 9 :=
  f“A X E n v p r t u. !IsInternalSetFormula.dfn X n p”

private theorem zf_constructor_guard (k : SetSatisfactionNode) :
    𝗭𝗙 ⊢ ∀⁰* (k.constructorPremise ➝ (parentTyped ➝ (common ➝ k.guard))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  cases k <;> simp only [models_iff,Semiformula.eval_allClosure] <;> intro e
  all_goals
    simp [guard,nodeData,constructorPremise,constructorSlots,constructorMatrix,
      Semiformula.eval_substs,parentTyped]
    intro he
    rw [he]
    simp
  all_goals tauto

/-- Tarski proof replay on an actual native syntax tree. Only the
constructor's own arguments require HF names. The common assignment
and parent-formula typing certificates are separate native derivations. -/
theorem replay_of_constructor_names {Γ b : V} (k : SetSatisfactionNode)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((9 : ℕ) : V))
    (hc : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b common) Γ))
    (ht : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b parentTyped) Γ))
    (c : Fin k.constructorArity → V)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((k.constructorSlots i).val : V)) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b source) Γ) ↔
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b k.reduct) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hc.sequent.subset (by intro q hq; simp [hq])
  have h := nativeZFRule_replay _ (zf_constructor_guard k) hΓ hb
  rw [nativeRuleInstance_imp,nativeRuleInstance_imp,nativeRuleInstance_imp] at h
  have hn := nativeRuleInstance_bounded_from_selected_names k.constructorSlots
    (k.constructorMatrix_bounded) hΓ hb c he hNames
  exact k.replay hb (((h.modusPonens_context hn).modusPonens_context ht).modusPonens_context hc)

end SetSatisfactionNode

end LO.FirstOrder.SetTheory
