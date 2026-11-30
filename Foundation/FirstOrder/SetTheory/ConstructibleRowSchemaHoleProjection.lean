module

public import Foundation.FirstOrder.SetTheory.ConstructibleTaggedSchemaDisquotation
public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaSyntax

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Projection invariance of an interpreted closed-free matrix even after
the substitution of its ambient parameters has been opened repeatedly. -/
theorem NativeSetRelationAssignment.subst_projection_tuple {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)
    {m n : ℕ} (φ : Semisentence L n) (σ : Fin n → Fin m) {b f : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ (m : V)) (hf : f ∈ internalSetTerms (ω : V) 0 ^ (ω : V)) :
    let ψ := Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ
    internalSetSubst (ω : V) 0 b f (I.value (ψ : SyntacticSemiformula L m)) =
      I.ruleInstance (quoteNativeTuple (fun i ↦ b ‘ ((σ i).val : V))) φ := by
  intro ψ
  calc
    _ = I.ruleInstance b ψ := internalSetSubst_eq_of_agree (I.value_semisentence_formula ψ)
      zero_mem_ω zero_mem_ω hb hb hf internalSetFreeIdentityMap_mem_function (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl) (fun _ hi ↦ (not_mem_empty hi).elim)
    _ = _ := I.ruleInstance_project σ φ hb (quoteNativeTuple_mem_function _ (fun i ↦
      range_subset_of_mem_function hb _ (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr ⟨σ i,rfl⟩))))
      (fun i ↦ (quoteNativeTuple_value (fun j ↦ b ‘ ((σ j).val : V)) i).symm)

namespace RankTaggedSchema
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)

theorem unaryHoles_subst (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 1 → Fin m) {b f : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((3+m : ℕ) : V)) (hf : f ∈ internalSetTerms (ω : V) 0 ^ (ω : V)) :
    internalSetSubst (ω : V) 0 b f (unaryHoles I σ) =
      I.ruleInstance (quoteNativeTuple ![b ‘ ((paramSlot m 0).val : V),b ‘ ((σ 0).val : V),b ‘ ((paramSlot m 2).val : V)]) rankTaggedSchemaUnary := by
  let idx : Fin 3 → Fin (3+m) := ![paramSlot m 0,localSlot (σ 0),paramSlot m 2]
  have ht : (fun i ↦ (.bvar (idx i) : ClosedSemiterm S₄ (3+m))) = ![#(paramSlot m 0),#(localSlot (σ 0)),#(paramSlot m 2)] := Matrix.fun_eq_vec_three
  have H := I.subst_projection_tuple rankTaggedSchemaUnary idx hb hf
  dsimp only at H
  rw [ht,show (fun i ↦ b ‘ ((idx i).val : V)) = ![b ‘ ((paramSlot m 0).val : V),b ‘ ((σ 0).val : V),b ‘ ((paramSlot m 2).val : V)] from Matrix.fun_eq_vec_three] at H
  exact H

theorem binaryHoles_subst (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 2 → Fin m) {b f : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((3+m : ℕ) : V)) (hf : f ∈ internalSetTerms (ω : V) 0 ^ (ω : V)) :
    internalSetSubst (ω : V) 0 b f (binaryHoles I σ) =
      I.ruleInstance (quoteNativeTuple ![b ‘ ((paramSlot m 0).val : V),b ‘ ((σ 0).val : V),b ‘ ((σ 1).val : V),b ‘ ((paramSlot m 2).val : V)]) rankTaggedSchemaBinary := by
  let idx : Fin 4 → Fin (3+m) := ![paramSlot m 0,localSlot (σ 0),localSlot (σ 1),paramSlot m 2]
  have ht : (fun i ↦ (.bvar (idx i) : ClosedSemiterm S₄ (3+m))) = ![#(paramSlot m 0),#(localSlot (σ 0)),#(localSlot (σ 1)),#(paramSlot m 2)] := Matrix.fun_eq_vec_four
  have H := I.subst_projection_tuple rankTaggedSchemaBinary idx hb hf
  dsimp only at H
  rw [ht,show (fun i ↦ b ‘ ((idx i).val : V)) = ![b ‘ ((paramSlot m 0).val : V),b ‘ ((σ 0).val : V),b ‘ ((σ 1).val : V),b ‘ ((paramSlot m 2).val : V)] from Matrix.fun_eq_vec_four] at H
  exact H

end RankTaggedSchema
end LO.FirstOrder.SetTheory
