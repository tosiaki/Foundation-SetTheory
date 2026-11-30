module

public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A fixed formula shape with arbitrary native parameter indices is a literal
substitution instance of the standard quotation. Every entry of the instantiating
tuple names a parameter in j. Gaps below fvSup are filled by an occurring name;
in the parameter-free case there are no slots to fill. -/
theorem exists_internalSetTerms_reindex (φ : SyntacticFormula ℒₛₑₜ) (c : ℕ → V) {j : V}
    (hj : j ∈ (ω : V))
    (hc : IsInternalSetFormula j (0 : V) (quoteFormula setFuncCode setRelCode c φ)) :
    ∃ b ∈ internalSetTerms (ω : V) (0 : V) ^ (φ.fvSup : V),
      (∀ i ∈ (φ.fvSup : V), ∃ o ∈ j, b ‘ i = internalSetFvar o) ∧
      internalSetSubst (ω : V) 0 ∅ b (quoteFormula setFuncCode setRelCode natCode φ) =
        quoteFormula setFuncCode setRelCode c φ := by
  classical
  have hOcc := (isInternalSetFormula_quoteFormula_iff c j φ).mp hc
  have pick (i : Fin φ.fvSup) : ∃ t ∈ φ.freeVariables, (i.val ∈ φ.freeVariables → t = i.val) := by
    by_cases hi : i.val ∈ φ.freeVariables
    · exact ⟨i.val,hi,fun _ ↦ rfl⟩
    · have hn : φ.freeVariables.Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        have hz : φ.fvSup = 0 := by simp [Semiformula.fvSup,he]
        exact (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)) hz
      obtain ⟨t,ht⟩ := hn
      exact ⟨t,ht,fun h ↦ (hi h).elim⟩
  let d (i : Fin φ.fvSup) : V := c (pick i).choose
  have hd (i : Fin φ.fvSup) : d i ∈ j := hOcc _ (pick i).choose_spec.1
  let t (i : Fin φ.fvSup) := internalSetFvar (d i)
  let B := internalSetTerms (ω : V) (0 : V)
  have ht (i : Fin φ.fvSup) : t i ∈ B := mem_internalSetTerms.mpr
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,IsOrdinal.ω.transitive j hj _ (hd i)⟩)
  let b := quoteInternalAssignment B t
  have hb := (quoteInternalAssignment_valid t ht).2
  refine ⟨b,hb,?_,?_⟩
  · intro i hi
    obtain ⟨l,rfl⟩ := (mem_natCast_iff_exists_fin φ.fvSup i).mp hi
    exact ⟨d l,hd l,quoteInternalAssignment_value t ht l⟩
  · have hR : IsInternalSetRewQuotationOn φ.freeVariables (φ.fvSup : V) (ω : V) 0
        natCode c (Rew.id : SyntacticRew ℒₛₑₜ 0 0) ∅ b := by
      refine ⟨fun x hx ↦ (natCode_mem_iff x φ.fvSup).mpr (Semiformula.lt_fvSup_of_fvar? hx),
        (IsInternalAssignment.empty B).2,hb,fun i ↦ i.elim0,?_⟩
      intro x hx
      let i : Fin φ.fvSup := ⟨x,Semiformula.lt_fvSup_of_fvar? hx⟩
      have hi : (pick i).choose = x := (pick i).choose_spec.2 hx
      exact (quoteInternalAssignment_value t ht i).trans
        (show internalSetFvar (c (pick i).choose) = internalSetFvar (c x) from congrArg _ (congrArg c hi))
    simpa only [ReflectiveRewriting.id_app] using
      internalSetSubst_quoteFormula_on natCode c Rew.id zero_mem_ω hR φ (fun _ h ↦ h)

end LO.FirstOrder.SetTheory
