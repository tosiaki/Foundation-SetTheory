module

public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneous substitution commutes with the universal constructor.
This is a raw syntactic identity, not an evaluation equivalence. -/
theorem internalSetSubst_all (Y m b f p : V) :
    internalSetSubst Y m b f (internalSetAll p) =
      internalSetAll (internalSetSubstAt Y m b f (1 : V) p) := by
  unfold internalSetSubst
  simpa only [num_succ_def,cast_zero_def] using
    internalSetSubstAt_all (Y := Y) (m := m) (b := b) (f := f) (p := p) zero_mem_ω

/-- Universal introduction after a simultaneous substitution. The
premise uses the actual opened bound and free maps; all syntax, maps,
contexts, and proof lengths may be internally nonstandard. -/
theorem InternalSetTaitProvable.all_intro_subst {T Γ n p b f : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V))
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b)
        (internalSetOpenedFreeMap f) p) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b f (internalSetAll p)) Γ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn,hp⟩
  have hSub := hAll.subst zero_mem_ω hb hf
  rw [internalSetSubst_all] at hSub ⊢
  have hBody := (isInternalSetFormula_all_iff.mp hSub).2
  apply InternalSetTaitProvable.all_intro_context
    (by simpa only [num_succ_def,cast_zero_def] using hBody) hΓ
  simpa only [internalSetSyntacticFree_substBody hp hb hf] using h

/-- Universal elimination substitutes an arbitrary native term in the
first position of the original simultaneous substitution tuple. -/
theorem InternalSetTaitProvable.all_elim_subst {T Γ n p b t : V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetAll p)) Γ))
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 (internalSetBoundCons n t b) internalSetFreeIdentityMap p) Γ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn,hp⟩
  have hSub := hAll.subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  rw [internalSetSubst_all] at hSub h
  have hBody := (isInternalSetFormula_all_iff.mp hSub).2
  have hInst := h.all_elim_context
    (by simpa only [num_succ_def,cast_zero_def] using hBody) ht
  simpa only [internalSetSyntacticSubst_substBody hp hb ht] using hInst

/-- Existential elimination after simultaneous substitution. The case
proof retains the entire shifted native context and uses both opened
maps, including the action on pre-existing free names. -/
theorem InternalSetTaitProvable.exs_elim_subst {T Γ n p b f : V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b f (internalSetExs p)) Γ))
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V))
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b)
        (internalSetOpenedFreeMap f) p)) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hExs : IsInternalSetFormula (ω : V) n (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨hn,hp⟩
  have hSub := hExs.subst zero_mem_ω hb hf
  rw [internalSetSubst_exs] at hSub h
  have hBody := (isInternalSetFormula_exs_iff.mp hSub).2
  apply h.exs_elim (by simpa only [num_succ_def,cast_zero_def] using hBody) hΓ
  simpa only [internalSetSyntacticFree_substBody hp hb hf] using hCase

/-- A closed-free body permits the opened free map to be replaced by
the identity. The bound action is the native eigenvariable tuple. -/
theorem InternalSetTaitProvable.all_intro_subst_closed {T Γ n p b : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 (internalSetEigenTuple n b) internalSetFreeIdentityMap p)
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetAll p)) Γ) := by
  apply InternalSetTaitProvable.all_intro_subst (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function hΓ
  rw [← internalSetSyntacticFree_substBody (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function,internalSetSyntacticFree_substBody_of_closed hp hb]
  exact h

/-- The closed-free existential case rule has the same literal
eigenvariable tuple as the corresponding universal introduction. -/
theorem InternalSetTaitProvable.exs_elim_subst_closed {T Γ n p b : V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p)) Γ))
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetSubst (ω : V) 0 (internalSetEigenTuple n b) internalSetFreeIdentityMap p))
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  apply h.exs_elim_subst (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function hΓ
  rw [← internalSetSyntacticFree_substBody (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function,internalSetSyntacticFree_substBody_of_closed hp hb]
  exact hCase

/-- Fixed external tuple notation for universal introduction. Only the
tuple arity is external; the body, terms, and derivation remain native. -/
theorem InternalSetTaitProvable.all_intro_subst_quote {T Γ p : V} {n : ℕ} {b : Fin n → V}
    (hp : IsInternalSetFormula (∅ : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)))
        internalSetFreeIdentityMap p) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (internalSetAll p)) Γ) := by
  apply InternalSetTaitProvable.all_intro_subst_closed
    (by simpa only [num_succ_def,cast_zero_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 hΓ
  simpa only [internalSetEigenTuple_quoteAssignment b hb] using h

/-- Fixed external tuple notation for native universal elimination. -/
theorem InternalSetTaitProvable.all_elim_subst_quote {T Γ p t : V} {n : ℕ} {b : Fin n → V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (internalSetAll p)) Γ))
    (hp : IsInternalSetFormula (ω : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) (t :> b))
        internalSetFreeIdentityMap p) Γ) := by
  have hInst := h.all_elim_subst
    (by simpa only [num_succ_def,cast_zero_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 ht
  simpa only [internalSetBoundCons_quoteAssignment] using hInst

/-- Fixed external tuple notation for existential elimination with an
explicitly shifted native surrounding context. -/
theorem InternalSetTaitProvable.exs_elim_subst_quote {T Γ p : V} {n : ℕ} {b : Fin n → V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (internalSetExs p)) Γ))
    (hp : IsInternalSetFormula (∅ : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)))
        internalSetFreeIdentityMap p)) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  apply h.exs_elim_subst_closed
    (by simpa only [num_succ_def,cast_zero_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 hΓ
  simpa only [internalSetEigenTuple_quoteAssignment b hb] using hCase

end LO.FirstOrder.SetTheory
