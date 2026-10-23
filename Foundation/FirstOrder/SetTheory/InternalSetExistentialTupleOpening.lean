module

public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Shift free names pointwise in a native zero-context tuple. Its domain
is unchanged, and need not be externally finite or standard. -/
noncomputable def internalSetFreeShiftTuple (b : V) : V :=
  internalSetTermSubstMap ∅ internalSetFreeShiftMap b

instance internalSetFreeShiftTuple.definable :
    ℒₛₑₜ-function₁[V] internalSetFreeShiftTuple := by
  unfold internalSetFreeShiftTuple
  exact Language.DefinableFunction₃.comp (F := internalSetTermSubstMap)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

theorem internalSetFreeShiftTuple_mem_function {b D : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ D) :
    internalSetFreeShiftTuple b ∈ internalSetTerms (ω : V) (0 : V) ^ D :=
  internalSetTermSubstMap_mem_function hb
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    internalSetFreeShiftMap_mem_function

theorem internalSetFreeShiftTuple_value {b D i : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ D) (hi : i ∈ D) :
    (internalSetFreeShiftTuple b) ‘ i = internalSetTermFreeShift (b ‘ i) :=
  internalSetTermSubstMap_value ((domain_eq_of_mem_function hb).symm ▸ hi)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem function_ext_values {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D) (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g := by
  letI := IsFunction.of_mem hg
  apply function_ext hf hg
  intro i hi t _ht hit
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hi)).mp
  exact (h i hi).symm.trans (value_eq_of_kpair_mem hf hit)

theorem internalSetFreeShiftTuple_quoteAssignment {n : ℕ} (b : Fin n → V)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetFreeShiftTuple (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
        (fun i ↦ internalSetTermFreeShift (b i)) := by
  have hB := (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2
  have hShift : ∀ i, internalSetTermFreeShift (b i) ∈ internalSetTerms (ω : V) (0 : V) :=
    fun i ↦ mem_internalSetTerms.mpr (hb i).termFreeShift
  apply function_ext_values (internalSetFreeShiftTuple_mem_function hB)
    (quoteInternalAssignment_valid _ hShift).2
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  rw [internalSetFreeShiftTuple_value hB hi]
  change internalSetTermFreeShift
      ((quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) ‘
        (SetSyntaxQuotation.natCode (j : ℕ))) =
    (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
      (fun i ↦ internalSetTermFreeShift (b i))) ‘ (SetSyntaxQuotation.natCode (j : ℕ))
  rw [quoteInternalAssignment_value b (fun i ↦ mem_internalSetTerms.mpr (hb i)) j,
    quoteInternalAssignment_value _ hShift j]

/-- A binder is opened as fresh free name zero, while all old tuple
entries are shifted to avoid capturing that name. -/
noncomputable def internalSetEigenTuple (n b : V) : V :=
  internalSetBoundCons n (internalSetFvar (0 : V)) (internalSetFreeShiftTuple b)

instance internalSetEigenTuple.definable :
    ℒₛₑₜ-function₂[V] internalSetEigenTuple := by
  unfold internalSetEigenTuple
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

theorem internalSetEigenTuple_mem_function {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetEigenTuple n b ∈ internalSetTerms (ω : V) (0 : V) ^ succ n :=
  internalSetBoundCons_mem_function hn (internalSetFreeShiftTuple_mem_function hb) fresh_term

theorem internalSetEigenTuple_zero {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    (internalSetEigenTuple n b) ‘ (0 : V) = internalSetFvar (0 : V) :=
  internalSetBoundCons_zero hn (internalSetFreeShiftTuple_mem_function hb) fresh_term

theorem internalSetEigenTuple_succ {n b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    (internalSetEigenTuple n b) ‘ (succ i) = internalSetTermFreeShift (b ‘ i) := by
  rw [internalSetEigenTuple,internalSetBoundCons_succ hn
    (internalSetFreeShiftTuple_mem_function hb) fresh_term hi,internalSetFreeShiftTuple_value hb hi]

theorem internalSetEigenTuple_quoteAssignment {n : ℕ} (b : Fin n → V)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetEigenTuple (n : V) (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
        (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)) := by
  rw [internalSetEigenTuple,internalSetFreeShiftTuple_quoteAssignment b hb,
    internalSetBoundCons_quoteAssignment]

/-- The generic binder-opening action agrees with the eigenvariable
tuple, on every native zero or successor index. -/
theorem internalSetOpenedBoundMap_eq_eigenTuple {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetOpenedBoundMap b = internalSetEigenTuple n b := by
  apply function_ext_values (internalSetOpenedBoundMap_mem_function hn hb)
    (internalSetEigenTuple_mem_function hn hb)
  intro i hi
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
  · rw [internalSetOpenedBoundMap_zero hn hb,internalSetEigenTuple_zero hn hb]
  · rw [internalSetOpenedBoundMap_succ hn hb hj,internalSetEigenTuple_succ hn hb hj]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetBoundSingletonMap_eq_quoteAssignment {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetBoundSingletonMap t =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t] := by
  have hb : ∀ i : Fin 1, (![t] : Fin 1 → V) i ∈ internalSetTerms (ω : V) (0 : V) := by
    intro i
    simpa only [Fin.eq_zero i,Matrix.cons_val_zero] using mem_internalSetTerms.mpr ht
  apply function_ext_values (internalSetBoundSingletonMap_mem_function ht)
    (quoteInternalAssignment_valid ![t] hb).2
  intro i hi
  have hi0 : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
  subst i
  rw [internalSetBoundSingletonMap_value]
  exact (quoteInternalAssignment_value ![t] hb (0 : Fin 1)).symm

/-- Scalar substitution is represented by the canonical one-entry
tuple, even when the native term or formula is internally nonstandard. -/
theorem internalSetSyntacticSubst_eq_quoteAssignment {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (p : V) :
    internalSetSyntacticSubst t p = internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t])
      internalSetFreeIdentityMap p := by
  rw [internalSetSyntacticSubst,internalSetBoundSingletonMap_eq_quoteAssignment ht]

/-- Raw existential construction commutes with substitution at depth zero. -/
theorem internalSetSubst_exs (Y m b f p : V) :
    internalSetSubst Y m b f (internalSetExs p) =
      internalSetExs (internalSetSubstAt Y m b f (1 : V) p) := by
  unfold internalSetSubst
  simpa only [num_succ_def,cast_zero_def] using
    internalSetSubstAt_exs (Y := Y) (m := m) (b := b) (f := f) (p := p) zero_mem_ω

/-- For a closed-free native body, opening a substituted binder is
exactly substitution by the eigenvariable tuple with the identity free
map. This support-based identity avoids repeatedly nested raw actions. -/
theorem internalSetSyntacticFree_substBody_of_closed {n p b : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSyntacticFree
      (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetEigenTuple n b) internalSetFreeIdentityMap p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSyntacticFree_substBody (hp.mono_free (empty_subset (ω : V))) hb
    internalSetFreeIdentityMap_mem_function,internalSetOpenedBoundMap_eq_eigenTuple hn hb]
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetEigenTuple_mem_function hn hb) (internalSetEigenTuple_mem_function hn hb)
    (internalSetOpenedFreeMap_mem_function internalSetFreeIdentityMap_mem_function)
    internalSetFreeIdentityMap_mem_function (empty_subset _) (empty_subset _)
  · intro i _hi
    rfl
  · intro x hx
    exact (not_mem_empty hx).elim

/-- Fixed external tuple notation for the same native opening identity;
only the tuple arity is external, never the body or its binder depth. -/
theorem internalSetSyntacticFree_substBody_quote {n : ℕ} {p : V} (b : Fin n → V)
    (hp : IsInternalSetFormula (∅ : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetSyntacticFree (internalSetSubstAt (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
      internalSetFreeIdentityMap (1 : V) p) =
      internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)))
        internalSetFreeIdentityMap p := by
  rw [internalSetSyntacticFree_substBody_of_closed (n := (n : V))
    (by simpa only [num_succ_def,cast_zero_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2,
    internalSetEigenTuple_quoteAssignment b hb]

/-- Free-name shifting of a substituted closed-free native body is the
same as shifting its tuple pointwise. Composition uses only the native
source support, which has no free names. -/
theorem internalSetSyntacticShift_subst_closed {n p b : V}
    (hp : IsInternalSetFormula (∅ : V) n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSyntacticShift (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) =
      internalSetSubst (ω : V) 0 (internalSetFreeShiftTuple b) internalSetFreeIdentityMap p := by
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) n (ω : V) 0 b internalSetFreeIdentityMap ω
      (ω : V) 0 ∅ internalSetFreeShiftMap ω
      0 (internalSetFreeShiftTuple b) internalSetFreeIdentityMap ω := by
    refine ⟨zero_mem_ω,zero_mem_ω,zero_mem_ω,hb,internalSetFreeIdentityMap_mem_function,
      (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2,
      internalSetFreeShiftMap_mem_function,internalSetFreeShiftTuple_mem_function hb,
      internalSetFreeIdentityMap_mem_function,empty_subset _,subset_refl _,empty_subset _,?_,?_⟩
    · intro i hi
      exact (internalSetFreeShiftTuple_value hb hi).symm
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

/-- Fixed tuple notation for the same general free-shift fusion. -/
theorem internalSetSyntacticShift_subst_quote {n : ℕ} {p : V} (b : Fin n → V)
    (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetSyntacticShift (internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
      internalSetFreeIdentityMap p) =
      internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (fun i ↦ internalSetTermFreeShift (b i))) internalSetFreeIdentityMap p := by
  rw [internalSetSyntacticShift_subst_closed hp
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2,
    internalSetFreeShiftTuple_quoteAssignment b hb]

end LO.FirstOrder.SetTheory
