module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicOperationGraph
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFunctionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open scoped Classical

/-- A total finite syntax program for eliminating an operation-valued free
name from a positive native atom. The supplied enumerator is used literally;
no semantic witness is selected. A nonzero malformed relation tag takes the
membership branch when a hole is present; correctness is asserted only for
the two valid relation tags. -/
noncomputable def internalSetEnumeratorAtom (E : V → V → V → V → V)
    (s X n r z u t : V) : V :=
  if z = internalSetFvar s then
    if u = internalSetFvar s then
      if r = (0 : V) then internalSetVerum else internalSetFalsum
    else if r = (0 : V) then internalSetEnumeratorGraph E X n u t
    else internalSetMembershipBex u
      (internalSetEnumeratorGraph E X (succ n) (internalSetBvar (0 : V))
        (internalSetShiftMap X n t))
  else if u = internalSetFvar s then
    if r = (0 : V) then internalSetEnumeratorGraph E X n z t
    else internalSetEnumeratorMem E X n z t
  else internalSetRel r z u

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem enumeratorAtom_definable_if {m : ℕ}
    {P : (Fin m → V) → Prop} {f g : (Fin m → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (m + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

/-- Definability is obtained by explicit composition of the finite syntax
program with the supplied definable enumerator, not from its semantics. -/
instance internalSetEnumeratorAtom.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 7 → V ↦ internalSetEnumeratorAtom E
        (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) := by
  unfold internalSetEnumeratorAtom
  apply enumeratorAtom_definable_if
    (Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0)))
  · apply enumeratorAtom_definable_if
      (Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0)))
    · exact enumeratorAtom_definable_if
        (Language.DefinableRel.comp (P := Eq) (.projection 3) (.const 0))
        (.const _) (.const _)
    · apply enumeratorAtom_definable_if
        (Language.DefinableRel.comp (P := Eq) (.projection 3) (.const 0))
      · exact Language.DefinableFunction₄.comp (F := internalSetEnumeratorGraph E)
          (.projection 1) (.projection 2) (.projection 5) (.projection 6)
      · exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
          (.projection 5)
          (Language.DefinableFunction₄.comp (F := internalSetEnumeratorGraph E)
            (.projection 1)
            (Language.DefinableFunction₁.comp (F := succ) (.projection 2))
            (.const _)
            (Language.DefinableFunction₃.comp (F := internalSetShiftMap)
              (.projection 1) (.projection 2) (.projection 6)))
  · apply enumeratorAtom_definable_if
      (Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0)))
    · exact enumeratorAtom_definable_if
        (Language.DefinableRel.comp (P := Eq) (.projection 3) (.const 0))
        (Language.DefinableFunction₄.comp (F := internalSetEnumeratorGraph E)
          (.projection 1) (.projection 2) (.projection 4) (.projection 6))
        (Language.DefinableFunction₄.comp (F := internalSetEnumeratorMem E)
          (.projection 1) (.projection 2) (.projection 4) (.projection 6))
    · exact Language.DefinableFunction₃.comp (F := internalSetRel)
        (.projection 3) (.projection 4) (.projection 5)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem enumeratorAtom_term_without_hole {X s n z : V}
    (hz : IsInternalSetTerm (insert s X) n z) (hs : z ≠ internalSetFvar s) :
    IsInternalSetTerm X n z := by
  refine ⟨hz.1,?_⟩
  rcases hz.2 with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact Or.inl ⟨i,hi,rfl⟩
  · rcases (show i = s ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hs rfl).elim
    · exact Or.inr ⟨i,hi,rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem enumeratorAtom_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

/-- Native bounded syntax follows from the explicit enumerator contract. -/
theorem atom_bounded (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorAtom E s X n r z u t) := by
  by_cases hzS : z = internalSetFvar s
  · by_cases huS : u = internalSetFvar s
    · by_cases hr0 : r = (0 : V)
      · simpa only [internalSetEnumeratorAtom,if_pos hzS,if_pos huS,if_pos hr0] using
          (IsInternalBoundedFormula.verum (X := X) hz.1)
      · simpa only [internalSetEnumeratorAtom,if_pos hzS,if_pos huS,if_neg hr0] using
          (IsInternalBoundedFormula.falsum (X := X) hz.1)
    · have hu' := enumeratorAtom_term_without_hole hu huS
      by_cases hr0 : r = (0 : V)
      · simpa only [internalSetEnumeratorAtom,if_pos hzS,if_neg huS,if_pos hr0] using
          hE.graph_bounded hu' ht
      · simpa only [internalSetEnumeratorAtom,if_pos hzS,if_neg huS,if_neg hr0] using
          (hE.graph_bounded (enumeratorAtom_bound_zero (X := X) hz.1)
            (internalSetShiftMap_mem_function ht)).bex hu'
  · have hz' := enumeratorAtom_term_without_hole hz hzS
    by_cases huS : u = internalSetFvar s
    · by_cases hr0 : r = (0 : V)
      · simpa only [internalSetEnumeratorAtom,if_neg hzS,if_pos huS,if_pos hr0] using
          hE.graph_bounded hz' ht
      · simpa only [internalSetEnumeratorAtom,if_neg hzS,if_pos huS,if_neg hr0] using
          hE.mem_bounded hz' ht
    · simpa only [internalSetEnumeratorAtom,if_neg hzS,if_neg huS] using
        IsInternalBoundedFormula.rel hr hz' (enumeratorAtom_term_without_hole hu huS)

/-- Exact atomic truth with the operation value at the distinguished
free name. The source assignment remains raw, as in native free-hole
elimination; only its hole value and ordinary-name agreement are used. -/
theorem atom_eval (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t M ε η v : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (hHole : η ‘ s = F (internalSetSubstitutionValues M ε v t))
    (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M X ε v (internalSetEnumeratorAtom E s X n r z u t) ↔
      InternalSetAtomicTruth η v r z u := by
  by_cases hzS : z = internalSetFvar s
  · subst z
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · simp only [internalSetEnumeratorAtom,if_true]
        rw [internalSetAtomicTruth_eq]
        exact iff_of_true (internalSetEval_verum hv) rfl
      · simp only [internalSetEnumeratorAtom,if_true,one_ne_zero,if_false]
        rw [internalSetAtomicTruth_mem]
        exact iff_of_false (internalSetEval_falsum _ _ _ _) (mem_irrefl _)
    · have hu' := enumeratorAtom_term_without_hole hu huS
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · simp only [internalSetEnumeratorAtom,if_true,if_neg huS]
        rw [hE.graph_eval hu' ht hM hC hε hv,internalSetAtomicTruth_eq,
          internalSetTermValue_fvar,hHole,hu'.value_eq_of_free_agree (v := v) hAgree]
        exact eq_comm
      · simp only [internalSetEnumeratorAtom,if_true,if_neg huS,one_ne_zero,if_false]
        have h0 := enumeratorAtom_bound_zero (X := X) hu'.1
        have hGraph := hE.graph_bounded h0 (internalSetShiftMap_mem_function ht)
        rw [internalSetEval_membershipBex hv hu' hGraph.formula,
          internalSetAtomicTruth_mem,internalSetTermValue_fvar,hHole,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        have he (a : V) (ha : a ∈ M) :
            InternalSetEval M X ε (assignmentPrepend M n a v)
              (internalSetEnumeratorGraph E X (succ n) (internalSetBvar (0 : V))
                (internalSetShiftMap X n t)) ↔
              a = F (internalSetSubstitutionValues M ε v t) := by
          rw [hE.graph_eval h0 (internalSetShiftMap_mem_function ht)
              hM hC hε (hv.prepend ha),internalSetTermValue_bvar,
            assignmentPrepend_zero hv ha,internalSetSubstitutionValues_shiftMap ht hε hv ha]
        constructor
        · rintro ⟨a,ha,hau,hq⟩
          exact (he a ha).mp hq ▸ hau
        · intro hF
          have hFM := hE.value_mem M _ hM hC
            (internalSetSubstitutionValues_mem_function ht hε hv)
          exact ⟨_,hFM,hF,(he _ hFM).mpr rfl⟩
  · have hz' := enumeratorAtom_term_without_hole hz hzS
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def,one_def,zero_def] using hr) with rfl | rfl
      · simp only [internalSetEnumeratorAtom,if_neg hzS,if_true]
        rw [hE.graph_eval hz' ht hM hC hε hv,internalSetAtomicTruth_eq,
          internalSetTermValue_fvar,hHole,hz'.value_eq_of_free_agree (v := v) hAgree]
      · simp only [internalSetEnumeratorAtom,if_neg hzS,if_true,one_ne_zero,if_false]
        rw [hE.mem_eval hz' ht hM hC hε hv,internalSetAtomicTruth_mem,
          internalSetTermValue_fvar,hHole,hz'.value_eq_of_free_agree (v := v) hAgree]
    · have hu' := enumeratorAtom_term_without_hole hu huS
      simp only [internalSetEnumeratorAtom,if_neg hzS,if_neg huS]
      rw [internalSetEval_rel hv hr hz' hu']
      unfold InternalSetAtomicTruth
      rw [hz'.value_eq_of_free_agree (v := v) hAgree,
        hu'.value_eq_of_free_agree (v := v) hAgree]

/-- Typed output syntax is HF when ordinary free-name codes are HF.
This is a code bound, not a finite production-checker certificate. -/
theorem atom_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (hE.atom_bounded hr hz hu ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

end IsInternalSetDeterministicEnumerator

/-- Negative atoms use explicit native NNF negation of the deterministic
positive program. This is not a choice of a semantically equivalent code. -/
noncomputable def internalSetEnumeratorNAtom (E : V → V → V → V → V)
    (s X n r z u t : V) : V :=
  internalSetNeg (internalSetEnumeratorAtom E s X n r z u t)

instance internalSetEnumeratorNAtom.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 7 → V ↦ internalSetEnumeratorNAtom E
        (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) :=
  Language.DefinableFunction₁.comp (F := internalSetNeg) (internalSetEnumeratorAtom.definable E)

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

theorem natom_bounded (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorNAtom E s X n r z u t) :=
  (hE.atom_bounded hr hz hu ht).neg

theorem natom_eval (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t M ε η v : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (hHole : η ‘ s = F (internalSetSubstitutionValues M ε v t))
    (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M X ε v (internalSetEnumeratorNAtom E s X n r z u t) ↔
      ¬ InternalSetAtomicTruth η v r z u := by
  rw [internalSetEnumeratorNAtom,internalSetEval_neg hv (hE.atom_bounded hr hz hu ht).formula]
  exact not_congr (hE.atom_eval hr hz hu ht hM hC hε hv hHole hAgree)

/-- The negative output has the same pointwise-free-name HF bound;
no bounded production checker is asserted here. -/
theorem natom_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (hE.natom_bounded hr hz hu ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- The chosen output is an actual instance of the existing native
free-hole elimination contract for a positive atom. -/
theorem atom_eliminates (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetRel r z u)
      (internalSetEnumeratorAtom E s X n r z u t) := by
  refine ⟨hE.atom_bounded hr hz hu ht,?_⟩
  intro M ε η v hM hC hε hv hHole hAgree
  rw [internalSetEval_rel hv hr hz hu]
  exact hE.atom_eval hr hz hu ht hM hC hε hv hHole hAgree

/-- The same literal compiler bridge for a negative atom. -/
theorem natom_eliminates (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetNRel r z u)
      (internalSetEnumeratorNAtom E s X n r z u t) := by
  refine ⟨hE.natom_bounded hr hz hu ht,?_⟩
  intro M ε η v hM hC hε hv hHole hAgree
  rw [internalSetEval_nrel hv hr hz hu]
  exact hE.natom_eval hr hz hu ht hM hC hε hv hHole hAgree

end IsInternalSetDeterministicEnumerator
end LO.FirstOrder.SetTheory
