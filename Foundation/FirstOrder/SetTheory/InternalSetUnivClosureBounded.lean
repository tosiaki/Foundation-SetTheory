module

public import Foundation.FirstOrder.SetTheory.InternalSetLeastFreeBoundBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFreeClosureBodyBounded
public import Foundation.FirstOrder.SetTheory.InternalSetAllClosureBounded
public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Exact native universal closure. Arguments q,p,W. The least free
bound, rather than an arbitrary sufficient bound, determines both the
free-name substitution and the number of universal quantifiers. -/
def boundedInternalSetUnivClosureWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedNumeralGraph 0 #2 ⋏
      (boundedInternalSetLeastFreeBoundWitness.subst ![#2,#4,#1,#5] ⋏
        (boundedInternalSetFreeClosureBodyWitness.subst ![#0,#4,#1,#5] ⋏
          boundedInternalSetAllClosureWitness.subst ![#3,#0,#1,#5])))))

theorem boundedInternalSetUnivClosureWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetUnivClosureWitness :=
  .bex #2 (.bex #3 (.bex #4
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedInternalSetLeastFreeBoundWitness_membershipBounded.subst _)
        (.and (boundedInternalSetFreeClosureBodyWitness_membershipBounded.subst _)
          (boundedInternalSetAllClosureWitness_membershipBounded.subst _))))))

/-- Only the leading common-container quantifier is unbounded. -/
def internalSetUnivClosureCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ boundedInternalSetUnivClosureWitness.subst ![#1,#2,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetUnivClosureWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetUnivClosureWitness ↔
      ∃ z ∈ e 2, ∃ k ∈ e 2, ∃ t ∈ e 2, z = ∅ ∧
        (V ⊧/![z,e 1,k,e 2] boundedInternalSetLeastFreeBoundWitness) ∧
        (V ⊧/![t,e 1,k,e 2] boundedInternalSetFreeClosureBodyWitness) ∧
        V ⊧/![e 0,t,k,e 2] boundedInternalSetAllClosureWitness := by
  simp [-Defined.eval_iff,boundedInternalSetUnivClosureWitness,
    eval_boundedNumeralGraph_iff,Matrix.constant_eq_singleton,zero_def]

theorem boundedInternalSetUnivClosureWitness_mono_support {q p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![q,p,W] boundedInternalSetUnivClosureWitness) :
    V ⊧/![q,p,D] boundedInternalSetUnivClosureWitness := by
  obtain ⟨z,hz,k,hk,t,ht,hZero,hLeast,hBody,hAll⟩ :=
    (eval_boundedInternalSetUnivClosureWitness_iff ![q,p,W]).mp h
  exact (eval_boundedInternalSetUnivClosureWitness_iff ![q,p,D]).mpr
    ⟨z,hWD _ hz,k,hWD _ hk,t,hWD _ ht,hZero,
      boundedInternalSetLeastFreeBoundWitness_mono_support hWD hLeast,
      boundedInternalSetFreeClosureBodyWitness_mono_support hWD hBody,
      boundedInternalSetAllClosureWitness_mono_support hWD hAll⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetUnivClosureWitness_sound {q p W : V}
    (h : V ⊧/![q,p,W] boundedInternalSetUnivClosureWitness) :
    IsInternalSetUnivClosure q p := by
  obtain ⟨z,_hz,k,_hk,t,_ht,hZero,hLeast,hBody,hAll⟩ :=
    (eval_boundedInternalSetUnivClosureWitness_iff ![q,p,W]).mp h
  have hk : IsInternalSetLeastFreeBound (0 : V) p k := by
    simpa only [hZero,zero_def] using boundedInternalSetLeastFreeBoundWitness_sound hLeast
  have hBodyEq : t = internalSetFreeClosureBody p k :=
    (boundedInternalSetFreeClosureBodyWitness_sound hBody).2.2
  have hAllEq : q = internalSetAllClosure t k :=
    (boundedInternalSetAllClosureWitness_sound hAll).2.2
  exact ⟨k,hk,by simpa only [hBodyEq] using hAllEq⟩

/-- All native universal closures admit HF certificates. The source may
be internally nonstandard; only the finitely many kinds of auxiliary
objects, not its syntax or its native closure depth, are listed here. -/
theorem exists_hf_boundedInternalSetUnivClosureWitness {q p : V}
    (hq : IsInternalSetUnivClosure q p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q,p,W] boundedInternalSetUnivClosureWitness := by
  obtain ⟨k,hk,rfl⟩ := hq
  have hpHF := hk.2.1.mem_cumulativeHierarchy_omega_of_free_subset
    (IsOrdinal.ω.transitive k hk.1)
  have hkHF := mem_cumulativeHierarchy_omega_of_mem_omega hk.1
  let t : V := internalSetFreeClosureBody p k
  have htHF : t ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeClosureBody_mem_cumulativeHierarchy_omega hpHF hkHF
  obtain ⟨A,hA,hLeast⟩ := exists_hf_boundedInternalSetLeastFreeBoundWitness hk
  obtain ⟨B,hB,hBody⟩ := exists_hf_boundedInternalSetFreeClosureBodyWitness hpHF hkHF
  obtain ⟨C,hC,hAll⟩ := exists_hf_boundedInternalSetAllClosureWitness htHF hk.1
  let W : V := insert (0 : V) (insert k (insert t (A ∪ (B ∪ C))))
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hkHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy htHF
          (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA
            (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hB hC))))
  have hAW : A ⊆ W := fun x hx ↦ by simp [W,hx]
  have hBW : B ⊆ W := fun x hx ↦ by simp [W,hx]
  have hCW : C ⊆ W := fun x hx ↦ by simp [W,hx]
  refine ⟨W,hW,(eval_boundedInternalSetUnivClosureWitness_iff
    ![internalSetAllClosure t k,p,W]).mpr
    ⟨0,by simp [W],k,by simp [W],t,by simp [W],by simp [zero_def],?_,?_,?_⟩⟩
  · exact boundedInternalSetLeastFreeBoundWitness_mono_support hAW hLeast
  · exact boundedInternalSetFreeClosureBodyWitness_mono_support hBW hBody
  · exact boundedInternalSetAllClosureWitness_mono_support hCW hAll

@[simp] theorem eval_internalSetUnivClosureCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetUnivClosureCertificateGraph ↔
      IsInternalSetUnivClosure (e 0) (e 1) := by
  have hEval : V ⊧/e internalSetUnivClosureCertificateGraph ↔
      ∃ W, V ⊧/![e 0,e 1,W] boundedInternalSetUnivClosureWitness := by
    simp [-Defined.eval_iff,internalSetUnivClosureCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_W,h⟩ ↦ boundedInternalSetUnivClosureWitness_sound h,
    fun h ↦ by obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetUnivClosureWitness h
               exact ⟨W,hAccept⟩⟩

instance internalSetUnivClosureCertificateGraph.defined :
    ℒₛₑₜ-relation[V] IsInternalSetUnivClosure via internalSetUnivClosureCertificateGraph :=
  ⟨eval_internalSetUnivClosureCertificateGraph_iff⟩

theorem eval_internalSetUnivClosureCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetUnivClosureCertificateGraph ↔ V ⊧/e IsInternalSetUnivClosure.dfn := by simp

end LO.FirstOrder.SetTheory
