module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds
public import Foundation.FirstOrder.SetTheory.InternalSetHFCertifiedSupport
public import Foundation.FirstOrder.SetTheory.InternalSetSequents

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Bounded native sequent checking, in the order Γ,K,z,C,U,c,A,B,f.
The native natural K bounds all actual free names; z is empty. C,U are
one common parsing certificate and support. The final four objects
certify Γ itself HF, and thus finite, through the unchanged decoder.
No infinite omega constant or unbounded grammar call occurs in this matrix. -/
def boundedInternalSetSequentWitness : Semisentence ℒₛₑₜ 9 :=
  boundedNaturalGraph #1 ⋏ (boundedNumeralGraph 0 #2 ⋏
    (boundedInternalSetFormulaCertificate.subst ![#1,#3,#4] ⋏
      (membershipBall #0 (boundedPairMemGraph #4 #3 #0) ⋏
        boundedHFDecodeWitness.subst ![#0,#5,#6,#7,#8])))

theorem boundedInternalSetSequentWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentWitness :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInternalSetFormulaCertificate_membershipBounded.subst _)
      (.and (.ball #0 (boundedPairMemGraph_membershipBounded _ _ _))
        (boundedHFDecodeWitness_membershipBounded.subst _))))

/-- All eight auxiliaries are bounded by a supplied common container.
Arguments Γ,W. The matrix does not assume W HF or transitive. -/
def boundedInternalSetSequentContainerWitness : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2 (membershipBex #3 (membershipBex #4
    (membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
      (boundedInternalSetSequentWitness.subst ![#8,#7,#6,#5,#4,#3,#2,#1,#0]))))))))

theorem boundedInternalSetSequentContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentContainerWitness :=
  .bex #1 (.bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (boundedInternalSetSequentWitness_membershipBounded.subst _))))))))

/-- Only the outer container is an unrestricted existential. -/
def internalSetSequentCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ boundedInternalSetSequentContainerWitness.subst ![#1,#0]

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

@[simp] theorem eval_boundedInternalSetSequentWitness_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalSetSequentWitness ↔
      e 1 ∈ (ω : V) ∧ e 2 = ∅ ∧
        IsSupportedInternalSetFormulaCertificate (e 1) (e 3) (e 4) ∧
          (∀ p ∈ e 0, ⟨e 2,p⟩ₖ ∈ e 3) ∧
            V ⊧/![e 0,e 5,e 6,e 7,e 8] boundedHFDecodeWitness := by
  simp [-Defined.eval_iff,boundedInternalSetSequentWitness,eval_boundedNaturalGraph_iff,
    eval_boundedNumeralGraph_iff,Matrix.constant_eq_singleton]
  simp only [zero_def,iff_self,implies_true]

theorem eval_boundedInternalSetSequentContainerWitness_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetSequentContainerWitness ↔
      ∃ K ∈ e 1, ∃ z ∈ e 1, ∃ C ∈ e 1, ∃ U ∈ e 1,
        ∃ c ∈ e 1, ∃ A ∈ e 1, ∃ B ∈ e 1, ∃ f ∈ e 1,
          V ⊧/![e 0,K,z,C,U,c,A,B,f] boundedInternalSetSequentWitness := by
  simp [-Defined.eval_iff,boundedInternalSetSequentContainerWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetSequentContainerWitness_mono_support {Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness) :
    V ⊧/![Γ,D] boundedInternalSetSequentContainerWitness := by
  obtain ⟨K,hK,z,hz,C,hC,U,hU,c,hc,A,hA,B,hB,f,hf,hBody⟩ :=
    (eval_boundedInternalSetSequentContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetSequentContainerWitness_iff _).mpr
    ⟨K,hWD _ hK,z,hWD _ hz,C,hWD _ hC,U,hWD _ hU,c,hWD _ hc,A,hWD _ hA,B,hWD _ hB,f,hWD _ hf,hBody⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- A finite native family of omega-free-name formulas admits one native
finite free bound. This induction is internal, not an external list fold. -/
theorem IsInternalSetSequent.exists_finite_free_bound {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ K ∈ (ω : V), ∀ p ∈ Γ, IsInternalSetFormula K (0 : V) p := by
  have hAll := finiteSet_induction
    (P := fun F : V ↦ (∀ p ∈ F, IsInternalSetOpenFormula p) →
      ∃ K ∈ (ω : V), ∀ p ∈ F, IsInternalSetFormula K (0 : V) p)
    (by unfold IsInternalSetOpenFormula; definability)
    (by intro _; exact ⟨0,zero_mem_ω,fun _ hp ↦ (not_mem_empty hp).elim⟩)
    (by
      intro p F ih hEach
      obtain ⟨K,hK,hF⟩ := ih (fun q hq ↦ hEach q (mem_insert.mpr (.inr hq)))
      obtain ⟨L,hL,hp⟩ := (hEach p (mem_insert.mpr (.inl rfl))).exists_finite_free_bound
      letI : IsOrdinal K := IsOrdinal.nat hK
      letI : IsOrdinal L := IsOrdinal.nat hL
      rcases IsOrdinal.subset_or_supset K L with hKL | hLK
      · refine ⟨L,hL,?_⟩
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact hp
        · exact (hF q hq).mono_free hKL
      · refine ⟨K,hK,?_⟩
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact hp.mono_free hLK
        · exact hF q hq) hΓ.1
  exact hAll hΓ.2

/-- One common HF parsing certificate/support serves an internally finite
family of actual HF formulas. The entire free-name set need not be HF. -/
theorem exists_hf_supportedFormulaCertificate_of_finite {X n Γ : V}
    (hFinite : IsFinite Γ) (hEach : ∀ p ∈ Γ, IsInternalSetFormula X n p)
    (hHF : ∀ p ∈ Γ, p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      IsSupportedInternalSetFormulaCertificate X C U ∧ ∀ p ∈ Γ, ⟨n,p⟩ₖ ∈ C := by
  have hAll := finiteSet_induction
    (P := fun F : V ↦ (∀ p ∈ F, IsInternalSetFormula X n p) →
      (∀ p ∈ F, p ∈ cumulativeHierarchy (ω : V)) →
        ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
          IsSupportedInternalSetFormulaCertificate X C U ∧ ∀ p ∈ F, ⟨n,p⟩ₖ ∈ C)
    (by definability)
    (by
      intro _ _
      exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        ∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,.empty X ∅,
        fun _ hp ↦ (not_mem_empty hp).elim⟩)
    (by
      intro p F ih hEach hHF
      obtain ⟨C,hC,U,hU,hCert,hRows⟩ := ih
        (fun q hq ↦ hEach q (mem_insert.mpr (.inr hq)))
        (fun q hq ↦ hHF q (mem_insert.mpr (.inr hq)))
      obtain ⟨D,hD,W,hW,hAccept⟩ := (hEach p (mem_insert.mpr (.inl rfl))).exists_hf_bounded_certificate
        (hHF p (mem_insert.mpr (.inl rfl)))
      obtain ⟨hNew,hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hAccept
      refine ⟨C ∪ D,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hD,
        U ∪ W,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hU hW,hCert.union hNew,?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact mem_union_iff.mpr (.inr hRoot)
      · exact mem_union_iff.mpr (.inl (hRows q hq))) hFinite
  exact hAll hEach hHF

/-- Soundness includes native finiteness; the bounded decoder rejects
infinite collections even if every individual formula parses. -/
theorem boundedInternalSetSequentWitness_sound {Γ K z C U c A B f : V}
    (h : V ⊧/![Γ,K,z,C,U,c,A,B,f] boundedInternalSetSequentWitness) : IsInternalSetSequent Γ := by
  obtain ⟨hK,hz,hCert,hRows,hDecode⟩ := (eval_boundedInternalSetSequentWitness_iff _).mp h
  refine ⟨isFinite_of_mem_cumulativeHierarchy_omega
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hDecode),?_⟩
  intro p hp
  have hForm := hCert.forget.formula (hRows p hp)
  have hFree : K ⊆ (ω : V) := IsOrdinal.ω.transitive K hK
  simpa only [IsInternalSetOpenFormula,hz,zero_def] using hForm.mono_free hFree

theorem boundedInternalSetSequentContainerWitness_sound {Γ W : V}
    (h : V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness) : IsInternalSetSequent Γ := by
  obtain ⟨_K,_hK,_z,_hz,_C,_hC,_U,_hU,_c,_hc,_A,_hA,_B,_hB,_f,_hf,hBody⟩ :=
    (eval_boundedInternalSetSequentContainerWitness_iff _).mp h
  exact boundedInternalSetSequentWitness_sound hBody

/-- All eight actual auxiliaries may be HF, even for internally
nonstandard finite sequents. No family-choice principle is used. -/
theorem exists_hf_boundedInternalSetSequentWitness {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ K ∈ cumulativeHierarchy (ω : V), ∃ z ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
          ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
            V ⊧/![Γ,K,z,C,U,c,A,B,f] boundedInternalSetSequentWitness := by
  obtain ⟨K,hK,hEach⟩ := hΓ.exists_finite_free_bound
  obtain ⟨C,hC,U,hU,hCert,hRows⟩ := exists_hf_supportedFormulaCertificate_of_finite hΓ.1 hEach
    (fun p hp ↦ (hΓ.2 p hp).mem_cumulativeHierarchy_omega)
  obtain ⟨c,hc,A,hA,B,hB,f,hf,hDecode⟩ := exists_hf_boundedHFMembershipWitness hΓ.mem_cumulativeHierarchy_omega
  refine ⟨K,mem_cumulativeHierarchy_omega_of_mem_omega hK,
    ∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,C,hC,U,hU,c,hc,A,hA,B,hB,f,hf,?_⟩
  exact (eval_boundedInternalSetSequentWitness_iff _).mpr ⟨hK,rfl,hCert,by simpa only [zero_def] using hRows,hDecode⟩

theorem exists_boundedInternalSetSequentWitness {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ K z C U c A B f, V ⊧/![Γ,K,z,C,U,c,A,B,f] boundedInternalSetSequentWitness := by
  obtain ⟨K,_hK,z,_hz,C,_hC,U,_hU,c,_hc,A,_hA,B,_hB,f,_hf,hAccept⟩ :=
    exists_hf_boundedInternalSetSequentWitness hΓ
  exact ⟨K,z,C,U,c,A,B,f,hAccept⟩

theorem IsInternalSetSequent.exists_hf_bounded_certificate {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness := by
  obtain ⟨K,hK,z,hz,C,hC,U,hU,c,hc,A,hA,B,hB,f,hf,hAccept⟩ :=
    exists_hf_boundedInternalSetSequentWitness hΓ
  let values : Fin 8 → V := ![K,z,C,U,c,A,B,f]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK,hz,hC,hU,hc,hA,hB,hf,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 8) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨W,hW,(eval_boundedInternalSetSequentContainerWitness_iff _).mpr
    ⟨K,hMem 0,z,hMem 1,C,hMem 2,U,hMem 3,c,hMem 4,A,hMem 5,B,hMem 6,f,hMem 7,hAccept⟩⟩

theorem IsInternalSetSequent.exists_bounded_certificate {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ W, V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness := by
  obtain ⟨W,_hW,hAccept⟩ := hΓ.exists_hf_bounded_certificate
  exact ⟨W,hAccept⟩

theorem isInternalSetSequent_iff_bounded_certificate {Γ : V} :
    IsInternalSetSequent Γ ↔ ∃ W, V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness :=
  ⟨IsInternalSetSequent.exists_bounded_certificate,
    fun ⟨_W,hAccept⟩ ↦ boundedInternalSetSequentContainerWitness_sound hAccept⟩

theorem isInternalSetSequent_iff_hf_bounded_certificate {Γ : V} :
    IsInternalSetSequent Γ ↔
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness :=
  ⟨IsInternalSetSequent.exists_hf_bounded_certificate,
    fun ⟨_W,_hW,hAccept⟩ ↦ boundedInternalSetSequentContainerWitness_sound hAccept⟩

@[simp] theorem eval_internalSetSequentCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetSequentCertificateGraph ↔ IsInternalSetSequent (e 0) := by
  have hEval : V ⊧/e internalSetSequentCertificateGraph ↔
      ∃ W, V ⊧/![e 0,W] boundedInternalSetSequentContainerWitness := by
    simp [internalSetSequentCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact isInternalSetSequent_iff_bounded_certificate.symm

instance internalSetSequentCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSequent via internalSetSequentCertificateGraph :=
  ⟨eval_internalSetSequentCertificateGraph_iff⟩

theorem eval_internalSetSequentCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetSequentCertificateGraph ↔ V ⊧/e IsInternalSetSequent.dfn := by simp

end LO.FirstOrder.SetTheory
