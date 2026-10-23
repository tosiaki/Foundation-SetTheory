module

public import Foundation.FirstOrder.SetTheory.InternalSetSequentBounded
public import Foundation.FirstOrder.SetTheory.NativeFiniteCertificateBounds
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A native finite sequence of sequents, without checking its inference
rules. Its domain is an internal natural, not an external finite list. -/
def IsInternalSetSequentSequence {V : Type*} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (d : V) : Prop :=
  IsFunction d ∧ domain d ∈ (ω : V) ∧ ∀ Γ ∈ range d, IsInternalSetSequent Γ

/-- Arguments d,n,H,W. Both the domain n and range H are exact. All
actual labels share the existing bounded sequent certificate container W.
No axiom set or rule correctness is hidden in this skeleton. -/
def boundedInternalSetSequentSequenceWitness : Semisentence ℒₛₑₜ 4 :=
  boundedNaturalGraph #1 ⋏
    (boundedFunctionGraph #0 #1 #2 ⋏
      (boundedRangeGraph #2 #0 ⋏
        membershipBall #2 (boundedInternalSetSequentContainerWitness.subst ![#0,#4])))

theorem boundedInternalSetSequentSequenceWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentSequenceWitness :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.and (boundedRangeGraph_membershipBounded _ _)
        (.ball #2 (boundedInternalSetSequentContainerWitness_membershipBounded.subst _))))

/-- Arguments d,W. The two skeleton auxiliaries n,H and all sequent
auxiliaries are membership-bounded; W itself need not be HF or transitive. -/
def boundedInternalSetSequentSequenceContainerWitness : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2
    (boundedInternalSetSequentSequenceWitness.subst ![#2,#1,#0,#3]))

theorem boundedInternalSetSequentSequenceContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentSequenceContainerWitness :=
  .bex #1 (.bex #2 (boundedInternalSetSequentSequenceWitness_membershipBounded.subst _))

def internalSetSequentSequenceCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ boundedInternalSetSequentSequenceContainerWitness.subst ![#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance IsInternalSetSequentSequence.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetSequentSequence := by
  unfold IsInternalSetSequentSequence
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  · definability

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetSequentSequenceWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetSequentSequenceWitness ↔
      e 1 ∈ (ω : V) ∧ e 0 ∈ e 2 ^ e 1 ∧ e 2 = range (e 0) ∧
        ∀ Γ ∈ e 2, V ⊧/![Γ,e 3] boundedInternalSetSequentContainerWitness := by
  simp [-Defined.eval_iff,boundedInternalSetSequentSequenceWitness,
    eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff,
    eval_boundedRangeGraph_iff,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetSequentSequenceContainerWitness_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetSequentSequenceContainerWitness ↔
      ∃ n ∈ e 1, ∃ H ∈ e 1,
        V ⊧/![e 0,n,H,e 1] boundedInternalSetSequentSequenceWitness := by
  simp [-Defined.eval_iff,boundedInternalSetSequentSequenceContainerWitness,
    Matrix.constant_eq_singleton]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetSequentSequenceWitness_mono_support {d n H W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![d,n,H,W] boundedInternalSetSequentSequenceWitness) :
    V ⊧/![d,n,H,D] boundedInternalSetSequentSequenceWitness := by
  obtain ⟨hn,hf,hH,hEach⟩ := (eval_boundedInternalSetSequentSequenceWitness_iff _).mp h
  exact (eval_boundedInternalSetSequentSequenceWitness_iff _).mpr
    ⟨hn,hf,hH,fun Γ hΓ ↦ boundedInternalSetSequentContainerWitness_mono_support hWD (hEach Γ hΓ)⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetSequentSequenceContainerWitness_mono_support {d W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![d,W] boundedInternalSetSequentSequenceContainerWitness) :
    V ⊧/![d,D] boundedInternalSetSequentSequenceContainerWitness := by
  obtain ⟨n,hn,H,hH,hBody⟩ := (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mpr
    ⟨n,hWD _ hn,H,hWD _ hH,boundedInternalSetSequentSequenceWitness_mono_support hWD hBody⟩

theorem boundedInternalSetSequentSequenceWitness_sound {d n H W : V}
    (h : V ⊧/![d,n,H,W] boundedInternalSetSequentSequenceWitness) :
    IsInternalSetSequentSequence d := by
  obtain ⟨hn,hf,hH,hEach⟩ := (eval_boundedInternalSetSequentSequenceWitness_iff _).mp h
  refine ⟨IsFunction.of_mem hf,domain_eq_of_mem_function hf ▸ hn,?_⟩
  intro Γ hΓ
  exact boundedInternalSetSequentContainerWitness_sound (hEach Γ (hH.symm ▸ hΓ))

theorem boundedInternalSetSequentSequenceContainerWitness_sound {d W : V}
    (h : V ⊧/![d,W] boundedInternalSetSequentSequenceContainerWitness) :
    IsInternalSetSequentSequence d := by
  obtain ⟨_n,_hn,_H,_hH,hBody⟩ := (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mp h
  exact boundedInternalSetSequentSequenceWitness_sound hBody

theorem IsInternalSetSequentSequence.range_mem_cumulativeHierarchy_omega {d : V}
    (hd : IsInternalSetSequentSequence d) : range d ∈ cumulativeHierarchy (ω : V) :=
  (hd.1.range_isFinite (IsFinite.of_mem_ω hd.2.1)).mem_cumulativeHierarchy_omega
    (fun Γ hΓ ↦ (hd.2.2 Γ hΓ).mem_cumulativeHierarchy_omega)

theorem IsInternalSetSequentSequence.mem_cumulativeHierarchy_omega {d : V}
    (hd : IsInternalSetSequentSequence d) : d ∈ cumulativeHierarchy (ω : V) :=
  hd.1.mem_cumulativeHierarchy_of_domain_range isLimitOrdinal_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hd.2.1)
    hd.range_mem_cumulativeHierarchy_omega

private def sequentCertificateAccepted (Γ W : V) : Prop :=
  V ⊧/![Γ,W] boundedInternalSetSequentContainerWitness

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem sequentCertificateAccepted_definable :
    ℒₛₑₜ-relation[V] (sequentCertificateAccepted : V → V → Prop) :=
  (show ℒₛₑₜ-relation[V] sequentCertificateAccepted
      via boundedInternalSetSequentContainerWitness from
    ⟨fun e ↦ by
      have he : ![e 0,e 1] = e := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i
      simp only [sequentCertificateAccepted,he]⟩).to_definable

/-- The common support is collected over the actual native finite range,
not over a meta-level list of proof lines or an external natural length. -/
theorem IsInternalSetSequentSequence.exists_hf_bounded_witness {d : V}
    (hd : IsInternalSetSequentSequence d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d,domain d,range d,W] boundedInternalSetSequentSequenceWitness := by
  obtain ⟨W,hW,hEach⟩ := exists_hf_common_support
    (sequentCertificateAccepted : V → V → Prop) sequentCertificateAccepted_definable
    (hd.1.range_isFinite (IsFinite.of_mem_ω hd.2.1))
    (by
      intro Γ _Γ C E hCE hAccept
      exact boundedInternalSetSequentContainerWitness_mono_support hCE hAccept)
    (by
      intro Γ hΓ
      exact (hd.2.2 Γ hΓ).exists_hf_bounded_certificate)
  exact ⟨W,hW,(eval_boundedInternalSetSequentSequenceWitness_iff _).mpr
    ⟨hd.2.1,hd.1.mem_function,rfl,hEach⟩⟩

theorem IsInternalSetSequentSequence.exists_hf_bounded_certificate {d : V}
    (hd : IsInternalSetSequentSequence d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d,W] boundedInternalSetSequentSequenceContainerWitness := by
  obtain ⟨C,hC,hAccept⟩ := hd.exists_hf_bounded_witness
  let W := insert (domain d) (insert (range d) C)
  have hCW : C ⊆ W := by
    intro x hx
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx)))
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hd.2.1)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hd.range_mem_cumulativeHierarchy_omega hC)
  exact ⟨W,hW,(eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mpr
    ⟨domain d,mem_insert.mpr (.inl rfl),range d,mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))),
      boundedInternalSetSequentSequenceWitness_mono_support hCW hAccept⟩⟩

theorem isInternalSetSequentSequence_iff_hf_bounded_certificate {d : V} :
    IsInternalSetSequentSequence d ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d,W] boundedInternalSetSequentSequenceContainerWitness :=
  ⟨IsInternalSetSequentSequence.exists_hf_bounded_certificate,
    fun ⟨_W,_hW,hAccept⟩ ↦ boundedInternalSetSequentSequenceContainerWitness_sound hAccept⟩

@[simp] theorem eval_internalSetSequentSequenceCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetSequentSequenceCertificateGraph ↔ IsInternalSetSequentSequence (e 0) := by
  have hEval : V ⊧/e internalSetSequentSequenceCertificateGraph ↔
      ∃ W, V ⊧/![e 0,W] boundedInternalSetSequentSequenceContainerWitness := by
    simp [internalSetSequentSequenceCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨_W,hAccept⟩
    exact boundedInternalSetSequentSequenceContainerWitness_sound hAccept
  · intro hd
    obtain ⟨W,_hW,hAccept⟩ := hd.exists_hf_bounded_certificate
    exact ⟨W,hAccept⟩

instance internalSetSequentSequenceCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSequentSequence via internalSetSequentSequenceCertificateGraph :=
  ⟨eval_internalSetSequentSequenceCertificateGraph_iff⟩

theorem isInternalSetSequentSequence_empty : IsInternalSetSequentSequence (∅ : V) := by
  refine ⟨inferInstance,?_,?_⟩
  · simpa only [domain_empty,zero_def] using (zero_mem_ω (V := V))
  · intro Γ hΓ
    exact (not_mem_empty (by simpa only [range_empty] using hΓ)).elim

/-- Every actual Tait derivation has this skeleton. The converse is not
claimed: this certificate intentionally does not check any inference rule. -/
theorem IsInternalSetTaitDerivation.sequentSequence {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : IsInternalSetSequentSequence d :=
  ⟨hd.isFunction,hd.domain_mem_omega,fun _Γ hΓ ↦ hd.sequents hΓ⟩

theorem IsInternalSetTaitDerivation.exists_hf_sequentSequence_certificate {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d,W] boundedInternalSetSequentSequenceContainerWitness :=
  hd.sequentSequence.exists_hf_bounded_certificate

end LO.FirstOrder.SetTheory
