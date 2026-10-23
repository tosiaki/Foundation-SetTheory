module

public import Foundation.FirstOrder.SetTheory.InternalSetConcreteTaitRuleBounded
public import Foundation.FirstOrder.SetTheory.InternalSetTaitDerivationWithRuleBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
namespace InternalSetConcreteTheory

/-- Arguments d,W. The otherwise unused theory slot is filled by d;
no infinite native theory set occurs as a parameter of this matrix. -/
def derivationWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 2 :=
  (boundedInternalSetTaitDerivationWitnessWithRule s.ruleWithTheoryWitness).subst ![#0,#0,#1]

theorem derivationWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.derivationWitness :=
  (boundedInternalSetTaitDerivationWitnessWithRule_membershipBounded _
    s.ruleWithTheoryWitness_membershipBounded).subst _

def derivationCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ s.derivationWitness.subst ![#1,#0]

/-- Arguments Γ,d,W. Occurrence uses an actual row of the proof graph. -/
def provabilityWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  s.derivationWitness.subst ![#1,#2] ⋏ boundedRangeMemGraph #0 #1

theorem provabilityWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.provabilityWitness :=
  .and (s.derivationWitness_membershipBounded.subst _) (boundedRangeMemGraph_membershipBounded _ _)

def provabilityCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ ∃⁰ s.provabilityWitness.subst ![#2,#1,#0]

/-- Arguments p,d,W. The singleton sequent is another bounded witness,
not an unbounded graph call hidden inside the checking matrix. -/
def sentenceProvabilityWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2
    (boundedSingletonGraph #0 #1 ⋏ s.provabilityWitness.subst ![#0,#2,#3])

theorem sentenceProvabilityWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.sentenceProvabilityWitness :=
  .bex #2 (.and (boundedSingletonGraph_membershipBounded _ _)
    (s.provabilityWitness_membershipBounded.subst _))

def sentenceProvabilityCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ ∃⁰ s.sentenceProvabilityWitness.subst ![#2,#1,#0]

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

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_derivationWitness_iff (s : InternalSetConcreteTheory) (e : Fin 2 → V) :
    V ⊧/e s.derivationWitness ↔
      V ⊧/![e 0,e 0,e 1] (boundedInternalSetTaitDerivationWitnessWithRule s.ruleWithTheoryWitness) := by
  simp [-Defined.eval_iff,derivationWitness,Matrix.constant_eq_singleton]

theorem eval_provabilityWitness_iff (s : InternalSetConcreteTheory) (e : Fin 3 → V) :
    V ⊧/e s.provabilityWitness ↔
      (V ⊧/![e 1,e 2] s.derivationWitness) ∧ e 0 ∈ range (e 1) := by
  simp [-Defined.eval_iff,provabilityWitness,eval_boundedRangeMemGraph_iff,Matrix.constant_eq_singleton]

theorem eval_sentenceProvabilityWitness_iff (s : InternalSetConcreteTheory) (e : Fin 3 → V) :
    V ⊧/e s.sentenceProvabilityWitness ↔
      ∃ Γ ∈ e 2, Γ = ({e 0} : V) ∧ V ⊧/![Γ,e 1,e 2] s.provabilityWitness := by
  simp [-Defined.eval_iff,sentenceProvabilityWitness,eval_boundedSingletonGraph_iff,
    Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

theorem derivationWitness_mono_support (s : InternalSetConcreteTheory) {d W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![d,W] s.derivationWitness) :
    V ⊧/![d,D] s.derivationWitness := by
  apply (s.eval_derivationWitness_iff ![d,D]).mpr
  exact boundedInternalSetTaitDerivationWitnessWithRule_mono_support s.ruleWithTheoryWitness
    (P := d) (d := d) (W := W) (D := D)
    (fun H Γ W D hWD h ↦ s.ruleWithTheoryWitness_mono_support
      (P := d) (H := H) (Γ := Γ) (W := W) (D := D) hWD h)
    hWD ((s.eval_derivationWitness_iff ![d,W]).mp h)

theorem derivationWitness_sound (s : InternalSetConcreteTheory) {d W : V}
    (h : V ⊧/![d,W] s.derivationWitness) :
    IsInternalSetTaitDerivation (s.axioms : V) d :=
  boundedInternalSetTaitDerivationWitnessWithRule_sound s.ruleWithTheoryWitness
    (P := d) (T := (s.axioms : V)) (d := d) (W := W)
    (fun H Γ W h ↦ s.ruleWithTheoryWitness_sound (P := d) (H := H) (Γ := Γ) (W := W) h)
    ((s.eval_derivationWitness_iff ![d,W]).mp h)

/-- The entire native proof and its shared checking container are HF.
The proof's length and syntax need not be externally standard. -/
theorem exists_hf_derivationWitness (s : InternalSetConcreteTheory) {d : V}
    (hd : IsInternalSetTaitDerivation (s.axioms : V) d) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![d,W] s.derivationWitness := by
  obtain ⟨W,hW,h⟩ := exists_hf_boundedInternalSetTaitDerivationWitnessWithRule s.ruleWithTheoryWitness
    (P := d) (T := (s.axioms : V)) (d := d)
    (fun H Γ W D hWD h ↦ s.ruleWithTheoryWitness_mono_support
      (P := d) (H := H) (Γ := Γ) (W := W) (D := D) hWD h)
    (fun H Γ hRule ↦ s.exists_hf_ruleWithTheoryWitness (P := d) (H := H) (Γ := Γ) hRule) hd
  exact ⟨W,hW,(s.eval_derivationWitness_iff ![d,W]).mpr h⟩

theorem provabilityWitness_mono_support (s : InternalSetConcreteTheory) {Γ d W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![Γ,d,W] s.provabilityWitness) :
    V ⊧/![Γ,d,D] s.provabilityWitness := by
  obtain ⟨hd,hOccurs⟩ := (s.eval_provabilityWitness_iff ![Γ,d,W]).mp h
  exact (s.eval_provabilityWitness_iff ![Γ,d,D]).mpr ⟨s.derivationWitness_mono_support hWD hd,hOccurs⟩

theorem provabilityWitness_sound (s : InternalSetConcreteTheory) {Γ d W : V}
    (h : V ⊧/![Γ,d,W] s.provabilityWitness) : InternalSetTaitProvable (s.axioms : V) Γ := by
  obtain ⟨hd,hOccurs⟩ := (s.eval_provabilityWitness_iff ![Γ,d,W]).mp h
  exact ⟨d,s.derivationWitness_sound hd,hOccurs⟩

theorem exists_hf_provabilityWitness (s : InternalSetConcreteTheory) {Γ : V}
    (h : InternalSetTaitProvable (s.axioms : V) Γ) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![Γ,d,W] s.provabilityWitness := by
  obtain ⟨d,hd,hOccurs⟩ := h
  obtain ⟨W,hW,hAccept⟩ := s.exists_hf_derivationWitness hd
  exact ⟨d,hd.mem_cumulativeHierarchy_omega,W,hW,
    (s.eval_provabilityWitness_iff ![Γ,d,W]).mpr ⟨hAccept,hOccurs⟩⟩

theorem sentenceProvabilityWitness_mono_support (s : InternalSetConcreteTheory) {p d W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![p,d,W] s.sentenceProvabilityWitness) :
    V ⊧/![p,d,D] s.sentenceProvabilityWitness := by
  obtain ⟨Γ,hΓ,hEq,hAccept⟩ := (s.eval_sentenceProvabilityWitness_iff ![p,d,W]).mp h
  exact (s.eval_sentenceProvabilityWitness_iff ![p,d,D]).mpr
    ⟨Γ,hWD _ hΓ,hEq,s.provabilityWitness_mono_support hWD hAccept⟩

theorem sentenceProvabilityWitness_sound (s : InternalSetConcreteTheory) {p d W : V}
    (h : V ⊧/![p,d,W] s.sentenceProvabilityWitness) :
    InternalSetTaitProvable (s.axioms : V) ({p} : V) := by
  obtain ⟨Γ,_hΓ,hEq,hAccept⟩ := (s.eval_sentenceProvabilityWitness_iff ![p,d,W]).mp h
  have hResult := s.provabilityWitness_sound hAccept
  dsimp only [Matrix.cons_val] at hEq hResult
  exact hEq ▸ hResult

theorem exists_hf_sentenceProvabilityWitness (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p,d,W] s.sentenceProvabilityWitness := by
  have hSequent : IsInternalSetSequent ({p} : V) :=
    InternalSetTaitProvable.sequent (T := (s.axioms : V)) (Γ := ({p} : V)) h
  have hΓHF : ({p} : V) ∈ cumulativeHierarchy (ω : V) := hSequent.mem_cumulativeHierarchy_omega
  obtain ⟨d,hd,hOccurs⟩ := h
  obtain ⟨C,hC,hAccept⟩ := s.exists_hf_derivationWitness (d := d) hd
  let W : V := insert ({p} : V) C
  have hCW : C ⊆ W := fun x hx ↦ mem_insert.mpr (.inr hx)
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hΓHF hC
  have hAcceptW : V ⊧/![d,W] s.derivationWitness :=
    s.derivationWitness_mono_support (d := d) (W := C) (D := W) hCW hAccept
  have hProvW : V ⊧/![({p} : V),d,W] s.provabilityWitness :=
    (s.eval_provabilityWitness_iff ![({p} : V),d,W]).mpr ⟨hAcceptW,hOccurs⟩
  have hMem : ({p} : V) ∈ W := mem_insert.mpr (.inl rfl)
  exact ⟨d,hd.mem_cumulativeHierarchy_omega,W,hW,
    (s.eval_sentenceProvabilityWitness_iff ![p,d,W]).mpr ⟨({p} : V),hMem,rfl,hProvW⟩⟩

@[simp] theorem eval_derivationCertificateGraph_iff (s : InternalSetConcreteTheory) (e : Fin 1 → V) :
    V ⊧/e s.derivationCertificateGraph ↔ IsInternalSetTaitDerivation (s.axioms : V) (e 0) := by
  have hRaw : V ⊧/e s.derivationCertificateGraph ↔ ∃ W,V ⊧/![e 0,W] s.derivationWitness := by
    simp [-Defined.eval_iff,derivationCertificateGraph,Matrix.constant_eq_singleton]
  rw [hRaw]
  exact ⟨fun ⟨_W,h⟩ ↦ s.derivationWitness_sound h,
    fun h ↦ by obtain ⟨W,_hW,hAccept⟩ := s.exists_hf_derivationWitness h
               exact ⟨W,hAccept⟩⟩

@[simp] theorem eval_provabilityCertificateGraph_iff (s : InternalSetConcreteTheory) (e : Fin 1 → V) :
    V ⊧/e s.provabilityCertificateGraph ↔ InternalSetTaitProvable (s.axioms : V) (e 0) := by
  have hRaw : V ⊧/e s.provabilityCertificateGraph ↔ ∃ d W,V ⊧/![e 0,d,W] s.provabilityWitness := by
    simp [-Defined.eval_iff,provabilityCertificateGraph,Matrix.constant_eq_singleton]
  rw [hRaw]
  exact ⟨fun ⟨_d,_W,h⟩ ↦ s.provabilityWitness_sound h,
    fun h ↦ by obtain ⟨d,_hd,W,_hW,hAccept⟩ := s.exists_hf_provabilityWitness h
               exact ⟨d,W,hAccept⟩⟩

@[simp] theorem eval_sentenceProvabilityCertificateGraph_iff (s : InternalSetConcreteTheory) (e : Fin 1 → V) :
    V ⊧/e s.sentenceProvabilityCertificateGraph ↔ InternalSetTaitProvable (s.axioms : V) ({e 0} : V) := by
  have hRaw : V ⊧/e s.sentenceProvabilityCertificateGraph ↔
      ∃ d W,V ⊧/![e 0,d,W] s.sentenceProvabilityWitness := by
    simp [-Defined.eval_iff,sentenceProvabilityCertificateGraph,Matrix.constant_eq_singleton]
  rw [hRaw]
  exact ⟨fun ⟨_d,_W,h⟩ ↦ s.sentenceProvabilityWitness_sound h,
    fun h ↦ by obtain ⟨d,_hd,W,_hW,hAccept⟩ := s.exists_hf_sentenceProvabilityWitness h
               exact ⟨d,W,hAccept⟩⟩

instance derivationCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-predicate[V] (IsInternalSetTaitDerivation (s.axioms : V)) via s.derivationCertificateGraph :=
  ⟨s.eval_derivationCertificateGraph_iff⟩

instance provabilityCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-predicate[V] (InternalSetTaitProvable (s.axioms : V)) via s.provabilityCertificateGraph :=
  ⟨s.eval_provabilityCertificateGraph_iff⟩

instance sentenceProvabilityCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-predicate[V] (fun p ↦ InternalSetTaitProvable (s.axioms : V) ({p} : V))
      via s.sentenceProvabilityCertificateGraph :=
  ⟨s.eval_sentenceProvabilityCertificateGraph_iff⟩

end InternalSetConcreteTheory

def internalSetZFProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zf.sentenceProvabilityCertificateGraph
def internalSetZFCProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zfc.sentenceProvabilityCertificateGraph
def internalSetZFIProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zfi.sentenceProvabilityCertificateGraph
def internalSetZFCIProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zfci.sentenceProvabilityCertificateGraph

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem eval_internalSetZFProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFProvabilityCertificateGraph ↔ InternalSetZFProvable (e 0) := by
  simpa only [internalSetZFProvabilityCertificateGraph,InternalSetConcreteTheory.axioms,
    InternalSetZFProvable] using InternalSetConcreteTheory.zf.eval_sentenceProvabilityCertificateGraph_iff e

@[simp] theorem eval_internalSetZFCProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFCProvabilityCertificateGraph ↔ InternalSetZFCProvable (e 0) := by
  simpa only [internalSetZFCProvabilityCertificateGraph,InternalSetConcreteTheory.axioms,
    InternalSetZFCProvable] using InternalSetConcreteTheory.zfc.eval_sentenceProvabilityCertificateGraph_iff e

@[simp] theorem eval_internalSetZFIProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFIProvabilityCertificateGraph ↔ InternalSetZFIProvable (e 0) := by
  simpa only [internalSetZFIProvabilityCertificateGraph,InternalSetConcreteTheory.axioms,
    InternalSetZFIProvable] using InternalSetConcreteTheory.zfi.eval_sentenceProvabilityCertificateGraph_iff e

@[simp] theorem eval_internalSetZFCIProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFCIProvabilityCertificateGraph ↔ InternalSetZFCIProvable (e 0) := by
  simpa only [internalSetZFCIProvabilityCertificateGraph,InternalSetConcreteTheory.axioms,
    InternalSetZFCIProvable] using InternalSetConcreteTheory.zfci.eval_sentenceProvabilityCertificateGraph_iff e

instance internalSetZFProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFProvable via internalSetZFProvabilityCertificateGraph :=
  ⟨eval_internalSetZFProvabilityCertificateGraph_iff⟩
instance internalSetZFCProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCProvable via internalSetZFCProvabilityCertificateGraph :=
  ⟨eval_internalSetZFCProvabilityCertificateGraph_iff⟩
instance internalSetZFIProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFIProvable via internalSetZFIProvabilityCertificateGraph :=
  ⟨eval_internalSetZFIProvabilityCertificateGraph_iff⟩
instance internalSetZFCIProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCIProvable via internalSetZFCIProvabilityCertificateGraph :=
  ⟨eval_internalSetZFCIProvabilityCertificateGraph_iff⟩

theorem eval_internalSetZFProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFProvable.dfn := by simp
theorem eval_internalSetZFCProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFCProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFCProvable.dfn := by simp
theorem eval_internalSetZFIProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFIProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFIProvable.dfn := by simp
theorem eval_internalSetZFCIProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFCIProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFCIProvable.dfn := by simp

end LO.FirstOrder.SetTheory
