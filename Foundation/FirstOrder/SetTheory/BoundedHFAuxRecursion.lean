module

public import Foundation.FirstOrder.SetTheory.BoundedHFRecursion
public import Foundation.FirstOrder.SetTheory.NativeFiniteCertificateBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Local auxiliary supports need not fit inside the recursion's value
support. A supplied step has arguments y,p,f,A,C; C bounds the concrete
local certificates while A is the exact domain of the native graph.
Certificate arguments: U,A,B,f,c,D,E,g,C. -/
def boundedHFAuxRecursionCertificate (φ : Semisentence ℒₛₑₜ 5) :
    Semisentence ℒₛₑₜ 9 :=
  boundedHFDecodeWitness.subst ![#0,#4,#5,#6,#7] ⋏
    IsTransitive.dfn.subst ![#0] ⋏ isSubsetOf.subst ![#1,#0] ⋏
    isSubsetOf.subst ![#2,#0] ⋏ boundedFunctionGraph #3 #1 #2 ⋏
    membershipBall #1 (membershipBall #3
      (boundedPairMemGraph #5 #1 #0 ➝ φ.subst ![#0,#1,#5,#3,#10]))

theorem boundedHFAuxRecursionCertificate_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedHFAuxRecursionCertificate φ) :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and (isTransitive_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (isSubsetOf_membershipBounded.subst _)
          (.and (boundedFunctionGraph_membershipBounded _ _ _)
            (.ball #1 (.ball #3 ((boundedPairMemGraph_membershipBounded _ _ _).imp
              (hφ.subst _))))))))

/-- Root arguments y,p,U,A,B,f,c,D,E,g,C. The actual requested graph row
is required; no empty or unrelated computation certificate can suffice. -/
def boundedHFAuxRecursionWitness (φ : Semisentence ℒₛₑₜ 5) :
    Semisentence ℒₛₑₜ 11 :=
  Semiformula.rel Language.Set.Rel.mem ![#1,#3] ⋏
    (boundedHFAuxRecursionCertificate φ).subst ![#2,#3,#4,#5,#6,#7,#8,#9,#10] ⋏
    boundedPairMemGraph #5 #1 #0

theorem boundedHFAuxRecursionWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedHFAuxRecursionWitness φ) :=
  .and (.rel _ _) (.and ((boundedHFAuxRecursionCertificate_membershipBounded hφ).subst _)
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- Nine unrestricted existential auxiliaries, followed by the bounded
checking matrix. The whole graph is not asserted membership-bounded. -/
def hfAuxRecursionCertificateGraph (φ : Semisentence ℒₛₑₜ 5) :
    Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    (boundedHFAuxRecursionWitness φ).subst ![#9,#10,#8,#7,#6,#5,#4,#3,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Acceptance of one fixed external step formula is definable. This is
not a satisfaction predicate for arbitrary native formula codes. -/
def HFAuxRecursionStepAccepted (φ : Semisentence ℒₛₑₜ 5) (y p f A C : V) : Prop :=
  V ⊧/![y,p,f,A,C] φ

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem HFAuxRecursionStepAccepted.defined (φ : Semisentence ℒₛₑₜ 5) :
    Defined (L := ℒₛₑₜ)
      (fun e : Fin 5 → V ↦ HFAuxRecursionStepAccepted φ (e 0) (e 1) (e 2) (e 3) (e 4)) φ :=
  ⟨fun (e : Fin 5 → V) ↦ by
    have he : ![e 0,e 1,e 2,e 3,e 4] = e := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i))))) i
    simp only [HFAuxRecursionStepAccepted,he]⟩

instance HFAuxRecursionStepAccepted.definable (φ : Semisentence ℒₛₑₜ 5) :
    ℒₛₑₜ-relation₅[V] (HFAuxRecursionStepAccepted φ : V → V → V → V → V → Prop) :=
  (HFAuxRecursionStepAccepted.defined φ).to_definable

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_transitive (e : Fin 1 → V) :
    V ⊧/e IsTransitive.dfn ↔ IsTransitive (e 0) :=
  IsTransitive.defined.iff e

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_subset (e : Fin 2 → V) :
    V ⊧/e isSubsetOf ↔ e 0 ⊆ e 1 :=
  Subset.defined_isSubsetOf.iff e

theorem eval_boundedHFAuxRecursionCertificate_iff
    (φ : Semisentence ℒₛₑₜ 5) (e : Fin 9 → V) :
    V ⊧/e (boundedHFAuxRecursionCertificate φ) ↔
      (V ⊧/![e 0,e 4,e 5,e 6,e 7] boundedHFDecodeWitness) ∧
        IsTransitive (e 0) ∧ e 1 ⊆ e 0 ∧ e 2 ⊆ e 0 ∧ e 3 ∈ e 2 ^ e 1 ∧
          ∀ p ∈ e 1, ∀ y ∈ e 2, ⟨p,y⟩ₖ ∈ e 3 →
            V ⊧/![y,p,e 3,e 1,e 8] φ := by
  simp [boundedHFAuxRecursionCertificate,eval_transitive,eval_subset,subset_def,Matrix.constant_eq_singleton,
    -Defined.eval_iff]

theorem eval_boundedHFAuxRecursionWitness_iff
    (φ : Semisentence ℒₛₑₜ 5) (e : Fin 11 → V) :
    V ⊧/e (boundedHFAuxRecursionWitness φ) ↔
      e 1 ∈ e 3 ∧
        (V ⊧/![e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10]
          (boundedHFAuxRecursionCertificate φ)) ∧ ⟨e 1,e 0⟩ₖ ∈ e 5 := by
  simp [boundedHFAuxRecursionWitness,Matrix.constant_eq_singleton,-Defined.eval_iff]
  simp [standardStructure]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_hfAuxRecursionCertificateGraph_iff
    (φ : Semisentence ℒₛₑₜ 5) (e : Fin 2 → V) :
    V ⊧/e (hfAuxRecursionCertificateGraph φ) ↔
      ∃ U A B f c D E g C, V ⊧/![e 0,e 1,U,A,B,f,c,D,E,g,C]
        (boundedHFAuxRecursionWitness φ) := by
  simp [hfAuxRecursionCertificateGraph,Matrix.constant_eq_singleton,-Defined.eval_iff]

variable [V ⊧ₘ* 𝗭𝗙]

/-- The local step must certify both its exact native value and closure
under the supplied dependency relation. No arbitrary definable HF step
is inferred to have bounded syntax from an HF-preservation theorem. -/
theorem boundedHFAuxRecursionWitness_sound
    (φ : Semisentence ℒₛₑₜ 5)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hStep : ∀ y p f A C : V, V ⊧/![y,p,f,A,C] φ →
      y = F p f ∧ ∀ q, R q p → q ∈ A)
    {y p U A B f c D E g C : V}
    (h : V ⊧/![y,p,U,A,B,f,c,D,E,g,C] (boundedHFAuxRecursionWitness φ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = rankRecursion F hF p := by
  obtain ⟨hp,hCert,hPair⟩ := (eval_boundedHFAuxRecursionWitness_iff φ _).mp h
  obtain ⟨hDecode,_hTrans,hAU,_hBU,hf,hRows⟩ :=
    (eval_boundedHFAuxRecursionCertificate_iff φ _).mp hCert
  have hAHF : ∀ x ∈ A, x ∈ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ boundedHFDecodeWitness_mem_support hDecode (hAU x hx)
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  have hGraph : IsLocalRecursionGraph R F f := by
    refine ⟨IsFunction.of_mem hf,?_,?_⟩
    · intro x hx q hqx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z,hz,hxz⟩ := exists_of_mem_function hf x hxA
      rw [hDomain]
      exact (hStep z x f A C (hRows x hxA z hz hxz)).2 q hqx
    · intro x hx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z,hz,hxz⟩ := exists_of_mem_function hf x hxA
      exact (hStep z x f A C (hRows x hxA z hz hxz)).1 ▸ hxz
  exact ⟨hAHF p hp,hGraph.pair_eq_rankRecursion_on hF
    (fun x hx q hqx ↦ hRank x (hAHF x (hDomain ▸ hx)) q hqx) hLocal hPair⟩

/-- Common local supports are collected only over the actual native
finite graph rows. Proved finite definable choice and support monotonicity
replace any external selection of local certificates. -/
theorem exists_hf_boundedHFAuxRecursionWitness
    (φ : Semisentence ℒₛₑₜ 5)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hValues : ∀ p ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF p ∈ cumulativeHierarchy (ω : V))
    (hMono : ∀ y p f A C W : V, C ⊆ W → V ⊧/![y,p,f,A,C] φ →
      V ⊧/![y,p,f,A,W] φ)
    (hComplete : ∀ A B f p y : V, f ∈ cumulativeHierarchy (ω : V) →
      f ∈ B ^ A → IsLocalRecursionGraph R F f → p ∈ A → y ∈ B → ⟨p,y⟩ₖ ∈ f →
        ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y,p,f,A,C] φ)
    {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            ∃ C ∈ cumulativeHierarchy (ω : V),
              V ⊧/![rankRecursion F hF p,p,U,A,B,f,c,D,E,g,C]
                (boundedHFAuxRecursionWitness φ) := by
  obtain ⟨f,hfHF,hRankGraph,hPair⟩ :=
    exists_hf_rankRecursionGraph_of_values F hF hValues hp
  let A := domain f
  let B := range f
  have hAHF : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hfHF
  have hBHF : B ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.range_mem_cumulativeHierarchy hfHF
  have hDomainHF : ∀ x ∈ domain f, x ∈ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive A hAHF x hx
  have hLocalGraph := hRankGraph.to_local_on
    (fun x hx q hqx ↦ hRank x (hDomainHF x hx) q hqx) hLocal
  have hf : f ∈ B ^ A := isFunction_iff.mp hRankGraph.1
  let P : V → V → Prop := fun z C ↦
    HFAuxRecursionStepAccepted φ (kpair.π₂ z) (kpair.π₁ z) f A C
  have hP : ℒₛₑₜ-relation[V] P := by
    dsimp only [P]
    exact Language.DefinableRel₅.comp (P := HFAuxRecursionStepAccepted φ)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction.const f) (Language.DefinableFunction.const A)
      (Language.DefinableFunction.projection 1)
  have hTotal : ∀ z ∈ f, ∃ C ∈ cumulativeHierarchy (ω : V), P z C := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf z hz)
    simpa only [P,HFAuxRecursionStepAccepted,kpair.π₁_kpair,kpair.π₂_kpair] using
      hComplete A B f x y hfHF hf hLocalGraph hx hy hz
  obtain ⟨C,hC,hAccepted⟩ := exists_hf_common_support P hP
    (isFinite_of_mem_cumulativeHierarchy_omega hfHF)
    (fun z _hz S T hST hAccept ↦ hMono _ _ _ _ _ _ hST hAccept) hTotal
  obtain ⟨n,hn,hAn,hBn⟩ :=
    isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage hAHF hBHF
  let U := cumulativeHierarchy n
  have hU : IsTransitive U := cumulativeHierarchy_isTransitive (IsOrdinal.nat hn)
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega hn
  obtain ⟨c,hc,D,hD,E,hE,g,hg,hDecode⟩ := exists_hf_boundedHFMembershipWitness hUHF
  refine ⟨U,hUHF,A,hAHF,B,hBHF,f,hfHF,c,hc,D,hD,E,hE,g,hg,C,hC,?_⟩
  apply (eval_boundedHFAuxRecursionWitness_iff φ _).mpr
  refine ⟨mem_domain_of_kpair_mem hPair,?_,hPair⟩
  apply (eval_boundedHFAuxRecursionCertificate_iff φ _).mpr
  refine ⟨hDecode,hU,hU.transitive A hAn,hU.transitive B hBn,hf,?_⟩
  intro x _hx y _hy hxy
  simpa only [P,HFAuxRecursionStepAccepted,kpair.π₁_kpair,kpair.π₂_kpair] using
    hAccepted ⟨x,y⟩ₖ hxy

end LO.FirstOrder.SetTheory
