module

public import Foundation.FirstOrder.SetTheory.InternalSetHFCertifiedSupport
public import Foundation.FirstOrder.SetTheory.LocalRecursionOnSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A bounded computation checker with an explicitly certified HF
support. Parameters are U,A,B,f,c,D,E,g. The step template uses
y,p,f,U,A,B; the support template has the single parameter U. -/
def boundedHFRecursionCertificate (φ : Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 8 :=
  boundedHFDecodeWitness.subst ![#0,#4,#5,#6,#7] ⋏
    (IsTransitive.dfn.subst ![#0] ⋏
      (isSubsetOf.subst ![#1,#0] ⋏
        (isSubsetOf.subst ![#2,#0] ⋏
          (ψ.subst ![#0] ⋏
            (boundedFunctionGraph #3 #1 #2 ⋏
              membershipBall #1 (membershipBall #3
                (boundedPairMemGraph #5 #1 #0 ➝ φ.subst ![#0,#1,#5,#2,#3,#4])))))))

theorem boundedHFRecursionCertificate_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} {ψ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedHFRecursionCertificate φ ψ) :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and (isTransitive_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (isSubsetOf_membershipBounded.subst _)
          (.and (hψ.subst _)
            (.and (boundedFunctionGraph_membershipBounded _ _ _)
              (.ball _ (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
                (hφ.subst _)))))))))

/-- Root application: y,p,U,A,B,f,c,D,E,g. All existential computation
data remain outside this literal membership-bounded checking matrix. -/
def boundedHFRecursionWitness (φ : Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 10 :=
  Semiformula.rel Language.Set.Rel.mem ![#1,#3] ⋏
    ((boundedHFRecursionCertificate φ ψ).subst ![#2,#3,#4,#5,#6,#7,#8,#9] ⋏
      boundedPairMemGraph #5 #1 #0)

theorem boundedHFRecursionWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} {ψ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedHFRecursionWitness φ ψ) :=
  .and (.rel _ _) (.and ((boundedHFRecursionCertificate_membershipBounded hφ hψ).subst _)
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- An existential bounded-matrix graph. It describes the computation
only on its certified HF domain, not on arbitrary infinite raw inputs.
The eight leading existential quantifiers are not membership bounds. -/
def hfRecursionCertificateGraph (φ : Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    (boundedHFRecursionWitness φ ψ).subst ![#8,#9,#7,#6,#5,#4,#3,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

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

theorem eval_boundedHFRecursionCertificate_iff
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1) (e : Fin 8 → V) :
    V ⊧/e (boundedHFRecursionCertificate φ ψ) ↔
      V ⊧/![e 0,e 4,e 5,e 6,e 7] boundedHFDecodeWitness ∧
        IsTransitive (e 0) ∧ e 1 ⊆ e 0 ∧ e 2 ⊆ e 0 ∧
          V ⊧/![e 0] ψ ∧ e 3 ∈ e 2 ^ e 1 ∧
            ∀ p ∈ e 1, ∀ y ∈ e 2, ⟨p,y⟩ₖ ∈ e 3 → V ⊧/![y,p,e 3,e 0,e 1,e 2] φ := by
  simp [boundedHFRecursionCertificate, subset_def, Matrix.constant_eq_singleton]

theorem eval_boundedHFRecursionWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1) (e : Fin 10 → V) :
    V ⊧/e (boundedHFRecursionWitness φ ψ) ↔
      e 1 ∈ e 3 ∧
        V ⊧/![e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9] (boundedHFRecursionCertificate φ ψ) ∧
          ⟨e 1,e 0⟩ₖ ∈ e 5 := by
  simp [boundedHFRecursionWitness]
  simp [standardStructure, Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Soundness requires a concrete step verification theorem, not merely
a bound on a definable function's values. Local rank decrease is needed
only at HF inputs because the support is itself explicitly certified. -/
theorem boundedHFRecursionWitness_sound
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hStep : ∀ U A B f p y : V, U ∈ cumulativeHierarchy (ω : V) →
      IsTransitive U → A ⊆ U → B ⊆ U → V ⊧/![U] ψ →
      f ∈ B ^ A → p ∈ A → y ∈ B → V ⊧/![y,p,f,U,A,B] φ →
      y = F p f ∧ ∀ q, R q p → q ∈ A)
    {y p U A B f c D E g : V}
    (h : V ⊧/![y,p,U,A,B,f,c,D,E,g] (boundedHFRecursionWitness φ ψ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = rankRecursion F hF p := by
  obtain ⟨hp,hCert,hPair⟩ := (eval_boundedHFRecursionWitness_iff φ ψ _).mp h
  obtain ⟨hUCert,hU,hAU,hBU,hψ,hf,hRows⟩ :=
    (eval_boundedHFRecursionCertificate_iff φ ψ _).mp hCert
  have hUHF := boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hUCert
  have hAHF : ∀ x ∈ A, x ∈ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ boundedHFDecodeWitness_mem_support hUCert (hAU x hx)
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  have hGraph : IsLocalRecursionGraph R F f := by
    refine ⟨IsFunction.of_mem hf,?_,?_⟩
    · intro x hx q hqx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z,hz,hxz⟩ := exists_of_mem_function hf x hxA
      have hh := hStep U A B f x z hUHF hU hAU hBU hψ hf hxA hz (hRows x hxA z hz hxz)
      rw [hDomain]
      exact hh.2 q hqx
    · intro x hx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z,hz,hxz⟩ := exists_of_mem_function hf x hxA
      have hh := hStep U A B f x z hUHF hU hAU hBU hψ hf hxA hz (hRows x hxA z hz hxz)
      exact hh.1 ▸ hxz
  exact ⟨hAHF p hp,hGraph.pair_eq_rankRecursion_on hF
    (fun x hx q hqx ↦ hRank x (hAHF x (hDomain ▸ hx)) q hqx) hLocal hPair⟩

/-- HF-preserving native computations have finite certificates when
their concrete step verifier is complete on local solution graphs.
Support closure is supplied by a fixed HF seed and a hierarchy-stage
law; no family of support bounds or encodings is selected. -/
theorem exists_hf_boundedHFRecursionWitness
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hValues : ∀ p ∈ cumulativeHierarchy (ω : V), rankRecursion F hF p ∈ cumulativeHierarchy (ω : V))
    (s : V) (hs : s ∈ cumulativeHierarchy (ω : V))
    (hStages : ∀ n ∈ (ω : V), s ∈ cumulativeHierarchy n →
      V ⊧/![cumulativeHierarchy n] ψ)
    (hComplete : ∀ U A B f p y : V, U ∈ cumulativeHierarchy (ω : V) →
      IsTransitive U → A ⊆ U → B ⊆ U → V ⊧/![U] ψ →
      f ∈ B ^ A → IsLocalRecursionGraph R F f → p ∈ A → y ∈ B →
      ⟨p,y⟩ₖ ∈ f → V ⊧/![y,p,f,U,A,B] φ)
    {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![rankRecursion F hF p,p,U,A,B,f,c,D,E,g]
              (boundedHFRecursionWitness φ ψ) := by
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
  have hBs := isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hBHF hs
  obtain ⟨n,hn,hAn,hBsn⟩ :=
    isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage hAHF hBs
  let U := cumulativeHierarchy n
  have hU : IsTransitive U := cumulativeHierarchy_isTransitive (IsOrdinal.nat hn)
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hBn : B ∈ U := hU.transitive _ hBsn B (mem_doubleton_iff.mpr (Or.inl rfl))
  have hsn : s ∈ U := hU.transitive _ hBsn s (mem_doubleton_iff.mpr (Or.inr rfl))
  have hAU : A ⊆ U := hU.transitive A hAn
  have hBU : B ⊆ U := hU.transitive B hBn
  have hψ : V ⊧/![U] ψ := hStages n hn hsn
  have hf : f ∈ B ^ A := isFunction_iff.mp hRankGraph.1
  obtain ⟨c,hc,D,hD,E,hE,g,hg,hUCert⟩ := exists_hf_boundedHFMembershipWitness hUHF
  refine ⟨U,hUHF,A,hAHF,B,hBHF,f,hfHF,c,hc,D,hD,E,hE,g,hg,?_⟩
  apply (eval_boundedHFRecursionWitness_iff φ ψ _).mpr
  refine ⟨mem_domain_of_kpair_mem hPair,?_,hPair⟩
  apply (eval_boundedHFRecursionCertificate_iff φ ψ _).mpr
  refine ⟨hUCert,hU,hAU,hBU,hψ,hf,?_⟩
  intro x hx y hy hxy
  exact hComplete U A B f x y hUHF hU hAU hBU hψ hf hLocalGraph hx hy hxy

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem eval_hfRecursionCertificateGraph_iff
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1) (e : Fin 2 → V) :
    V ⊧/e (hfRecursionCertificateGraph φ ψ) ↔
      ∃ U A B f c D E g, V ⊧/![e 0,e 1,U,A,B,f,c,D,E,g]
        (boundedHFRecursionWitness φ ψ) := by
  simp [hfRecursionCertificateGraph, Matrix.constant_eq_singleton]

end LO.FirstOrder.SetTheory
