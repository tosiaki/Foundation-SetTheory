module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A fixed finite prefix, from outside in. `true` denotes ∃, `false` denotes ∀. -/
noncomputable def internalSetQuantifierPrefix : List Bool → V → V
  | [], p => p
  | true :: bs, p => internalSetExs (internalSetQuantifierPrefix bs p)
  | false :: bs, p => internalSetAll (internalSetQuantifierPrefix bs p)

/-- Native arity seen by the matrix, after the prefix has been read. -/
noncomputable def internalSetPrefixArity : List Bool → V → V
  | [], n => n
  | _ :: bs, n => internalSetPrefixArity bs (succ n)

private theorem prefixFormula (bs : List Bool) {X n p : V} (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (internalSetPrefixArity bs n) p) :
    IsInternalSetFormula X n (internalSetQuantifierPrefix bs p) := by
  induction bs generalizing n with
  | nil => exact hp.formula
  | cons b bs ih =>
    cases b
    · exact isInternalSetFormula_all_iff.mpr ⟨hn,ih (ω_succ_closed hn) hp⟩
    · exact isInternalSetFormula_exs_iff.mpr ⟨hn,ih (ω_succ_closed hn) hp⟩

/-- Class-side semantics in L. Only the (standard finite) unbounded
prefix is read externally. The bounded matrix may have nonstandard depth. -/
def ConstructibleNativePrefixTruth : List Bool → V → V → V → V → Prop
  | [], X, ε, v, p => InternalSetBoundedTruth X ε v p
  | true :: bs, X, ε, v, p => ∃ w : V, IsConstructible w ∧
      ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p
  | false :: bs, X, ε, v, p => ∀ w : V, IsConstructible w →
      ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p

theorem ConstructibleNativePrefixTruth.definable (bs : List Bool) :
    ℒₛₑₜ-relation₄[V] (ConstructibleNativePrefixTruth bs) := by
  induction bs with
  | nil => exact InternalSetBoundedTruth.definable
  | cons b bs ih =>
    letI := ih
    cases b <;> simp only [ConstructibleNativePrefixTruth] <;> definability

/-- Finite lists of individually definable witness tests can be closed
at the same stage. Their formulas need not be members of a uniformly
definable (possibly infinite) family. -/
private theorem packageWitnessTests (I : V) (rs : List (V → V → V → Prop))
    (hr : ∀ r ∈ rs, ℒₛₑₜ-relation₃[V] r) :
    ∃ S : V → V → V → Prop, (ℒₛₑₜ-relation₃[V] S) ∧ ∃ J : V, ∀ A : V,
      IsFamilyWitnessClosed (fun j t w ↦ IsConstructible w ∧ S j t w) J A →
      ∀ r ∈ rs, IsFamilyWitnessClosed (fun i t w ↦ IsConstructible w ∧ r i t w) I A := by
  induction rs with
  | nil => exact ⟨fun _ _ _ ↦ False,by definability,∅,by simp⟩
  | cons r rs ih =>
    letI := hr r (by simp)
    obtain ⟨S,hS,J,hOld⟩ := ih (fun z hz ↦ hr z (by simp [hz]))
    letI := hS
    let T : V → V → V → Prop := fun j t w ↦
      (kpair.π₁ j = (0 : V) ∧ r (kpair.π₂ j) t w) ∨
      (kpair.π₁ j = (1 : V) ∧ S (kpair.π₂ j) t w)
    have hT : ℒₛₑₜ-relation₃[V] T := by unfold T; definability
    refine ⟨T,hT,(2 : V) ×ˢ (I ∪ J),?_⟩
    intro A h q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro i hi t ht ex
      have hj : ⟨(0 : V),i⟩ₖ ∈ (2 : V) ×ˢ (I ∪ J) :=
        kpair_mem_iff.mpr ⟨by simp,subset_union_left I J i hi⟩
      simpa [T] using h _ hj t ht (by simpa [T] using ex)
    · apply hOld A _ q hq
      intro i hi t ht ex
      have hj : ⟨(1 : V),i⟩ₖ ∈ (2 : V) ×ˢ (I ∪ J) :=
        kpair_mem_iff.mpr ⟨by simp,subset_union_right I J i hi⟩
      simpa [T] using h _ hj t ht (by simpa [T] using ex)

private def prefixWords : ℕ → List (List Bool)
  | 0 => [[]]
  | d+1 => [] :: (prefixWords d).map (false :: ·) ++ (prefixWords d).map (true :: ·)

private theorem mem_prefixWords (bs : List Bool) (d : ℕ) (h : bs.length ≤ d) : bs ∈ prefixWords d := by
  induction d generalizing bs with
  | zero => cases bs <;> simp_all [prefixWords]
  | succ d ih =>
    cases bs with
    | nil => simp [prefixWords]
    | cons b bs =>
      have hb := ih bs (by simpa using h)
      cases b <;> simp [prefixWords,hb]

private def prefixWitness (bs : List Bool) (X i t w : V) : Prop :=
  kpair.π₁ i = (0 : V) ↔ ConstructibleNativePrefixTruth bs X (kpair.π₂ (kpair.π₂ i))
    (internalSetIntrinsicPrepend w t) (kpair.π₁ (kpair.π₂ i))

private theorem prefixWitness_definable (bs : List Bool) (X : V) :
    ℒₛₑₜ-relation₃[V] (prefixWitness bs X) := by
  letI := ConstructibleNativePrefixTruth.definable (V := V) bs
  unfold prefixWitness
  definability

/-- One arbitrarily late stage simultaneously reflects *all* unbounded
prefixes of length at most d on all the given native bounded matrices
and free environments. Nothing bounds the internal depth of the matrix,
or fixes the native finite length of the stage tuple. -/
theorem exists_constructibleHierarchy_native_finite_prefix_reflection
    (d : ℕ) (X P Es : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ bs : List Bool, bs.length ≤ d →
      ∀ p ∈ P, ∀ ε ∈ Es, ∀ n v : V,
      IsInternalBoundedFormula X (internalSetPrefixArity bs n) p → ε ∈ constructibleHierarchy δ ^ X →
      IsInternalAssignment (constructibleHierarchy δ) n v →
      (InternalSetEval (constructibleHierarchy δ) X ε v (internalSetQuantifierPrefix bs p) ↔
        ConstructibleNativePrefixTruth bs X ε v p) := by
  let I := (2 : V) ×ˢ (P ×ˢ Es)
  let rs := (prefixWords d).map (fun bs ↦ prefixWitness bs X)
  obtain ⟨T,hT,J,hUnpack⟩ := packageWitnessTests I rs (by
    intro r hr
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hr
    exact prefixWitness_definable bs X)
  obtain ⟨δ,hδ,hβδ,_,hClose⟩ :=
    constructibleHierarchy_isContinuousTransitiveChain.exists_family_witness_closed_limit
      constructibleHierarchy.definable T hT J hβ (subset_refl _)
  let A := constructibleHierarchy δ
  have hFind (bs : List Bool) (hb : bs.length ≤ d) {p ε n v j : V}
      (hp : p ∈ P) (hε : ε ∈ Es) (hv : IsInternalAssignment A n v) (hj : j ∈ (2 : V))
      (ex : ∃ w : V, IsConstructible w ∧
        (j = 0 ↔ ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p)) :
      ∃ w ∈ A, j = 0 ↔ ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p := by
    have h := hUnpack A hClose _ (List.mem_map.mpr ⟨bs,mem_prefixWords bs d hb,rfl⟩)
    have hi : ⟨j,⟨p,ε⟩ₖ⟩ₖ ∈ I := kpair_mem_iff.mpr ⟨hj,kpair_mem_iff.mpr ⟨hp,hε⟩⟩
    obtain ⟨w,hw,_,hT⟩ := h _ hi _ hv.mem_internalFiniteAssignments (by
      simpa only [prefixWitness,kpair.π₁_kpair,kpair.π₂_kpair] using ex)
    exact ⟨w,hw,by simpa only [prefixWitness,kpair.π₁_kpair,kpair.π₂_kpair] using hT⟩
  refine ⟨δ,hδ,hβδ,?_⟩
  intro bs
  induction bs with
  | nil =>
    intro _ p _ ε _ n v hp hε hv
    exact (hp.boundedTruth_iff_eval (constructibleHierarchy_isTransitive hδ.1) hε hv).symm
  | cons b bs ih =>
    intro hb p hp ε he n v hm hε hv
    have hb' : bs.length ≤ d := by simp only [List.length_cons] at hb; omega
    have hmat := prefixFormula bs (ω_succ_closed hv.1) hm
    have hRow (w : V) (hw : w ∈ A) :
        InternalSetEval A X ε (assignmentPrepend A n w v) (internalSetQuantifierPrefix bs p) ↔
          ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p := by
      rw [internalSetIntrinsicPrepend_eq hv hw]
      exact ih hb' p hp ε he (succ n) _ hm hε (hv.prepend hw)
    cases b
    · change InternalSetEval A X ε v (internalSetAll _) ↔ ∀ w : V, IsConstructible w → _
      rw [internalSetEval_all hv hmat]
      constructor
      · intro h w hw
        by_contra hn
        obtain ⟨u,hu,hne⟩ := hFind bs hb' hp he hv (j := 1) (by simp)
          ⟨w,hw,iff_of_false one_ne_zero hn⟩
        exact one_ne_zero (hne.mpr ((hRow u hu).mp (h u hu)))
      · intro h w hw
        exact (hRow w hw).mpr (h w (isConstructible_of_mem_constructibleHierarchy hδ.1 hw))
    · change InternalSetEval A X ε v (internalSetExs _) ↔ ∃ w : V, IsConstructible w ∧ _
      rw [internalSetEval_exs hv hmat]
      constructor
      · rintro ⟨w,hw,h⟩
        exact ⟨w,isConstructible_of_mem_constructibleHierarchy hδ.1 hw,(hRow w hw).mp h⟩
      · rintro ⟨w,hw,h⟩
        obtain ⟨u,hu,hy⟩ := hFind bs hb' hp he hv (j := 0) (by simp)
          ⟨w,hw,iff_of_true rfl h⟩
        exact ⟨u,hu,(hRow u hu).mpr (hy.mp rfl)⟩

/-- In the ordinary pure language there is no need to name a set of
matrices or environments: use Vω for all native parameter-free codes. -/
theorem exists_constructibleHierarchy_reflects_all_native_finite_prefixes
    (d : ℕ) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ bs : List Bool, bs.length ≤ d → ∀ n v p : V,
      IsInternalAssignment (constructibleHierarchy δ) n v →
      IsInternalBoundedFormula (∅ : V) (internalSetPrefixArity bs n) p →
      (InternalSetEval (constructibleHierarchy δ) ∅ ∅ v (internalSetQuantifierPrefix bs p) ↔
        ConstructibleNativePrefixTruth bs ∅ ∅ v p) := by
  obtain ⟨δ,hδ,hβδ,h⟩ := exists_constructibleHierarchy_native_finite_prefix_reflection d
    (∅ : V) (cumulativeHierarchy (ω : V)) ({∅} : V) hβ
  refine ⟨δ,hδ,hβδ,fun bs hb n v p hv hp ↦ ?_⟩
  exact h bs hb p (hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    ∅ (by simp) n v hp (by simp [mem_function_iff]) hv

end LO.FirstOrder.SetTheory
