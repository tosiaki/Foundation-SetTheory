module

public import Foundation.FirstOrder.SetTheory.InternalSetNameSupportBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxHFCertificates
public import Foundation.FirstOrder.SetTheory.LocalRecursionCertificates
public import Foundation.FirstOrder.SetTheory.BoundedHFAuxRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory

def boundedInternalSetCodeNameNaturalStep : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (membershipBex #5
    (boundedSUnionGraph #1 #3 ⋏ boundedValueGraph #0 #4 #1 ⋏
      boundedInternalSetSuccNameWitness.subst ![#2,#0,#6]))

theorem boundedInternalSetCodeNameNaturalStep_membershipBounded : IsMembershipBounded boundedInternalSetCodeNameNaturalStep :=
  .bex #3 (.bex #5 (.and (boundedSUnionGraph_membershipBounded _ _)
    (.and (boundedValueGraph_membershipBounded _ _ _)
      (boundedInternalSetSuccNameWitness_membershipBounded.subst _))))

def boundedInternalSetCodeNamePairStep : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (membershipBex #4 (membershipBex #6 (membershipBex #7
    (boundedPi1Graph #3 #5 ⋏ boundedPi2Graph #2 #5 ⋏
      boundedValueGraph #1 #6 #3 ⋏ boundedValueGraph #0 #6 #2 ⋏
        (boundedInternalSetBinaryNameWitness kpair.dfn).subst ![#4,#1,#0,#8]))))

theorem boundedInternalSetCodeNamePairStep_membershipBounded : IsMembershipBounded boundedInternalSetCodeNamePairStep :=
  .bex #3 (.bex #4 (.bex #6 (.bex #7
    (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _) (.and (boundedValueGraph_membershipBounded _ _ _)
        ((boundedInternalSetBinaryNameWitness_membershipBounded _).subst _))))))))

/-- Literal bounded verification of the unchanged raw compiler step.
Arguments y,p,f,A,C. Actual recursive children must lie in A. The common
container C bounds only the active read values and finite name auxiliaries,
not entire rank histories or their tables. -/
def boundedInternalSetCodeNameStepWitness : Semisentence ℒₛₑₜ 5 :=
  (boundedNumeralGraph 0 #1 ⋏ boundedInternalSetEmptyName.subst ![#0]) ⋎
    (∼boundedNumeralGraph 0 #1 ⋏ boundedNaturalGraph #1 ⋏ boundedInternalSetCodeNameNaturalStep) ⋎
    (∼boundedNumeralGraph 0 #1 ⋏ ∼boundedNaturalGraph #1 ⋏ boundedIsKPairGraph #1 ⋏
      boundedInternalSetCodeNamePairStep) ⋎
    (∼boundedNumeralGraph 0 #1 ⋏ ∼boundedNaturalGraph #1 ⋏ ∼boundedIsKPairGraph #1 ⋏
      boundedInternalSetEmptyName.subst ![#0])

theorem boundedInternalSetCodeNameStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetCodeNameStepWitness :=
  .or (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetEmptyName_membershipBounded.subst _))
    (.or (.and (boundedNumeralGraph_membershipBounded _ _).neg
        (.and (boundedNaturalGraph_membershipBounded _) boundedInternalSetCodeNameNaturalStep_membershipBounded))
      (.or (.and (boundedNumeralGraph_membershipBounded _ _).neg
          (.and (boundedNaturalGraph_membershipBounded _).neg
            (.and (boundedIsKPairGraph_membershipBounded _) boundedInternalSetCodeNamePairStep_membershipBounded)))
        (.and (boundedNumeralGraph_membershipBounded _ _).neg
          (.and (boundedNaturalGraph_membershipBounded _).neg
            (.and (boundedIsKPairGraph_membershipBounded _).neg
              (boundedInternalSetEmptyName_membershipBounded.subst _))))))

/-- The code-name compiler's literal bounded certificate, with arguments
y,p,U,A,B,f,c,D,E,g,C. U is decoder-certified HF; C holds finite local name
auxiliaries independently of the recursion's graph-value bound B. -/
def boundedInternalSetCodeNameWitness : Semisentence ℒₛₑₜ 11 :=
  boundedHFAuxRecursionWitness boundedInternalSetCodeNameStepWitness

theorem boundedInternalSetCodeNameWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetCodeNameWitness :=
  boundedHFAuxRecursionWitness_membershipBounded boundedInternalSetCodeNameStepWitness_membershipBounded

/-- A guarded existential graph for the unchanged native compiler.
Only its checking matrix, not the nine leading existential quantifiers,
is declared membership-bounded. -/
def internalSetCodeNameCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  hfAuxRecursionCertificateGraph boundedInternalSetCodeNameStepWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Exactly the history reads of the total code-name step. The pair
clause is intrinsically disjoint from the natural-number clause. -/
def internalSetCodeNameChild (q p : V) : Prop :=
  (p ≠ ∅ ∧ p ∈ (ω : V) ∧ q = ⋃ˢ p) ∨
    (IsKPair p ∧ (q = kpair.π₁ p ∨ q = kpair.π₂ p))

instance internalSetCodeNameChild.definable : ℒₛₑₜ-relation[V] (internalSetCodeNameChild : V → V → Prop) := by
  unfold internalSetCodeNameChild
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem pair_not_natural {p : V} (hp : IsKPair p) : p ∉ (ω : V) :=
  fun hn ↦ hp.not_isOrdinal (IsOrdinal.nat hn)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetCodeNameChild_natural_iff {q p : V} (h0 : p ≠ ∅) (hn : p ∈ (ω : V)) :
    internalSetCodeNameChild q p ↔ q = ⋃ˢ p := by
  constructor
  · rintro (⟨_,_,h⟩ | ⟨hp,_⟩)
    · exact h
    · exact (pair_not_natural hp hn).elim
  · exact fun h ↦ .inl ⟨h0,hn,h⟩

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem internalSetCodeNameChild_kpair_iff {q a b : V} :
    internalSetCodeNameChild q ⟨a,b⟩ₖ ↔ q = a ∨ q = b := by
  simp only [internalSetCodeNameChild,isKPair_kpair,kpair.π₁_kpair,kpair.π₂_kpair,
    pair_not_natural (isKPair_kpair a b),and_false,false_and,false_or,true_and]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetCodeNameChild_empty (q : V) : ¬ internalSetCodeNameChild q (∅ : V) := by
  rintro (⟨h0,_⟩ | ⟨hp,_⟩)
  · exact h0 rfl
  · exact hp.ne_empty rfl

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem natural_predecessor_mem {p : V} (hn : p ∈ (ω : V)) (h0 : p ≠ ∅) : ⋃ˢ p ∈ p := by
  have hAll : ∀ p ∈ (ω : V), p ≠ ∅ → ⋃ˢ p ∈ p := by
    apply naturalNumber_induction (P := fun p ↦ p ≠ ∅ → ⋃ˢ p ∈ p) (by definability)
    · intro hp
      exact (hp rfl).elim
    · intro i hi _ih _h0
      simpa only [(IsOrdinal.nat hi).toIsTransitive.sUnion_succ] using mem_succ_self i
  exact hAll p hn h0

theorem internalSetCodeNameChild_rank_lt {q p : V} (h : internalSetCodeNameChild q p) :
    rank q ∈ rank p := by
  rcases h with ⟨h0,hn,rfl⟩ | ⟨hp,hq⟩
  · exact rank_lt_of_mem (natural_predecessor_mem hn h0)
  · obtain ⟨a,b,rfl⟩ := hp
    rcases hq with hq | hq
    · simp only [kpair.π₁_kpair] at hq
      rw [hq]
      exact rank_lt_kpair_left a b
    · simp only [kpair.π₂_kpair] at hq
      rw [hq]
      exact rank_lt_kpair_right a b

/-- Locality holds for arbitrary raw histories. Functionhood is supplied
only when a separate graph certificate needs it. -/
theorem internalSetCodeNameStep_local {p f g : V}
    (hAgree : ∀ q, internalSetCodeNameChild q p → f ‘ q = g ‘ q) :
    internalSetCodeNameStep p f = internalSetCodeNameStep p g := by
  classical
  unfold internalSetCodeNameStep
  split_ifs with h0 hn hp
  · rfl
  · rw [hAgree _ (.inl ⟨h0,hn,rfl⟩)]
  · rw [hAgree _ (.inr ⟨hp,.inl rfl⟩),hAgree _ (.inr ⟨hp,.inr rfl⟩)]
  · rfl

theorem internalSetCodeNameStep_isPredecessorLocal :
    IsPredecessorLocal internalSetCodeNameChild (internalSetCodeNameStep : V → V → V) := by
  intro p f g _hf _hg hAgree
  exact internalSetCodeNameStep_local hAgree

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_natural_step (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetCodeNameNaturalStep ↔
      ∃ q ∈ e 3, ∃ u ∈ e 4, q = ⋃ˢ (e 1) ∧ u = (e 2) ‘ q ∧
        V ⊧/![e 0,u,e 4] boundedInternalSetSuccNameWitness := by
  simp [-Defined.eval_iff,boundedInternalSetCodeNameNaturalStep,eval_boundedSUnionGraph_iff,
    eval_boundedValueGraph_iff,Matrix.constant_eq_singleton]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_pair_step (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetCodeNamePairStep ↔
      ∃ a ∈ e 3, ∃ b ∈ e 3, ∃ u ∈ e 4, ∃ v ∈ e 4,
        a = kpair.π₁ (e 1) ∧ b = kpair.π₂ (e 1) ∧
          u = (e 2) ‘ a ∧ v = (e 2) ‘ b ∧
            V ⊧/![e 0,u,v,e 4] (boundedInternalSetBinaryNameWitness kpair.dfn) := by
  simp [-Defined.eval_iff,boundedInternalSetCodeNamePairStep,eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff,eval_boundedValueGraph_iff,Matrix.constant_eq_singleton]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetCodeNameStepWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetCodeNameStepWitness ↔
      (e 1 = ∅ ∧ e 0 = internalSetEmptyName) ∨
      (e 1 ≠ ∅ ∧ e 1 ∈ (ω : V) ∧ ∃ q ∈ e 3, ∃ u ∈ e 4,
        q = ⋃ˢ (e 1) ∧ u = (e 2) ‘ q ∧
          V ⊧/![e 0,u,e 4] boundedInternalSetSuccNameWitness) ∨
      (e 1 ≠ ∅ ∧ e 1 ∉ (ω : V) ∧ IsKPair (e 1) ∧
        ∃ a ∈ e 3, ∃ b ∈ e 3, ∃ u ∈ e 4, ∃ v ∈ e 4,
          a = kpair.π₁ (e 1) ∧ b = kpair.π₂ (e 1) ∧ u = (e 2) ‘ a ∧ v = (e 2) ‘ b ∧
            V ⊧/![e 0,u,v,e 4] (boundedInternalSetBinaryNameWitness kpair.dfn)) ∨
      (e 1 ≠ ∅ ∧ e 1 ∉ (ω : V) ∧ ¬ IsKPair (e 1) ∧ e 0 = internalSetEmptyName) := by
  simp [-Defined.eval_iff,boundedInternalSetCodeNameStepWitness,eval_boundedNumeralGraph_iff,
    eval_boundedNaturalGraph_iff,eval_boundedIsKPairGraph_iff,eval_boundedInternalSetEmptyName_iff,
    eval_natural_step,eval_pair_step,zero_def,Matrix.constant_eq_singleton]

theorem boundedInternalSetCodeNameStepWitness_mono_support {y p f A C W : V}
    (hCW : C ⊆ W) (hAccept : V ⊧/![y,p,f,A,C] boundedInternalSetCodeNameStepWitness) :
    V ⊧/![y,p,f,A,W] boundedInternalSetCodeNameStepWitness := by
  have hBranches := (eval_boundedInternalSetCodeNameStepWitness_iff _).mp hAccept
  dsimp only [Matrix.cons_val] at hBranches
  apply (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr
  dsimp only [Matrix.cons_val]
  rcases hBranches with h0 | hn | hp | hInvalid
  · exact .inl h0
  · obtain ⟨h0,hn,q,hq,u,hu,hqEq,huEq,hName⟩ := hn
    exact .inr (.inl ⟨h0,hn,q,hq,u,hCW _ hu,hqEq,huEq,
      boundedInternalSetSuccNameWitness_mono_support hCW hName⟩)
  · obtain ⟨h0,hn,hp,a,ha,b,hb,u,hu,v,hv,haEq,hbEq,huEq,hvEq,hName⟩ := hp
    exact .inr (.inr (.inl ⟨h0,hn,hp,a,ha,b,hb,u,hCW _ hu,v,hCW _ hv,
      haEq,hbEq,huEq,hvEq,boundedInternalSetBinaryNameWitness_mono_support hCW hName⟩))
  · exact .inr (.inr (.inr hInvalid))

/-- Acceptance verifies the unchanged total step and every actual child
obligation, even when the supplied history is malformed or infinite. -/
theorem boundedInternalSetCodeNameStepWitness_sound {y p f A C : V}
    (hAccept : V ⊧/![y,p,f,A,C] boundedInternalSetCodeNameStepWitness) :
    y = internalSetCodeNameStep p f ∧ ∀ q, internalSetCodeNameChild q p → q ∈ A := by
  have hBranches := (eval_boundedInternalSetCodeNameStepWitness_iff _).mp hAccept
  dsimp only [Matrix.cons_val] at hBranches
  rcases hBranches with h0 | hn | hp | hInvalid
  · obtain ⟨rfl,hy⟩ := h0
    exact ⟨by simpa only [internalSetCodeNameStep,ite_true] using hy,
      fun q hq ↦ (internalSetCodeNameChild_empty q hq).elim⟩
  · obtain ⟨h0,hn,q,hq,u,_hu,hqEq,huEq,hName⟩ := hn
    have hy := (boundedInternalSetSuccNameWitness_sound hName).2
    refine ⟨?_,?_⟩
    · simpa only [internalSetCodeNameStep,h0,ite_false,hn,ite_true,huEq,hqEq] using hy
    · intro r hRead
      have hr := (internalSetCodeNameChild_natural_iff h0 hn).mp hRead
      simpa only [hr,hqEq] using hq
  · obtain ⟨h0,hn,hp,a,ha,b,hb,u,_hu,v,_hv,haEq,hbEq,huEq,hvEq,hName⟩ := hp
    have hy := (boundedInternalSetBinaryNameWitness_sound hName).2.2
    change y = internalSetPairName u v at hy
    refine ⟨?_,?_⟩
    · simpa only [internalSetCodeNameStep,h0,hn,hp,ite_false,ite_true,huEq,hvEq,haEq,hbEq] using hy
    · intro q hRead
      rcases hRead with ⟨_,hNat,_⟩ | ⟨_hp,hq⟩
      · exact (hn hNat).elim
      · rcases hq with hq | hq
        · simpa only [hq,haEq] using ha
        · simpa only [hq,hbEq] using hb
  · obtain ⟨h0,hn,hp,hy⟩ := hInvalid
    refine ⟨by simpa only [internalSetCodeNameStep,h0,hn,hp,ite_false] using hy,?_⟩
    intro q hRead
    rcases hRead with ⟨_,hNat,_⟩ | ⟨hPair,_⟩
    · exact (hn hNat).elim
    · exact (hp hPair).elim

/-- Finite local auxiliaries need only HF active read values; the history
may itself be infinite. Recursive child-domain closure is explicit. -/
theorem exists_hf_boundedInternalSetCodeNameStepWitness_of_reads {p f A : V}
    (hClosed : ∀ q, internalSetCodeNameChild q p → q ∈ A)
    (hValues : ∀ q, internalSetCodeNameChild q p → f ‘ q ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetCodeNameStep p f,p,f,A,C] boundedInternalSetCodeNameStepWitness := by
  classical
  by_cases h0 : p = ∅
  · refine ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inl ⟨h0,?_⟩)⟩
    simp only [internalSetCodeNameStep,h0,ite_true,Matrix.cons_val_zero]
  by_cases hn : p ∈ (ω : V)
  · have hRead : internalSetCodeNameChild (⋃ˢ p) p := .inl ⟨h0,hn,rfl⟩
    have hu := hValues _ hRead
    obtain ⟨E,hE,hName⟩ := exists_hf_boundedInternalSetSuccNameWitness hu
    let C := insert (f ‘ (⋃ˢ p)) E
    have hEC : E ⊆ C := by intro x hx; simp [C,hx]
    refine ⟨C,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hu hE,
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inr (.inl ?_))⟩
    refine ⟨h0,hn,⋃ˢ p,hClosed _ hRead,f ‘ (⋃ˢ p),by simp [C],rfl,rfl,?_⟩
    have hName' := boundedInternalSetSuccNameWitness_mono_support hEC hName
    simpa only [internalSetCodeNameStep,h0,hn,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hName'
  by_cases hp : IsKPair p
  · have hReadA : internalSetCodeNameChild (kpair.π₁ p) p := .inr ⟨hp,.inl rfl⟩
    have hReadB : internalSetCodeNameChild (kpair.π₂ p) p := .inr ⟨hp,.inr rfl⟩
    have hu := hValues _ hReadA
    have hv := hValues _ hReadB
    obtain ⟨E,hE,hName⟩ := exists_hf_boundedInternalSetBinaryNameWitness kpair.dfn hu hv
    let C := insert (f ‘ (kpair.π₁ p)) (insert (f ‘ (kpair.π₂ p)) E)
    have hEC : E ⊆ C := by intro x hx; simp [C,hx]
    refine ⟨C,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hu
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hv hE),
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inr (.inr (.inl ?_)))⟩
    refine ⟨h0,hn,hp,kpair.π₁ p,hClosed _ hReadA,kpair.π₂ p,hClosed _ hReadB,
      f ‘ (kpair.π₁ p),by simp [C],f ‘ (kpair.π₂ p),by simp [C],rfl,rfl,rfl,rfl,?_⟩
    have hName' := boundedInternalSetBinaryNameWitness_mono_support hEC hName
    change V ⊧/![internalSetPairName (f ‘ (kpair.π₁ p)) (f ‘ (kpair.π₂ p)),
      f ‘ (kpair.π₁ p),f ‘ (kpair.π₂ p),C] (boundedInternalSetBinaryNameWitness kpair.dfn) at hName'
    simpa only [internalSetCodeNameStep,h0,hn,hp,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hName'
  · refine ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inr (.inr (.inr ⟨h0,hn,hp,?_⟩)))⟩
    simp only [internalSetCodeNameStep,h0,hn,hp,ite_false,Matrix.cons_val_zero]

theorem exists_hf_boundedInternalSetCodeNameStepWitness {p f A : V}
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ q, internalSetCodeNameChild q p → q ∈ A) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetCodeNameStep p f,p,f,A,C] boundedInternalSetCodeNameStepWitness :=
  exists_hf_boundedInternalSetCodeNameStepWitness_of_reads hClosed
    (fun q _ ↦ IsOrdinal.ω.value_mem_cumulativeHierarchy hf q)

/-- No precondition on the purported witnesses is needed: accepted
literal certificates supply their own finite-support justification. -/
theorem boundedInternalSetCodeNameWitness_sound {y p U A B f c D E g C : V}
    (hAccept : V ⊧/![y,p,U,A,B,f,c,D,E,g,C] boundedInternalSetCodeNameWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetCodeName p :=
  boundedHFAuxRecursionWitness_sound boundedInternalSetCodeNameStepWitness
    internalSetCodeNameChild internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun _ _ _ hRead ↦ internalSetCodeNameChild_rank_lt hRead)
    internalSetCodeNameStep_isPredecessorLocal
    (fun _ _ _ _ _ hStep ↦ boundedInternalSetCodeNameStepWitness_sound hStep) hAccept

private theorem step_complete_on_local_graph (A B f p y : V)
    (hfHF : f ∈ cumulativeHierarchy (ω : V)) (hf : f ∈ B ^ A)
    (hGraph : IsLocalRecursionGraph internalSetCodeNameChild internalSetCodeNameStep f)
    (hp : p ∈ A) (_hy : y ∈ B) (hpy : ⟨p,y⟩ₖ ∈ f) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,p,f,A,C] boundedInternalSetCodeNameStepWitness := by
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  have hpDomain : p ∈ domain f := hDomain.symm ▸ hp
  have hClosed : ∀ q, internalSetCodeNameChild q p → q ∈ A :=
    fun q hRead ↦ hDomain ▸ hGraph.2.1 p hpDomain q hRead
  obtain ⟨C,hC,hAccept⟩ := exists_hf_boundedInternalSetCodeNameStepWitness hfHF hClosed
  have hy : y = internalSetCodeNameStep p f :=
    (value_eq_of_kpair_mem hf hpy).symm.trans
      (value_eq_of_kpair_mem hf (hGraph.2.2 p hpDomain))
  exact ⟨C,hC,hy.symm ▸ hAccept⟩

/-- Every raw HF input has nine actual HF certificate sets for its native
computation. Selection of local supports uses native finite definable
choice, not an externally enumerated trace or object-level choice. -/
theorem exists_hf_boundedInternalSetCodeNameWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            ∃ C ∈ cumulativeHierarchy (ω : V),
              V ⊧/![internalSetCodeName p,p,U,A,B,f,c,D,E,g,C] boundedInternalSetCodeNameWitness :=
  exists_hf_boundedHFAuxRecursionWitness boundedInternalSetCodeNameStepWitness
    internalSetCodeNameChild internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun _ _ _ hRead ↦ internalSetCodeNameChild_rank_lt hRead)
    internalSetCodeNameStep_isPredecessorLocal
    (fun p _ ↦ internalSetCodeName_mem_cumulativeHierarchy_omega p)
    (fun _ _ _ _ _ _ hCW hStep ↦ boundedInternalSetCodeNameStepWitness_mono_support hCW hStep)
    step_complete_on_local_graph hp

theorem internalSetCodeName_eq_iff_hf_bounded_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetCodeName p ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              ∃ C ∈ cumulativeHierarchy (ω : V),
                V ⊧/![y,p,U,A,B,f,c,D,E,g,C] boundedInternalSetCodeNameWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetCodeNameWitness hp
  · rintro ⟨U,_hU,A,_hA,B,_hB,f,_hf,c,_hc,D,_hD,E,_hE,g,_hg,C,_hC,hAccept⟩
    exact (boundedInternalSetCodeNameWitness_sound hAccept).2

@[simp] theorem eval_internalSetCodeNameCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetCodeNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetCodeName (e 1) := by
  rw [internalSetCodeNameCertificateGraph,eval_hfAuxRecursionCertificateGraph_iff]
  constructor
  · rintro ⟨U,A,B,f,c,D,E,g,C,hAccept⟩
    exact boundedInternalSetCodeNameWitness_sound hAccept
  · rintro ⟨hp,hy⟩
    obtain ⟨U,_hU,A,_hA,B,_hB,f,_hf,c,_hc,D,_hD,E,_hE,g,_hg,C,_hC,hAccept⟩ :=
      exists_hf_boundedInternalSetCodeNameWitness hp
    exact ⟨U,A,B,f,c,D,E,g,C,hy.symm ▸ hAccept⟩

instance internalSetCodeNameCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetCodeName p)
      via internalSetCodeNameCertificateGraph :=
  ⟨eval_internalSetCodeNameCertificateGraph_iff⟩

theorem eval_internalSetCodeNameCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetCodeNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ V ⊧/e internalSetCodeName.dfn := by
  simp

end LO.FirstOrder.SetTheory
