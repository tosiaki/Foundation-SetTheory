module

public import Foundation.FirstOrder.SetTheory.BoundedSetCodeExpr
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBounded
public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenaming
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

private theorem matrix_conj_membershipBounded {k : ℕ}
    (φ : Fin k → Semiformula ℒₛₑₜ ξ n) (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (Matrix.conj φ) := by
  induction k with
  | zero => exact .verum
  | succ k ih => exact .and (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem matrix_disj_membershipBounded {k : ℕ}
    (φ : Fin k → Semiformula ℒₛₑₜ ξ n) (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (Matrix.disj φ) := by
  induction k with
  | zero => exact .falsum
  | succ k ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

/-- Exact finite-set literals assembled from formula-named external code
expressions. Repetition is harmless and the empty vector forces the empty
set. No internal graph for an arbitrary external map is introduced. -/
def boundedSetCodeExprFiniteSetGraph {k : ℕ} (a : Fin k → SetCodeExpr)
    (z : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (Matrix.disj fun i ↦ boundedSetCodeExprGraph (a i) #0) ⋏
    Matrix.conj fun i ↦ membershipBex z (boundedSetCodeExprGraph (a i) #0)

theorem boundedSetCodeExprFiniteSetGraph_membershipBounded {k : ℕ}
    (a : Fin k → SetCodeExpr) (z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSetCodeExprFiniteSetGraph a z) :=
  .and (.ball z (matrix_disj_membershipBounded _ (fun i ↦ boundedSetCodeExprGraph_membershipBounded (a i) #0)))
    (matrix_conj_membershipBounded _ (fun i ↦ .bex z (boundedSetCodeExprGraph_membershipBounded (a i) #0)))

/-- Each finite renaming row is a finite code expression, even though the
set of all rows need not itself have the restricted SetCodeExpr shape. -/
def internalSetClosedBoundRenamingEntryExpr {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) : SetCodeExpr :=
  .pair (.nat i.val) (.pair (.nat 0) (.nat (σ i).val))

/-- A bounded literal check for the unchanged finite renaming graph. -/
def boundedInternalSetClosedBoundRenamingMapGraph {k m : ℕ} (σ : Fin k → Fin m)
    (b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedSetCodeExprFiniteSetGraph (internalSetClosedBoundRenamingEntryExpr σ) b

theorem boundedInternalSetClosedBoundRenamingMapGraph_membershipBounded {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetClosedBoundRenamingMapGraph σ b) :=
  boundedSetCodeExprFiniteSetGraph_membershipBounded _ _

/-- The full sparse-substitution matrix with its eight auxiliaries in
one supplied common container. Arguments y,s,p,k,C. -/
def boundedInternalSetSubstContainerWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
      (boundedInternalSetSubstWitness.subst ![#8,#9,#10,#11,#7,#6,#5,#4,#3,#2,#1,#0]))))))))

theorem boundedInternalSetSubstContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstContainerWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    (boundedInternalSetSubstWitness_membershipBounded.subst _))))))))

/-- Common-container closed renaming, with argument order y,p,C. The
fourteen bounded auxiliaries name the fixed seed and the eight actual
sparse-substitution witnesses. No old unbounded graph call occurs here. -/
def boundedInternalSetClosedBoundRenameWitness {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7
      (boundedSetCodeExprGraph .empty #4 ⋏
        boundedSetCodeExprGraph (.nat m) #2 ⋏
        boundedInternalSetClosedBoundRenamingMapGraph σ #3 ⋏
        boundedKPairGraph #0 #3 #4 ⋏ boundedKPairGraph #1 #2 #0 ⋏
        boundedKPairGraph #5 #4 #1 ⋏
        boundedInternalSetSubstContainerWitness.subst ![#6,#5,#7,#4,#8]))))))

theorem boundedInternalSetClosedBoundRenameWitness_membershipBounded {n m : ℕ}
    (σ : Fin n → Fin m) : IsMembershipBounded (boundedInternalSetClosedBoundRenameWitness σ) :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedSetCodeExprGraph_membershipBounded _ _)
          (.and (boundedInternalSetClosedBoundRenamingMapGraph_membershipBounded σ _)
            (.and (boundedKPairGraph_membershipBounded _ _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (boundedInternalSetSubstContainerWitness_membershipBounded.subst _))))))))))))

/-- Only the common container is unrestricted. The graph is guarded by
the HF domain certified inside the literal bounded substitution matrix. -/
def internalSetClosedBoundRenameCertificateGraph {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (boundedInternalSetClosedBoundRenameWitness σ).subst ![#1,#2,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_matrix_conj {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (Matrix.conj φ) ↔ ∀ i, Semiformula.Evalm V e ε (φ i) :=
  iff_of_eq (Matrix.conj_hom_prop (Semiformula.Evalm V e ε) φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_matrix_disj {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (Matrix.disj φ) ↔ ∃ i, Semiformula.Evalm V e ε (φ i) :=
  iff_of_eq (Matrix.disj_hom_prop (Semiformula.Evalm V e ε) φ)

theorem eval_boundedSetCodeExprFiniteSetGraph_iff {k : ℕ} (a : Fin k → SetCodeExpr)
    (z : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSetCodeExprFiniteSetGraph a z) ↔
      z.valm V e ε = quoteInternalFiniteSet (fun i ↦ (a i).value (V := V)) Finset.univ := by
  have hEval : Semiformula.Evalm V e ε (boundedSetCodeExprFiniteSetGraph a z) ↔
      (∀ x ∈ z.valm V e ε, ∃ i, x = (a i).value (V := V)) ∧
        ∀ i, ∃ x ∈ z.valm V e ε, x = (a i).value (V := V) := by
    simp only [boundedSetCodeExprFiniteSetGraph,LogicalConnective.HomClass.map_and,eval_membershipBall,
      eval_membershipBex,eval_matrix_conj,eval_matrix_disj,eval_boundedSetCodeExprGraph_iff,
      Semiterm.val_bvar,Matrix.cons_val_zero]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hRows,hAll⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := hRows x hx
      exact mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
    · intro hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      obtain ⟨y,hy,hyx⟩ := hAll i
      exact hyx ▸ hy
  · intro hEq
    rw [hEq]
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨i,_hi,he⟩ := mem_quoteInternalFiniteSet.mp hx
      exact ⟨i,he⟩
    · intro i
      exact ⟨(a i).value,mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩,rfl⟩

theorem internalSetClosedBoundRenamingMap_eq_finiteLiteral {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedBoundRenamingMap σ : V) =
      quoteInternalFiniteSet (fun i ↦ (internalSetClosedBoundRenamingEntryExpr σ i).value (V := V))
        Finset.univ := by
  have hb := internalSetClosedBoundRenamingMap_mem_function (V := V) σ
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨j,hj,t,_ht,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hb x hx)
    obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin n j).mp hj
    have hValue : t = internalSetBvar ((σ i).val : V) :=
      (value_eq_of_kpair_mem hb hx).symm.trans (internalSetClosedBoundRenamingMap_value σ i)
    apply mem_quoteInternalFiniteSet.mpr
    refine ⟨i,Finset.mem_univ i,?_⟩
    simp [internalSetClosedBoundRenamingEntryExpr,SetCodeExpr.value,internalSetBvar,hValue]
  · intro hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    have hi : ((i : ℕ) : V) ∈ (n : V) :=
      (mem_natCast_iff_exists_fin n _).mpr ⟨i,rfl⟩
    obtain ⟨t,_ht,hit⟩ := exists_of_mem_function hb ((i : ℕ) : V) hi
    have hValue : t = internalSetBvar ((σ i).val : V) :=
      (value_eq_of_kpair_mem hb hit).symm.trans (internalSetClosedBoundRenamingMap_value σ i)
    simpa [internalSetClosedBoundRenamingEntryExpr,SetCodeExpr.value,internalSetBvar,hValue] using hit

theorem eval_boundedInternalSetClosedBoundRenamingMapGraph_iff {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetClosedBoundRenamingMapGraph σ b) ↔
      b.valm V e ε = internalSetClosedBoundRenamingMap σ := by
  rw [boundedInternalSetClosedBoundRenamingMapGraph,eval_boundedSetCodeExprFiniteSetGraph_iff,
    ← internalSetClosedBoundRenamingMap_eq_finiteLiteral σ]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetSubstContainerWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstContainerWitness ↔
      ∃ h ∈ e 4, ∃ A ∈ e 4, ∃ B ∈ e 4, ∃ U ∈ e 4,
        ∃ c ∈ e 4, ∃ D ∈ e 4, ∃ E ∈ e 4, ∃ g ∈ e 4,
          V ⊧/![e 0,e 1,e 2,e 3,h,A,B,U,c,D,E,g] boundedInternalSetSubstWitness := by
  simp [-Defined.eval_iff,boundedInternalSetSubstContainerWitness,Matrix.constant_eq_singleton]

theorem eval_boundedInternalSetClosedBoundRenameWitness_iff {n m : ℕ}
    (σ : Fin n → Fin m) (y p C : V) :
    V ⊧/![y,p,C] (boundedInternalSetClosedBoundRenameWitness σ) ↔
      ∃ s ∈ C, ∃ z ∈ C, ∃ b ∈ C, ∃ M ∈ C, ∃ t ∈ C, ∃ u ∈ C,
        ∃ h ∈ C, ∃ A ∈ C, ∃ B ∈ C, ∃ U ∈ C, ∃ c ∈ C, ∃ D ∈ C, ∃ E ∈ C, ∃ g ∈ C,
          z = ∅ ∧ M = (m : V) ∧ b = internalSetClosedBoundRenamingMap σ ∧
            u = ⟨b,z⟩ₖ ∧ t = ⟨M,u⟩ₖ ∧ s = ⟨z,t⟩ₖ ∧
              V ⊧/![y,s,p,z,h,A,B,U,c,D,E,g] boundedInternalSetSubstWitness := by
  have hSeed : V ⊧/![y,p,C] (boundedInternalSetClosedBoundRenameWitness σ) ↔
      ∃ s ∈ C, ∃ z ∈ C, ∃ b ∈ C, ∃ M ∈ C, ∃ t ∈ C, ∃ u ∈ C,
        z = ∅ ∧ M = (m : V) ∧ b = internalSetClosedBoundRenamingMap σ ∧
          u = ⟨b,z⟩ₖ ∧ t = ⟨M,u⟩ₖ ∧ s = ⟨z,t⟩ₖ ∧
            V ⊧/![y,s,p,z,C] boundedInternalSetSubstContainerWitness := by
    simp [-Defined.eval_iff,boundedInternalSetClosedBoundRenameWitness,eval_boundedSetCodeExprGraph_iff,
      eval_boundedInternalSetClosedBoundRenamingMapGraph_iff,eval_boundedKPairGraph_iff,
      SetCodeExpr.value,Matrix.constant_eq_singleton]
  rw [hSeed]
  constructor
  · rintro ⟨s,hs,z,hz,b,hb,M,hM,t,ht,u,hu,hz0,hM0,hb0,hu0,ht0,hs0,hContainer⟩
    obtain ⟨h,hh,A,hA,B,hB,U,hU,c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
      (eval_boundedInternalSetSubstContainerWitness_iff _).mp hContainer
    exact ⟨s,hs,z,hz,b,hb,M,hM,t,ht,u,hu,h,hh,A,hA,B,hB,U,hU,c,hc,D,hD,E,hE,g,hg,
      hz0,hM0,hb0,hu0,ht0,hs0,hSubst⟩
  · rintro ⟨s,hs,z,hz,b,hb,M,hM,t,ht,u,hu,h,hh,A,hA,B,hB,U,hU,c,hc,D,hD,E,hE,g,hg,
      hz0,hM0,hb0,hu0,ht0,hs0,hSubst⟩
    exact ⟨s,hs,z,hz,b,hb,M,hM,t,ht,u,hu,hz0,hM0,hb0,hu0,ht0,hs0,
      (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
        ⟨h,hh,A,hA,B,hB,U,hU,c,hc,D,hD,E,hE,g,hg,hSubst⟩⟩

theorem boundedInternalSetClosedBoundRenameWitness_mono_support {n m : ℕ}
    (σ : Fin n → Fin m) {y p C D : V} (hCD : C ⊆ D)
    (hAccept : V ⊧/![y,p,C] (boundedInternalSetClosedBoundRenameWitness σ)) :
    V ⊧/![y,p,D] (boundedInternalSetClosedBoundRenameWitness σ) := by
  obtain ⟨s,hs,z,hz,b,hb,M,hM,t,ht,u,hu,h,hh,A,hA,B,hB,U,hU,c,hc,E,hE,F,hF,g,hg,hBody⟩ :=
    (eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mp hAccept
  exact (eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mpr
    ⟨s,hCD _ hs,z,hCD _ hz,b,hCD _ hb,M,hCD _ hM,t,hCD _ ht,u,hCD _ hu,
      h,hCD _ hh,A,hCD _ hA,B,hCD _ hB,U,hCD _ hU,c,hCD _ hc,E,hCD _ hE,F,hCD _ hF,g,hCD _ hg,hBody⟩

variable [V ⊧ₘ* 𝗭𝗙]

private noncomputable def closedRenameSeed {n m : ℕ} (σ : Fin n → Fin m) : V :=
  ⟨∅,⟨(m : V),⟨(internalSetClosedBoundRenamingMap σ : V),∅⟩ₖ⟩ₖ⟩ₖ

private theorem closedRenameSeed_hf {n m : ℕ} (σ : Fin n → Fin m) :
    closedRenameSeed (V := V) σ ∈ cumulativeHierarchy (ω : V) := by
  have hZero := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hM := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  have hN := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) n)
  have hMap : (internalSetClosedBoundRenamingMap σ : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
      (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hN
        (internalSetTerms_mem_cumulativeHierarchy_omega hZero hM))
      (subset_prod_of_mem_function (internalSetClosedBoundRenamingMap_mem_function σ))
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hZero
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hM
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hMap hZero))

theorem boundedInternalSetClosedBoundRenameWitness_sound {n m : ℕ} (σ : Fin n → Fin m)
    {y p C : V} (hAccept : V ⊧/![y,p,C] (boundedInternalSetClosedBoundRenameWitness σ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetClosedBoundRename σ p := by
  obtain ⟨s,_hs,z,_hz,b,_hb,M,_hM,t,_ht,u,_hu,h,_hh,A,_hA,B,_hB,U,_hU,
    c,_hc,D,_hD,E,_hE,g,_hg,hz,hM,hb,hu,ht,hs,hSubst⟩ :=
      (eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mp hAccept
  have hResult := boundedInternalSetSubstWitness_sound hSubst
  have hSeed : s = closedRenameSeed (V := V) σ := by
    simp only [closedRenameSeed,hs,ht,hu,hz,hM,hb]
  refine ⟨hResult.2.1,?_⟩
  simpa only [hSeed,hz,closedRenameSeed,internalSetClosedBoundRename,
    internalSetSubst,internalSetSubstAt,zero_def] using hResult.2.2.2

theorem internalSetClosedBoundRename_mem_cumulativeHierarchy_omega {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetClosedBoundRename σ p ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstPackedAt_mem_cumulativeHierarchy_omega (closedRenameSeed_hf σ) hp zero_mem_ω

theorem exists_hf_boundedInternalSetClosedBoundRenameWitness {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetClosedBoundRename σ p,p,C] (boundedInternalSetClosedBoundRenameWitness σ) := by
  let b : V := internalSetClosedBoundRenamingMap σ
  let u : V := ⟨b,∅⟩ₖ
  let t : V := ⟨(m : V),u⟩ₖ
  let s : V := ⟨∅,t⟩ₖ
  have hs : s ∈ cumulativeHierarchy (ω : V) := closedRenameSeed_hf σ
  obtain ⟨h,hh,A,hA,B,hB,U,hU,c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hp zero_mem_ω
  have hZero := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hM := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  have ht : t ∈ cumulativeHierarchy (ω : V) := by
    simpa only [s,kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hu : u ∈ cumulativeHierarchy (ω : V) := by
    simpa only [t,kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  have hb : b ∈ cumulativeHierarchy (ω : V) := by
    simpa only [u,kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hu
  let values : Fin 14 → V := ![s,∅,b,(m : V),t,u,h,A,B,U,c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hs,hZero,hb,hM,ht,hu,hh,hA,hB,hU,hc,hD,hE,hg,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 14) : values i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨C,hC,(eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mpr ?_⟩
  refine ⟨s,hMem 0,∅,hMem 1,b,hMem 2,(m : V),hMem 3,t,hMem 4,u,hMem 5,
    h,hMem 6,A,hMem 7,B,hMem 8,U,hMem 9,c,hMem 10,D,hMem 11,E,hMem 12,g,hMem 13,
    rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  simpa only [internalSetClosedBoundRename,internalSetSubst,internalSetSubstAt,zero_def,
    s,t,u,b] using hSubst

@[simp] theorem eval_internalSetClosedBoundRenameCertificateGraph_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetClosedBoundRenameCertificateGraph σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetClosedBoundRename σ (e 1) := by
  have hEval : V ⊧/e (internalSetClosedBoundRenameCertificateGraph σ) ↔
      ∃ C, V ⊧/![e 0,e 1,C] (boundedInternalSetClosedBoundRenameWitness σ) := by
    simp [internalSetClosedBoundRenameCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨C,hAccept⟩
    exact boundedInternalSetClosedBoundRenameWitness_sound σ hAccept
  · rintro ⟨hp,hy⟩
    obtain ⟨C,_hC,hAccept⟩ := exists_hf_boundedInternalSetClosedBoundRenameWitness σ hp
    exact ⟨C,hy.symm ▸ hAccept⟩

instance internalSetClosedBoundRenameCertificateGraph.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetClosedBoundRename σ p) via internalSetClosedBoundRenameCertificateGraph σ :=
  ⟨eval_internalSetClosedBoundRenameCertificateGraph_iff σ⟩

theorem eval_internalSetClosedBoundRenameCertificateGraph_iff_original {n m : ℕ}
    (σ : Fin n → Fin m) {y p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] (internalSetClosedBoundRenameCertificateGraph σ) ↔
      V ⊧/![y,p] (internalSetClosedBoundRename.dfn σ) := by
  simp [hp]

end LO.FirstOrder.SetTheory
