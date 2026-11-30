module

public import Foundation.FirstOrder.SetTheory.InternalSetFiniteTermMapCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

private theorem selection_conj_bounded {r : ℕ} (φ : Fin r → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.conj φ) := by
  induction r with
  | zero => exact .verum
  | succ r ih => exact .and (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem selection_disj_bounded {r : ℕ} (φ : Fin r → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction r with
  | zero => exact .falsum
  | succ r ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Fixed finite argument selection from total native lookup. The input
domain stays arbitrary native data; only the supplied output indices
are external finite syntax. No carrier filter changes malformed input. -/
noncomputable def internalSetArgumentSelectionMap {r : ℕ} (σ : Fin r → ℕ) (t : V) : V :=
  internalSetFiniteTupleMap (fun i ↦ t ‘ ((σ i : ℕ) : V))

theorem internalSetArgumentSelectionMap_mem_function {r : ℕ} (σ : Fin r → ℕ)
    {A k t : V} (ht : t ∈ A ^ k) (hσ : ∀ i, ((σ i : ℕ) : V) ∈ k) :
    internalSetArgumentSelectionMap σ t ∈ A ^ (r : V) :=
  (internalSetFiniteTupleMap_mem_function_iff A _).mpr
    (fun i ↦ range_subset_of_mem_function ht _ (value_mem_range ht (hσ i)))

theorem internalSetArgumentSelectionMap_value {r : ℕ} (σ : Fin r → ℕ)
    (t : V) (i : Fin r) :
    (internalSetArgumentSelectionMap σ t) ‘ ((i.val : ℕ) : V) = t ‘ ((σ i : ℕ) : V) := by
  let values := fun j : Fin r ↦ t ‘ ((σ j : ℕ) : V)
  let A := quoteInternalFiniteSet values Finset.univ
  have hA : ∀ j, values j ∈ A :=
    fun j ↦ mem_quoteInternalFiniteSet.mpr ⟨j,Finset.mem_univ j,rfl⟩
  rw [internalSetArgumentSelectionMap,
    internalSetFiniteTupleMap_eq_quoteInternalAssignment A _ hA]
  exact quoteInternalAssignment_value values hA i

theorem internalSetSubstitutionValues_argumentSelectionMap {r : ℕ} (σ : Fin r → ℕ)
    {M X n k ε v t : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hσ : ∀ i, ((σ i : ℕ) : V) ∈ k) (hε : ε ∈ M ^ X)
    (hv : IsInternalAssignment M n v) :
    internalSetSubstitutionValues M ε v (internalSetArgumentSelectionMap σ t) =
      internalSetArgumentSelectionMap σ (internalSetSubstitutionValues M ε v t) := by
  have hMap := internalSetArgumentSelectionMap_mem_function σ ht hσ
  have hValues := internalSetSubstitutionValues_mem_function ht hε hv
  have hOut := internalSetArgumentSelectionMap_mem_function σ hValues hσ
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hMap hε hv) hOut
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin r i).mp hi
  rw [internalSetSubstitutionValues_value hMap hε hv hi,
    internalSetArgumentSelectionMap_value,internalSetArgumentSelectionMap_value,
    internalSetSubstitutionValues_value ht hε hv (hσ j)]

/-- Intrinsic pair-component bounds expose the row's actual value.
Only the fixed source index j is bounded by the outer support. -/
def boundedInternalSetArgumentSelectionRow (i j : ℕ)
    (row t C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents row
    (boundedNumeralGraph i #0 ⋏ membershipBex (boundedLiftTerm 2 C)
      (boundedNumeralGraph j #0 ⋏ boundedValueGraph #2 (boundedLiftTerm 3 t) #0))

theorem boundedInternalSetArgumentSelectionRow_membershipBounded (i j : ℕ)
    (row t C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetArgumentSelectionRow i j row t C) :=
  boundedPairComponents_membershipBounded _ (.and (boundedNumeralGraph_membershipBounded _ _)
    (.bex _ (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedValueGraph_membershipBounded _ _ _))))

theorem eval_boundedInternalSetArgumentSelectionRow_iff (i j : ℕ)
    (row t C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetArgumentSelectionRow i j row t C) ↔
      row.valm V e ε = ⟨(i : V),(t.valm V e ε) ‘ (j : V)⟩ₖ ∧ (j : V) ∈ C.valm V e ε := by
  have hC (x y : V) : (boundedLiftTerm 2 C).valm V (x :> y :> e) ε = C.valm V e ε :=
    eval_boundedLiftTerm 2 ![x,y] e ε C
  have ht (a x y : V) : (boundedLiftTerm 3 t).valm V (a :> x :> y :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 3 ![a,x,y] e ε t
  simp only [boundedInternalSetArgumentSelectionRow,eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff,eval_membershipBex,eval_boundedValueGraph_iff,
    hC,ht,Semiterm.val_bvar,Matrix.cons_val]
  constructor
  · rintro ⟨x,y,hPair,rfl,a,ha,rfl,rfl⟩
    exact ⟨hPair,ha⟩
  · rintro ⟨hPair,hj⟩
    exact ⟨(i : V),(t.valm V e ε) ‘ (j : V),hPair,rfl,(j : V),hj,rfl,rfl⟩

/-- Exact fixed-finite selection graph. Both directions of membership
are checked. Arguments are output,input-map,outer-support; no entire
term carrier and no selected lookup values are required in the support. -/
def boundedInternalSetArgumentSelectionMapWitness {r : ℕ} (σ : Fin r → ℕ) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (Matrix.disj fun i : Fin r ↦
    boundedInternalSetArgumentSelectionRow i.val (σ i) #0 #2 #3) ⋏
  Matrix.conj fun i : Fin r ↦ membershipBex #0
    (boundedInternalSetArgumentSelectionRow i.val (σ i) #0 #2 #3)

theorem boundedInternalSetArgumentSelectionMapWitness_membershipBounded {r : ℕ}
    (σ : Fin r → ℕ) : IsMembershipBounded (boundedInternalSetArgumentSelectionMapWitness σ) :=
  .and (.ball #0 (selection_disj_bounded _ (fun _ ↦
    boundedInternalSetArgumentSelectionRow_membershipBounded _ _ _ _ _)))
    (selection_conj_bounded _ (fun _ ↦ .bex #0
      (boundedInternalSetArgumentSelectionRow_membershipBounded _ _ _ _ _)))

theorem eval_boundedInternalSetArgumentSelectionMapWitness_iff {r : ℕ}
    (σ : Fin r → ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetArgumentSelectionMapWitness σ) ↔
      e 0 = internalSetArgumentSelectionMap σ (e 1) ∧ ∀ i, ((σ i : ℕ) : V) ∈ e 2 := by
  have hRaw : V ⊧/e (boundedInternalSetArgumentSelectionMapWitness σ) ↔
      (∀ z ∈ e 0, ∃ i : Fin r,
        z = ⟨(i.val : V),(e 1) ‘ (σ i : V)⟩ₖ ∧ (σ i : V) ∈ e 2) ∧
      ∀ i : Fin r, ∃ z ∈ e 0,
        z = ⟨(i.val : V),(e 1) ‘ (σ i : V)⟩ₖ ∧ (σ i : V) ∈ e 2 := by
    simp [boundedInternalSetArgumentSelectionMapWitness,eval_boundedInternalSetArgumentSelectionRow_iff]
  rw [hRaw]
  constructor
  · rintro ⟨hRows,hAll⟩
    constructor
    · apply mem_ext_iff.mpr
      intro z
      change z ∈ e 0 ↔ z ∈ internalSetFiniteTupleMap (fun i : Fin r ↦ (e 1) ‘ (σ i : V))
      rw [mem_internalSetFiniteTupleMap]
      constructor
      · intro hz
        obtain ⟨i,hPair,_⟩ := hRows z hz
        exact ⟨i,hPair⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨z,hz,hPair,_⟩ := hAll i
        exact hPair ▸ hz
    · intro i
      obtain ⟨z,_,_,hi⟩ := hAll i
      exact hi
  · rintro ⟨hEq,hBounds⟩
    rw [hEq]
    constructor
    · intro z hz
      obtain ⟨i,rfl⟩ := mem_internalSetFiniteTupleMap.mp hz
      exact ⟨i,rfl,hBounds i⟩
    · intro i
      exact ⟨_,mem_internalSetFiniteTupleMap.mpr ⟨i,rfl⟩,rfl,hBounds i⟩

theorem boundedInternalSetArgumentSelectionMapWitness_sound {r : ℕ} (σ : Fin r → ℕ)
    {b t C : V} (h : V ⊧/![b,t,C] (boundedInternalSetArgumentSelectionMapWitness σ)) :
    b = internalSetArgumentSelectionMap σ t :=
  ((eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mp h).1

theorem boundedInternalSetArgumentSelectionMapWitness_mono_support {r : ℕ} (σ : Fin r → ℕ)
    {b t C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![b,t,C] (boundedInternalSetArgumentSelectionMapWitness σ)) :
    V ⊧/![b,t,D] (boundedInternalSetArgumentSelectionMapWitness σ) := by
  obtain ⟨hEq,hBounds⟩ := (eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mp h
  exact (eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mpr
    ⟨hEq,fun i ↦ hCD _ (hBounds i)⟩

/-- Constant finite support suffices for every raw input. SupportHF alone
does not bound outputHF; separate selected-entry bounds or raw inputHF can supply it. -/
theorem exists_boundedInternalSetArgumentSelectionMapWitness {r : ℕ}
    (σ : Fin r → ℕ) (t : V) :
    ∃ C, V ⊧/![internalSetArgumentSelectionMap σ t,t,C]
      (boundedInternalSetArgumentSelectionMapWitness σ) := by
  let C := quoteInternalFiniteSet (fun i : Fin r ↦ (σ i : V)) Finset.univ
  exact ⟨C,(eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mpr
    ⟨rfl,fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩⟩

/-- The exact supplied matrix, existentially closed over its support,
defines the raw function without selecting any semantic syntax. -/
def internalSetArgumentSelectionMap.dfn {r : ℕ} (σ : Fin r → ℕ) :
    Semisentence ℒₛₑₜ 2 :=
  Semiformula.exs ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#1,#2,#0])

theorem eval_internalSetArgumentSelectionMap_dfn_iff {r : ℕ} (σ : Fin r → ℕ)
    (e : Fin 2 → V) :
    V ⊧/e (internalSetArgumentSelectionMap.dfn σ) ↔
      e 0 = internalSetArgumentSelectionMap σ (e 1) := by
  have hEnv (C : V) :
      (fun i ↦ ((![#1,#2,#0] i : Semiterm ℒₛₑₜ Empty 3).valm V (C :> e) Empty.elim)) =
        ![e 0,e 1,C] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.cases rfl
      (fun z ↦ Fin.elim0 z) l) j) i
  have hSub (C : V) :
      V ⊧/(C :> e) ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#1,#2,#0]) ↔
        V ⊧/![e 0,e 1,C] (boundedInternalSetArgumentSelectionMapWitness σ) := by
    rw [Semiformula.eval_substs,hEnv]
  change (∃ C : V,
    V ⊧/(C :> e) ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#1,#2,#0])) ↔ _
  simp only [hSub]
  constructor
  · rintro ⟨C,h⟩
    exact boundedInternalSetArgumentSelectionMapWitness_sound σ h
  · intro hEq
    obtain ⟨C,h⟩ := exists_boundedInternalSetArgumentSelectionMapWitness σ (e 1)
    exact ⟨C,by simpa only [hEq] using h⟩

instance internalSetArgumentSelectionMap.defined {r : ℕ} (σ : Fin r → ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetArgumentSelectionMap σ) via (internalSetArgumentSelectionMap.dfn σ) :=
  ⟨fun e ↦ eval_internalSetArgumentSelectionMap_dfn_iff σ e⟩

instance internalSetArgumentSelectionMap.definable {r : ℕ} (σ : Fin r → ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetArgumentSelectionMap σ) :=
  (internalSetArgumentSelectionMap.defined σ).to_definable

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetArgumentSelectionMap_mem_cumulativeHierarchy_omega {r : ℕ}
    (σ : Fin r → ℕ) {t : V} (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetArgumentSelectionMap σ t ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega
    (fun i ↦ IsOrdinal.ω.value_mem_cumulativeHierarchy ht (σ i : V))

theorem exists_hf_boundedInternalSetArgumentSelectionMapWitness {r : ℕ}
    (σ : Fin r → ℕ) (t : V) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetArgumentSelectionMap σ t,t,C]
        (boundedInternalSetArgumentSelectionMapWitness σ) := by
  let values := fun i : Fin r ↦ (σ i : V)
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (σ i)))
  exact ⟨C,hC,(eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mpr
    ⟨rfl,fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩⟩

end LO.FirstOrder.SetTheory
