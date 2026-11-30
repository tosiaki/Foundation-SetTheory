module

public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchyOrdinals
public import Foundation.FirstOrder.SetTheory.ContinuousTransitiveFormulaReflection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Membership in the class union of all native ordinal stages of L.
This is an ambient first-order definable predicate, not a set of all stages. -/
def IsConstructible (x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ constructibleHierarchy α

instance IsConstructible.definable : ℒₛₑₜ-predicate[V] (IsConstructible (V := V)) :=
  ordinalChainUnion.definable constructibleHierarchy constructibleHierarchy.definable

def constructibleClass : Set V := {x | IsConstructible x}

/-- The induced membership structure on L. This is a subtype of the
ambient model, not an internal set purporting to contain every ordinal. -/
abbrev Constructible (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] := {x : V // IsConstructible x}

instance constructibleSetStructure : SetStructure (Constructible V) :=
  submodel (constructibleClass (V := V))

@[simp] theorem constructible_mem_iff {x y : Constructible V} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem constructibleHierarchy_isContinuousTransitiveChain :
    IsContinuousTransitiveChain (constructibleHierarchy : V → V) :=
  ⟨fun _ hα ↦ constructibleHierarchy_isTransitive hα,
    fun _ _ hα hβ h ↦ constructibleHierarchy_mono hα hβ h,
    fun _ hδ _ ↦ mem_constructibleHierarchy_limit hδ⟩

theorem isConstructible_of_mem_constructibleHierarchy {α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α) : IsConstructible x :=
  ⟨α,hα,hx⟩

theorem constructibleClass_isTransitive : IsTransitiveClass (IsConstructible (V := V)) :=
  constructibleHierarchy_isContinuousTransitiveChain.transitive_union

theorem IsConstructible.mem {x y : V} (hx : IsConstructible x) (hy : y ∈ x) :
    IsConstructible y := constructibleClass_isTransitive x hx y hy

theorem isConstructible_of_isOrdinal {α : V} (hα : IsOrdinal α) : IsConstructible α :=
  ⟨succ α,hα.succ,ordinal_mem_constructibleHierarchy_succ hα⟩

@[simp] theorem isConstructible_empty : IsConstructible (∅ : V) :=
  isConstructible_of_isOrdinal (by simpa only [zero_def] using (IsOrdinal.zero (V := V)))

instance constructibleNonempty : Nonempty (Constructible V) :=
  ⟨⟨∅,isConstructible_empty⟩⟩

theorem isConstructible_omega : IsConstructible (ω : V) :=
  isConstructible_of_isOrdinal inferInstance

theorem isConstructible_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    IsConstructible (constructibleHierarchy α) :=
  ⟨succ α,hα.succ,constructibleHierarchy_mem_succ hα⟩

/-- A set all of whose members are constructible has a common stage bound.
The conclusion is a subset assertion; the set X need not itself lie in L. -/
theorem exists_constructibleHierarchy_stage_of_subset {X : V}
    (hX : ∀ x ∈ X, IsConstructible x) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ constructibleHierarchy α :=
  constructibleHierarchy_isContinuousTransitiveChain.exists_stage_of_subset_union
    constructibleHierarchy.definable hX

/-- A fixed finite tuple of constructible parameters lies in a common stage.
This external finite induction does not choose an infinite family of witnesses. -/
theorem exists_constructibleHierarchy_stage_of_finite {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsConstructible (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ constructibleHierarchy α := by
  induction n with
  | zero => exact ⟨0,IsOrdinal.zero,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α,hα,hHead⟩ := he 0
    obtain ⟨β,hβ,hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hMax := ordinalMax_isOrdinal hα hβ
    refine ⟨ordinalMax α β,hMax,?_⟩
    intro i
    exact Fin.cases
      (constructibleHierarchy_mono hα hMax (subset_union_left α β) _ hHead)
      (fun j ↦ constructibleHierarchy_mono hβ hMax (subset_union_right α β) _ (hTail j)) i

theorem exists_constructibleHierarchy_stage_for_params {n : ℕ} (X : V)
    (hX : IsConstructible X) (e : Fin n → V) (he : ∀ i, IsConstructible (e i)) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleHierarchy α ∧
      ∀ i, e i ∈ constructibleHierarchy α := by
  obtain ⟨α,hα,h⟩ := exists_constructibleHierarchy_stage_of_finite (X :> e)
    (fun i ↦ Fin.cases hX he i)
  exact ⟨α,hα,h 0,fun i ↦ h i.succ⟩

/-- Reflection for any fixed finite external formula family, relative to L,
at arbitrarily late limit stages. It does not assert ambient-universe truth
for an arbitrary internal formula code. -/
theorem exists_constructibleHierarchy_reflecting_formula_family_limit
    (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsConstructible x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass IsConstructible (constructibleHierarchy δ) p.formula :=
  constructibleHierarchy_isContinuousTransitiveChain.exists_reflecting_formula_family_limit_of_subset_union
      constructibleHierarchy.definable ps X hβ hX

theorem exists_constructibleHierarchy_reflecting_formula_limit {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsConstructible x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ReflectsFormulaInClass IsConstructible (constructibleHierarchy δ) φ := by
  let p : FormulaReflectionRequest := ⟨n,φ⟩
  obtain ⟨δ,hδ,hβδ,hXδ,h⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit [p] X hβ hX
  exact ⟨δ,hδ,hβδ,hXδ,h p List.mem_cons_self⟩

private theorem class_term_val {W : Type*} [SetStructure W] (U : Set W)
    {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) (e : Fin n → U) :
    (Semiterm.valm U e Empty.elim t).val =
      Semiterm.valm W (Subtype.val ∘ e) Empty.elim t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

private theorem class_rel_val {W : Type*} [SetStructure W] (U : Set W)
    {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ Empty n)
    (e : Fin n → U) :
    Semiformula.Evalbm U e (.rel r v) ↔
      Semiformula.Evalbm W (Subtype.val ∘ e) (.rel r v) := by
  cases r with
  | eq =>
    change Semiterm.valm U e Empty.elim (v 0) = Semiterm.valm U e Empty.elim (v 1) ↔
      Semiterm.valm W (Subtype.val ∘ e) Empty.elim (v 0) =
        Semiterm.valm W (Subtype.val ∘ e) Empty.elim (v 1)
    rw [← class_term_val U (v 0) e,← class_term_val U (v 1) e]
    exact Subtype.val_injective.eq_iff.symm
  | mem =>
    change (Semiterm.valm U e Empty.elim (v 0)).val ∈
      (Semiterm.valm U e Empty.elim (v 1)).val ↔
        Semiterm.valm W (Subtype.val ∘ e) Empty.elim (v 0) ∈
          Semiterm.valm W (Subtype.val ∘ e) Empty.elim (v 1)
    rw [← class_term_val U (v 0) e,← class_term_val U (v 1) e]

/-- For any class, evaluation in its induced membership subtype agrees
with fixed-formula class relativization. No axioms, definability of the
class, or nonemptiness assumption are needed for this semantic bridge. -/
theorem evalInClass_iff_submodel {W : Type*} [SetStructure W] (U : Set W)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (e : Fin n → U) :
    (U ⊧/e φ) ↔ evalInClass U (Subtype.val ∘ e) φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v => exact class_rel_val U r v e
  | nrel r v => exact not_congr (class_rel_val U r v e)
  | and φ ψ ihφ ihψ =>
    simpa only [evalInClass,LogicalConnective.HomClass.map_and] using
      and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ =>
    simpa only [evalInClass,LogicalConnective.HomClass.map_or] using
      or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    change (∀ x : U, U ⊧/(x :> e) φ) ↔
      ∀ x : W, U x → evalInClass U (x :> (Subtype.val ∘ e)) φ
    constructor
    · intro h x hx
      simpa only [Matrix.comp_vecCons''] using (ih (⟨x,hx⟩ :> e)).mp (h ⟨x,hx⟩)
    · intro h x
      apply (ih (x :> e)).mpr
      simpa only [Matrix.comp_vecCons''] using h x.val x.property
  | exs φ ih =>
    change (∃ x : U, U ⊧/(x :> e) φ) ↔
      ∃ x : W, U x ∧ evalInClass U (x :> (Subtype.val ∘ e)) φ
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x.val,x.property,by
        simpa only [Matrix.comp_vecCons''] using (ih (x :> e)).mp hx⟩
    · rintro ⟨x,hx,hφ⟩
      exact ⟨⟨x,hx⟩,(ih (⟨x,hx⟩ :> e)).mpr (by
        simpa only [Matrix.comp_vecCons''] using hφ)⟩

theorem constructible_eval_iff {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → Constructible V) :
    ((Constructible V) ⊧/e φ) ↔ evalInClass IsConstructible (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (constructibleClass (V := V)) φ e

theorem constructible_modelsSentence_iff (σ : Sentence ℒₛₑₜ) :
    ((Constructible V) ⊧ₘ σ) ↔ evalInClass (IsConstructible (V := V)) ![] σ := by
  simpa only [models_iff,Matrix.empty_eq,Empty.eq_elim] using
    constructible_eval_iff (V := V) σ ![]

end LO.FirstOrder.SetTheory
