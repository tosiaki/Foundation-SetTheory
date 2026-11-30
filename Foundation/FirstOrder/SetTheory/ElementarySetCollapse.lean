module

public import Foundation.FirstOrder.SetTheory.InternalSetSmallReflection
public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSemantics
public import Foundation.FirstOrder.SetTheory.NativeFiniteTupleGraphs
public import Foundation.FirstOrder.SetTheory.MostowskiCollapse

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native elementarity entails elementarity for every fixed external
formula and actual finite parameter tuple. The tuple is the same set
graph on both carriers; no external enumeration of native codes is used. -/
theorem IsInternalSetElementarySubset.evalInSet_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → V) (he : ∀ i, e i ∈ X) :
    evalInSet X e Empty.elim φ ↔ evalInSet A e Empty.elim φ := by
  have heA : ∀ i, e i ∈ A := fun i ↦ hX.1 _ (he i)
  have hTuple : quoteInternalAssignment X e = quoteInternalAssignment A e :=
    (quoteNativeTuple_eq_quoteInternalAssignment e he).symm.trans
      (quoteNativeTuple_eq_quoteInternalAssignment e heA)
  have hNative := hX.2 (n : V) (SetSyntaxQuotation.quoteSetSemisentence φ)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    (quoteInternalAssignment X e) (quoteInternalAssignment_valid e he)
  exact (internalSetEval_quoteSetSemisentence_iff X φ e he).symm.trans
    (hNative.trans (by
      rw [hTuple]
      exact internalSetEval_quoteSetSemisentence_iff A φ e heA))

/-- An elementary subset of a transitive set is extensional for its
induced membership relation, even though it need not be transitive. -/
theorem IsInternalSetElementarySubset.isExtensional {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) :
    IsExtensionalClass (fun x : V ↦ x ∈ X) := by
  intro x hx y hy hEq
  let φ : Semisentence ℒₛₑₜ 2 := ∀⁰
    ((.rel Language.Set.Rel.mem ![#0,#1]) ⭤ (.rel Language.Set.Rel.mem ![#0,#2]))
  have hTest (B : V) : evalInSet B ![x,y] Empty.elim φ ↔
      ∀ z ∈ B, (z ∈ x ↔ z ∈ y) := by
    simp [φ, Semiformula.iff_eq, evalInSet_all_iff, evalInSet_and_iff, evalInSet_or_iff,
      evalInSet_rel_iff, evalInSet_nrel_iff, Semiformula.eval_rel,
      Semiformula.eval_nrel, standardStructure, ← imp_iff_not_or,
      ← iff_iff_implies_and_implies]
  have hEqA : ∀ z ∈ A, (z ∈ x ↔ z ∈ y) := (hTest A).mp
    ((hX.evalInSet_iff φ ![x,y] (by
      intro i
      exact Fin.cases hx (fun j ↦ Fin.cases hy (fun j ↦ Fin.elim0 j) j) i)).mp
        ((hTest X).mpr hEq))
  apply mem_ext
  intro z
  exact ⟨fun hz ↦ (hEqA z (hA.transitive x (hX.1 x hx) z hz)).mp hz,
    fun hz ↦ (hEqA z (hA.transitive y (hX.1 y hy) z hz)).mpr hz⟩

/-- The canonical membership collapse map of a set. It is defined even
without extensionality; that hypothesis is needed only for injectivity. -/
noncomputable def setMembershipCollapseMap (X : V) : V → V :=
  transitiveCollapse (fun x : V ↦ x ∈ X) (fun y x : V ↦ y ∈ x)
    (by definability) (by definability)
    (membership_isWellFoundedClassRelation (fun x : V ↦ x ∈ X) (by definability))

instance setMembershipCollapseMap.definable (X : V) :
    ℒₛₑₜ-function₁[V] (setMembershipCollapseMap X) :=
  transitiveCollapse.definable _ _ _ _ _

/-- Replacement realizes the image of the membership collapse as an
actual set, not merely the definable image class. -/
noncomputable def setMembershipCollapse (X : V) : V :=
  range (classFunctionRestriction (setMembershipCollapseMap X)
    (setMembershipCollapseMap.definable X) X)

@[simp] theorem mem_setMembershipCollapse {X z : V} :
    z ∈ setMembershipCollapse X ↔ ∃ x ∈ X, setMembershipCollapseMap X x = z := by
  simp only [setMembershipCollapse, mem_range_iff, kpair_mem_classFunctionRestriction,
    eq_comm]

theorem setMembershipCollapse_isTransitive (X : V) :
    IsTransitive (setMembershipCollapse X) := by
  constructor
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := mem_setMembershipCollapse.mp hz
  obtain ⟨y, hy, _, he⟩ := (mem_transitiveCollapse _ _ _ _ _ hx).mp hw
  exact mem_setMembershipCollapse.mpr ⟨y, hy, he.symm⟩

/-- Set-sized Mostowski collapse with its canonical map. No choice is
needed, and the source need only be extensional, not transitive. -/
theorem setMembershipCollapse_isClassMembershipIso (X : V)
    (hExt : IsExtensionalClass (fun x : V ↦ x ∈ X)) :
    IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun z : V ↦ z ∈ setMembershipCollapse X) (setMembershipCollapseMap X) := by
  have hIso := transitiveCollapse_isClassMembershipIso
    (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y) (by definability) (by definability)
    (membership_isWellFoundedClassRelation (fun x : V ↦ x ∈ X) (by definability)) hExt
  refine ⟨?_, ?_, hIso.injective, hIso.mem_iff⟩
  · intro x hx
    exact mem_setMembershipCollapse.mpr ⟨x, hx, rfl⟩
  · intro z hz
    exact mem_setMembershipCollapse.mp hz

/-- In particular, a native elementary subset of any transitive set has
a canonical isomorphism onto an actual transitive set. Identifying that
set with an initial constructible stage is a separate condensation step. -/
theorem IsInternalSetElementarySubset.collapse_isClassMembershipIso {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) :
    IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun z : V ↦ z ∈ setMembershipCollapse X) (setMembershipCollapseMap X) :=
  setMembershipCollapse_isClassMembershipIso X (hX.isExtensional hA)

/-- On a transitive source the canonical collapse is already the identity. -/
theorem setMembershipCollapseMap_eq_self {X x : V} (hX : IsTransitive X) (hx : x ∈ X) :
    setMembershipCollapseMap X x = x :=
  transitiveCollapse_eq_self_on_transitive_subclass
    (fun z : V ↦ z ∈ X) (fun z : V ↦ z ∈ X) (by definability) (by definability)
    (fun a ha b hb ↦ hX.transitive a ha b hb) (fun _ hz ↦ hz) x hx

theorem setMembershipCollapse_eq_self {X : V} (hX : IsTransitive X) :
    setMembershipCollapse X = X := by
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapse]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [setMembershipCollapseMap_eq_self hX hx] at he
    exact he ▸ hx
  · intro hz
    exact ⟨z, hz, setMembershipCollapseMap_eq_self hX hz⟩

end LO.FirstOrder.SetTheory
