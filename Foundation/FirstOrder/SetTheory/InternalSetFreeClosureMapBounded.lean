module

public import Foundation.FirstOrder.SetTheory.InternalSetFreeClosureMap
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The payload is bounded intrinsically by the actual row. This checks
row=〈i,Bvar i〉 even when i is not an ordinal or a natural number. -/
def boundedInternalSetFreeClosureRowGraph (row i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedKPairPayloadGraph row i (boundedTaggedKPairGraph 0 #0 (Rew.bShift i))

theorem boundedInternalSetFreeClosureRowGraph_membershipBounded
    (row i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFreeClosureRowGraph row i) :=
  boundedKPairPayloadGraph_membershipBounded _ _ (boundedTaggedKPairGraph_membershipBounded _ _ _)

/-- Exact raw map checking: every row has the prescribed payload and
every member of k has a row. No auxiliary range or support is required. -/
def boundedInternalSetFreeClosureMapGraph (f k : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall f (membershipBex (Rew.bShift k) (boundedInternalSetFreeClosureRowGraph #1 #0)) ⋏
    membershipBall k (membershipBex (Rew.bShift f) (boundedInternalSetFreeClosureRowGraph #0 #1))

theorem boundedInternalSetFreeClosureMapGraph_membershipBounded (f k : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFreeClosureMapGraph f k) :=
  .and (.ball f (.bex _ (boundedInternalSetFreeClosureRowGraph_membershipBounded _ _)))
    (.ball k (.bex _ (boundedInternalSetFreeClosureRowGraph_membershipBounded _ _)))

def boundedInternalSetFreeClosureMap : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetFreeClosureMapGraph #0 #1

theorem boundedInternalSetFreeClosureMap_membershipBounded :
    IsMembershipBounded boundedInternalSetFreeClosureMap :=
  boundedInternalSetFreeClosureMapGraph_membershipBounded _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetFreeClosureRowGraph_iff
    (row i : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetFreeClosureRowGraph row i) ↔
      row.valm V e ε = ⟨i.valm V e ε,internalSetBvar (i.valm V e ε)⟩ₖ := by
  simp [boundedInternalSetFreeClosureRowGraph,eval_boundedKPairPayloadGraph_iff,
    eval_boundedTaggedKPairGraph_iff,internalSetBvar]

theorem eval_boundedInternalSetFreeClosureMapGraph_iff
    (f k : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetFreeClosureMapGraph f k) ↔
      f.valm V e ε = internalSetFreeClosureMap (k.valm V e ε) := by
  have hRows : Semiformula.Evalm V e ε (boundedInternalSetFreeClosureMapGraph f k) ↔
      (∀ p ∈ f.valm V e ε, ∃ i ∈ k.valm V e ε, p = ⟨i,internalSetBvar i⟩ₖ) ∧
        ∀ i ∈ k.valm V e ε, ∃ p ∈ f.valm V e ε, p = ⟨i,internalSetBvar i⟩ₖ := by
    simp [boundedInternalSetFreeClosureMapGraph,eval_boundedInternalSetFreeClosureRowGraph_iff]
  rw [hRows]
  constructor
  · rintro ⟨hLeft,hTotal⟩
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro hp
      exact mem_internalSetFreeClosureMap.mpr (hLeft p hp)
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_internalSetFreeClosureMap.mp hp
      obtain ⟨q,hq,hEq⟩ := hTotal i hi
      exact hEq ▸ hq
  · intro hEq
    rw [hEq]
    refine ⟨fun p hp ↦ mem_internalSetFreeClosureMap.mp hp,?_⟩
    intro i hi
    exact ⟨⟨i,internalSetBvar i⟩ₖ,mem_internalSetFreeClosureMap.mpr ⟨i,hi,rfl⟩,rfl⟩

@[simp] theorem eval_boundedInternalSetFreeClosureMap_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetFreeClosureMap ↔ e 0 = internalSetFreeClosureMap (e 1) :=
  eval_boundedInternalSetFreeClosureMapGraph_iff #0 #1 e Empty.elim

instance boundedInternalSetFreeClosureMap.defined :
    ℒₛₑₜ-function₁[V] internalSetFreeClosureMap via boundedInternalSetFreeClosureMap :=
  ⟨eval_boundedInternalSetFreeClosureMap_iff⟩

theorem eval_boundedInternalSetFreeClosureMap_iff_original (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetFreeClosureMap ↔ V ⊧/e internalSetFreeClosureMap.dfn := by simp

variable [V ⊧ₘ* 𝗭𝗙]

/-- The finite free-closure graph is HF for every HF k, not merely for
natural k. Its Z construction already has one explicit product bound. -/
theorem internalSetFreeClosureMap_mem_cumulativeHierarchy_omega {k : V}
    (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetFreeClosureMap k ∈ cumulativeHierarchy (ω : V) := by
  have hZero : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hSingleton : ({(0 : V)} : V) ∈ cumulativeHierarchy (ω : V) := by
    have hEq : doubleton (0 : V) 0 = ({0} : V) := by ext z; simp
    exact hEq ▸ isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hZero hZero
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hk
      (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hSingleton hk))
    sep_subset

end LO.FirstOrder.SetTheory
