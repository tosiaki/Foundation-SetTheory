module

public import Foundation.FirstOrder.SetTheory.Rank
public import Foundation.FirstOrder.SetTheory.WellFoundedClassRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Internal rank comparison. This does not assert that the ambient model
is externally well-founded. -/
def rankPrecedes (x y : V) : Prop := rank x ∈ rank y

instance rankPrecedes.definable : ℒₛₑₜ-relation[V] rankPrecedes := by
  unfold rankPrecedes
  definability

/-- All lower-rank objects form a set, and internal Foundation supplies
rank-minimal elements of every nonempty internal set. -/
theorem rankPrecedes_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (fun _ : V ↦ True) rankPrecedes := by
  constructor
  · intro x _
    refine ⟨cumulativeHierarchy (rank x), ?_⟩
    intro y
    simpa only [relationExtension, true_and, rankPrecedes] using
      mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal x) (X := y)
  · intro A _ hA
    let B := repl A (fun x r ↦ r = rank x) (by definability)
      (fun x ↦ ⟨rank x, rfl, fun _ h ↦ h⟩)
    have hB : IsNonempty B := by
      obtain ⟨x, hx⟩ := hA
      exact ⟨rank x, mem_repl_iff.mpr ⟨x, hx, rfl⟩⟩
    letI := hB
    obtain ⟨r, hr, hMin⟩ := foundation B
    obtain ⟨x, hx, rfl⟩ := mem_repl_iff.mp hr
    refine ⟨x, hx, ?_⟩
    intro y hy hlt
    exact hMin (rank y) (mem_repl_iff.mpr ⟨y, hy, rfl⟩) hlt

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem rankTrueClass_definable : ℒₛₑₜ-predicate[V] (fun _ : V ↦ True) := by
  definability

private theorem rankRecursion_predecessors (x : V) :
    relationExtensionSet (fun _ : V ↦ True) rankPrecedes
      rankPrecedes_isWellFoundedClassRelation.setLike x = cumulativeHierarchy (rank x) := by
  ext y
  simp only [mem_relationExtensionSet, true_and, rankPrecedes,
    mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal x)]

/-- A native recursion certificate with a set-sized lower-rank-closed
domain. The history contains values at all objects of strictly lower rank,
so it can look through the several layers of a native ordered-pair tree. -/
def IsRankRecursionGraph (F : V → V → V) (f : V) : Prop :=
  IsFunction f ∧
    (∀ x ∈ domain f, cumulativeHierarchy (rank x) ⊆ domain f) ∧
    ∀ x ∈ domain f, ⟨x, F x (f ↾ (cumulativeHierarchy (rank x)))⟩ₖ ∈ f

private theorem rankRecursionGraph_iff (F : V → V → V) (f : V) :
    IsRankRecursionGraph F f ↔
      IsClassRecursionGraph (fun _ : V ↦ True) rankPrecedes
        rankPrecedes_isWellFoundedClassRelation F f := by
  simp only [IsRankRecursionGraph, IsClassRecursionGraph, rankRecursion_predecessors, true_and]

/-- A definable step has a canonical internal rank-recursive solution.
No external well-founded recursion on the elements of the model is used. -/
noncomputable def rankRecursion (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (x : V) : V :=
  classRecursion (fun _ : V ↦ True) rankPrecedes rankTrueClass_definable
    rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation F hF x

instance rankRecursion.definable (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) :
    ℒₛₑₜ-function₁[V] (rankRecursion F hF) :=
  classRecursion.definable _ _ rankTrueClass_definable rankPrecedes.definable
    rankPrecedes_isWellFoundedClassRelation F hF

/-- The certificate characterization makes uniform parameter definability
available independently of the chosen representative of the recursion. -/
theorem rankRecursion_eq_iff (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (x y : V) :
    y = rankRecursion F hF x ↔ ∃ f, IsRankRecursionGraph F f ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    have hs := classRecursion_spec (fun _ : V ↦ True) rankPrecedes rankTrueClass_definable
      rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation F hF x
    rcases hs with ⟨_, f, hf, hxy⟩ | ⟨hn, _⟩
    · exact ⟨f, (rankRecursionGraph_iff F f).mpr hf, hxy⟩
    · exact (hn trivial).elim
  · rintro ⟨f, hf, hxy⟩
    exact (existsUnique_classRecursionValue (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation F hF x).unique
      (Or.inl ⟨trivial, f, (rankRecursionGraph_iff F f).mp hf, hxy⟩)
      (classRecursion_spec _ _ rankTrueClass_definable rankPrecedes.definable
        rankPrecedes_isWellFoundedClassRelation F hF x)

/-- Definability simultaneously in the native parameter and the recursive
argument. This is essential for a uniform syntax/satisfaction predicate. -/
theorem rankRecursion_parameter_definable (F : V → V → V → V)
    (hF : ℒₛₑₜ-function₃[V] F) :
    ℒₛₑₜ-function₂[V] (fun p x ↦ rankRecursion (F p) (by letI := hF; definability) x) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y p x ↦ ∃ f, IsRankRecursionGraph (F p) f ∧ ⟨x, y⟩ₖ ∈ f) := by
    letI := hF
    unfold IsRankRecursionGraph
    definability
  apply hd.of_iff
  intro v
  exact rankRecursion_eq_iff (F (v 1)) (by letI := hF; definability) (v 2) (v 0)

/-- Exact lower-rank history, rather than just the range of a history. -/
theorem rankRecursion_eq (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    rankRecursion F hF x = F x
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
        (cumulativeHierarchy (rank x))) := by
  simpa only [rankRecursion, rankRecursion_predecessors] using
    classRecursion_eq (fun _ : V ↦ True) rankPrecedes rankTrueClass_definable
      rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation F hF (x := x) trivial

theorem rankRecursion_history_value (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    {x y : V} (hxy : rank x ∈ rank y) :
    (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank y))) ‘ x = rankRecursion F hF x := by
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr
      ⟨(mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal y)).mpr hxy, rfl⟩)

end LO.FirstOrder.SetTheory

