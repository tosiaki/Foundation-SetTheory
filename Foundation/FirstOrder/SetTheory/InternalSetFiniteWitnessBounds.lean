module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds
public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofs
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Binary union stays inside every nonzero limit stage. -/
theorem IsLimitOrdinal.union_mem_cumulativeHierarchy {κ X Y : V}
    (hκ : IsLimitOrdinal κ) (hX : X ∈ cumulativeHierarchy κ)
    (hY : Y ∈ cumulativeHierarchy κ) : X ∪ Y ∈ cumulativeHierarchy κ := by
  have hUnion : ⋃ˢ doubleton X Y = X ∪ Y := by
    ext z
    simp only [mem_sUnion_iff, mem_doubleton_iff, mem_union_iff]
    constructor
    · rintro ⟨a, rfl | rfl, ha⟩
      · exact Or.inl ha
      · exact Or.inr ha
    · rintro (hz | hz)
      · exact ⟨X, Or.inl rfl, hz⟩
      · exact ⟨Y, Or.inr rfl, hz⟩
  rw [← hUnion]
  exact hκ.sUnion_mem_cumulativeHierarchy (hκ.doubleton_mem_cumulativeHierarchy hX hY)

/-- This closure concerns native insertion, not a meta-level finite list. -/
theorem IsLimitOrdinal.insert_mem_cumulativeHierarchy {κ x X : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ)
    (hX : X ∈ cumulativeHierarchy κ) : insert x X ∈ cumulativeHierarchy κ := by
  rw [insert_def]
  apply hκ.union_mem_cumulativeHierarchy ?_ hX
  have hEq : doubleton x x = ({x} : V) := by ext z; simp
  exact hEq ▸ hκ.doubleton_mem_cumulativeHierarchy hx hx

/-- Every internally finite subset of a limit stage is itself a member.
Only definable native finite-set induction is used; no family of ranks,
enumerations or injections is chosen. -/
theorem IsLimitOrdinal.mem_cumulativeHierarchy_of_finite_subset {κ F : V}
    (hκ : IsLimitOrdinal κ) (hF : IsFinite F) (hSub : F ⊆ cumulativeHierarchy κ) :
    F ∈ cumulativeHierarchy κ := by
  have hAll := finiteSet_induction
    (P := fun F : V ↦ F ⊆ cumulativeHierarchy κ → F ∈ cumulativeHierarchy κ)
    (by definability) ?_ ?_ hF
  · exact hAll hSub
  · intro _h
    exact hκ.empty_mem_cumulativeHierarchy
  · intro x S ih hSubset
    exact hκ.insert_mem_cumulativeHierarchy (hSubset x (mem_insert.mpr (Or.inl rfl)))
      (ih (fun y hy ↦ hSubset y (mem_insert.mpr (Or.inr hy))))

/-- A useful specialization of finite-subset closure to hereditary
finiteness. The native finite set may have nonstandard internal size. -/
theorem IsFinite.mem_cumulativeHierarchy_omega {F : V}
    (hF : IsFinite F) (hSub : F ⊆ cumulativeHierarchy (ω : V)) :
    F ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_finite_subset hF hSub

/-- Product closure is obtained from a single power-set bound, not by
choosing ranks for its individual elements. -/
theorem IsLimitOrdinal.prod_mem_cumulativeHierarchy {κ X Y : V}
    (hκ : IsLimitOrdinal κ) (hX : X ∈ cumulativeHierarchy κ)
    (hY : Y ∈ cumulativeHierarchy κ) : X ×ˢ Y ∈ cumulativeHierarchy κ := by
  apply hκ.mem_cumulativeHierarchy_of_subset
    (hκ.power_mem_cumulativeHierarchy
      (hκ.power_mem_cumulativeHierarchy (hκ.union_mem_cumulativeHierarchy hX hY)))
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  apply mem_power_iff.mpr
  intro a ha
  have ha' : a = {x} ∨ a = doubleton x y := by
    simpa only [kpair, pair_eq_doubleton, mem_doubleton_iff] using ha
  apply mem_power_iff.mpr
  intro z hz
  rcases ha' with rfl | rfl
  · exact mem_union_iff.mpr (Or.inl ((mem_singleton_iff.mp hz) ▸ hx))
  · rcases mem_doubleton_iff.mp hz with rfl | rfl
    · exact mem_union_iff.mpr (Or.inl hx)
    · exact mem_union_iff.mpr (Or.inr hy)

/-- A function on an internally finite domain has internally finite range.
This does not assume that the ambient carrier is externally well-founded. -/
theorem IsFunction.range_isFinite {f : V} (hf : IsFunction f)
    (hDom : IsFinite (domain f)) : IsFinite (range f) := by
  letI := hf
  have hImage := hDom.image_of_mem_function (IsFunction.mem_function f) (subset_refl _)
  simpa only [image, IsFunction.restrict_eq_self f (domain f) (subset_refl _)] using hImage

/-- Any native function whose domain and range lie in a limit stage has
its entire graph in that stage. No external sequence representation is used. -/
theorem IsFunction.mem_cumulativeHierarchy_of_domain_range {κ f : V}
    (hf : IsFunction f) (hκ : IsLimitOrdinal κ)
    (hDom : domain f ∈ cumulativeHierarchy κ)
    (hRange : range f ∈ cumulativeHierarchy κ) : f ∈ cumulativeHierarchy κ :=
  hκ.mem_cumulativeHierarchy_of_subset (hκ.prod_mem_cumulativeHierarchy hDom hRange)
    (subset_prod_of_mem_function (isFunction_iff.mp hf))

/-- Every native sequent is hereditarily finite, even when its finite
cardinality or its formula trees are internally nonstandard. -/
theorem IsInternalSetSequent.mem_cumulativeHierarchy_omega {Γ : V}
    (hΓ : IsInternalSetSequent Γ) : Γ ∈ cumulativeHierarchy (ω : V) :=
  hΓ.1.mem_cumulativeHierarchy_omega
    (fun p hp ↦ (hΓ.2 p hp).mem_cumulativeHierarchy_omega)

/-- The set of all lines in a native proof is hereditarily finite. -/
theorem IsInternalSetTaitDerivation.range_mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : range d ∈ cumulativeHierarchy (ω : V) :=
  (hd.isFunction.range_isFinite (IsFinite.of_mem_ω hd.domain_mem_omega)).mem_cumulativeHierarchy_omega
    (fun _Γ hΓ ↦ (hd.sequents hΓ).mem_cumulativeHierarchy_omega)

/-- The actual finite native proof graph, not merely an externally
quoted trace, belongs to Vω. No restrictions are imposed on the theory T. -/
theorem IsInternalSetTaitDerivation.mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : d ∈ cumulativeHierarchy (ω : V) :=
  hd.isFunction.mem_cumulativeHierarchy_of_domain_range isLimitOrdinal_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hd.domain_mem_omega)
    hd.range_mem_cumulativeHierarchy_omega

/-- Arbitrary native restrictions inherit the same bound; the index set
need not be an ordinal or belong to the proof's domain. -/
theorem IsInternalSetTaitDerivation.restrict_mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (I : V) :
    d ↾ I ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    hd.mem_cumulativeHierarchy_omega (restrict_subset d I)

/-- Every native proof-prefix premise set is hereditarily finite,
including prefixes taken at arbitrary, possibly malformed, indices. -/
theorem IsInternalSetTaitDerivation.prefix_mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (i : V) :
    internalSetProofPrefix d i ∈ cumulativeHierarchy (ω : V) := by
  apply isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    hd.range_mem_cumulativeHierarchy_omega
  intro Γ hΓ
  obtain ⟨j, hj⟩ := mem_range_iff.mp hΓ
  exact mem_range_iff.mpr ⟨j, (kpair_mem_restrict_iff.mp hj).1⟩

end LO.FirstOrder.SetTheory

