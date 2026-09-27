module

public import Foundation.FirstOrder.SetTheory.BinaryFirstDifference
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Two labeled color classes covering all pairs. A color class may be empty. -/
def IsTwoColorPairPartition (X R B : V) : Prop :=
  R ∪ B = subsetsOfCardinality X 2 ∧ R ∩ B = ∅

instance IsTwoColorPairPartition.definable : ℒₛₑₜ-relation₃[V] IsTwoColorPairPartition := by
  unfold IsTwoColorPairPartition
  definability

/-- The asymmetric partition relation X -> (μ,ν)^2. -/
def HasAsymmetricPairPartitionRelation (X μ ν : V) : Prop :=
  ∀ R B, IsTwoColorPairPartition X R B →
    (∃ H, H ⊆ X ∧ H ≋ μ ∧ subsetsOfCardinality H 2 ⊆ R) ∨
    (∃ H, H ⊆ X ∧ H ≋ ν ∧ subsetsOfCardinality H 2 ⊆ B)

instance HasAsymmetricPairPartitionRelation.definable :
    ℒₛₑₜ-relation₃[V] HasAsymmetricPairPartitionRelation := by
  unfold HasAsymmetricPairPartitionRelation
  definability

/-- Forward neighbors in the second color, restricted to a reservoir A. -/
noncomputable def forwardPairNeighbors (B A x : V) : V :=
  {y ∈ A ; x ∈ y ∧ insert x ({y} : V) ∈ B}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_forwardPairNeighbors {B A x y : V} :
    y ∈ forwardPairNeighbors B A x ↔ y ∈ A ∧ x ∈ y ∧ insert x ({y} : V) ∈ B := mem_sep_iff

instance forwardPairNeighbors.definable : ℒₛₑₜ-function₃[V] forwardPairNeighbors := by
  have hd : ℒₛₑₜ-relation₄[V] (fun N B A x ↦ ∀ y,
      y ∈ N ↔ y ∈ A ∧ x ∈ y ∧ insert x ({y} : V) ∈ B) := by definability
  apply hd.of_iff
  intro v
  change v 0 = forwardPairNeighbors (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff,mem_forwardPairNeighbors]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma unordered_pair_comm (x y : V) : insert x ({y} : V) = insert y ({x} : V) := by
  ext z
  simp only [mem_insert,mem_singleton_iff,or_comm]

/-- Homogeneous ordered pairs of sequence values give a homogeneous range. -/
theorem pair_homogeneous_range {f θ X B : V} (hθ : IsOrdinal θ) (hf : f ∈ X ^ θ)
    (hPairs : ∀ i ∈ θ, ∀ j ∈ θ, i ∈ j → insert (f ‘ i) ({f ‘ j} : V) ∈ B) :
    subsetsOfCardinality (range f) 2 ⊆ B := by
  intro p hp
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hp
  obtain ⟨i,hix⟩ := mem_range_iff.mp hx
  obtain ⟨j,hjy⟩ := mem_range_iff.mp hy
  have hi := (mem_of_mem_functions hf hix).1
  have hj := (mem_of_mem_functions hf hjy).1
  have hixv := value_eq_of_kpair_mem hf hix
  have hjyv := value_eq_of_kpair_mem hf hjy
  letI := hθ.of_mem hi
  letI := hθ.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · simpa only [hixv,hjyv] using hPairs i hi j hj hij
  · exact False.elim (hxy ((IsFunction.of_mem hf).unique (he ▸ hix) hjy))
  · rw [unordered_pair_comm]
    simpa only [hixv,hjyv] using hPairs j hj i hi hji

omit [V ⊧ₘ* 𝗭𝗙] in
theorem injective_of_mem_increasing {f θ X : V} (hθ : IsOrdinal θ) (hf : f ∈ X ^ θ)
    (hInc : ∀ i ∈ θ, ∀ j ∈ θ, i ∈ j → f ‘ i ∈ f ‘ j) : Injective f := by
  intro i j x hix hjx
  have hi := (mem_of_mem_functions hf hix).1
  have hj := (mem_of_mem_functions hf hjx).1
  letI := hθ.of_mem hi
  letI := hθ.of_mem hj
  have hiv := value_eq_of_kpair_mem hf hix
  have hjv := value_eq_of_kpair_mem hf hjx
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact False.elim (mem_irrefl x (by simpa only [hiv,hjv] using hInc i hi j hj hij))
  · exact he
  · exact False.elim (mem_irrefl x (by simpa only [hiv,hjv] using hInc j hj i hi hji))

/-- Dense forward neighborhoods give an omega-sized second-color homogeneous
set. Neither regularity nor infinitude of the ambient cardinal is needed as
an extra hypothesis: the density assumption already supplies the recursion. -/
theorem exists_omega_homogeneous_of_large_forward_neighborhoods (hAC : HasChoice V) {κ B : V}
    (hDense : ∀ A ⊆ κ, A ≋ κ → ∃ x ∈ A, forwardPairNeighbors B A x ≋ κ) :
    ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B := by
  let D := subsetsOfCardinality κ κ
  obtain ⟨g,hg,hgSpec⟩ := hAC.select_definable_relation D κ
    (fun A x ↦ x ∈ A ∧ forwardPairNeighbors B A x ≋ κ) (by definability) (by
      intro A hA
      have hh := mem_subsetsOfCardinality.mp hA
      obtain ⟨x,hx,hNe⟩ := hDense A hh.1 hh.2
      exact ⟨x,hh.1 _ hx,hx,hNe⟩)
  let Step : V → V := fun A ↦ forwardPairNeighbors B A (g ‘ A)
  have hStepDef : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  have hStep (A : V) (hA : A ∈ D) : Step A ∈ D :=
    mem_subsetsOfCardinality.mpr ⟨subset_trans (show Step A ⊆ A from sep_subset)
      (mem_subsetsOfCardinality.mp hA).1,(hgSpec A hA).2⟩
  obtain ⟨a,ha,_ha0,has⟩ := exists_bounded_omega_iteration Step hStepDef
    (mem_subsetsOfCardinality.mpr ⟨subset_refl κ,CardEQ.refl κ⟩ : κ ∈ D) hStep
  have hav n (hn : n ∈ (ω : V)) : a ‘ n ∈ D :=
    range_subset_of_mem_function ha _ (value_mem_range ha hn)
  have hDec n (hn : n ∈ (ω : V)) : a ‘ (succ n) ⊆ a ‘ n := by
    rw [has n hn]
    exact sep_subset
  have hTail : ∀ j ∈ (ω : V), ∀ i ∈ j, a ‘ j ⊆ a ‘ (succ i) := by
    apply naturalNumber_induction (P := fun j ↦ ∀ i ∈ j, a ‘ j ⊆ a ‘ (succ i)) (by definability)
    · intro i hi
      exact False.elim (not_mem_empty hi)
    · intro j hj ih i hi
      rcases mem_succ_iff.mp hi with he | hi
      · exact he ▸ subset_refl (a ‘ (succ j))
      · exact subset_trans (hDec j hj) (ih i hi)
  obtain ⟨f,hf,hGraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) κ
    (fun n ↦ g ‘ (a ‘ n)) (by definability) (fun n hn ↦
      range_subset_of_mem_function hg _ (value_mem_range hg (hav n hn)))
  have hv n (hn : n ∈ (ω : V)) : f ‘ n = g ‘ (a ‘ n) :=
    value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  have hPairs i (hi : i ∈ (ω : V)) j (hj : j ∈ (ω : V)) (hij : i ∈ j) :
      f ‘ i ∈ f ‘ j ∧ insert (f ‘ i) ({f ‘ j} : V) ∈ B := by
    have hx : g ‘ (a ‘ j) ∈ a ‘ (succ i) := hTail j hj i hij _ (hgSpec _ (hav j hj)).1
    rw [has i hi] at hx
    have hh := mem_forwardPairNeighbors.mp hx
    simpa only [hv i hi,hv j hj] using hh.2
  have hInj := injective_of_mem_increasing isCardinal_ω.1 hf (fun i hi j hj hij ↦ (hPairs i hi j hj hij).1)
  exact ⟨range f,range_subset_of_mem_function hf,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf,hInj,rfl⟩).symm,
    pair_homogeneous_range isCardinal_ω.1 hf (fun i hi j hj hij ↦ (hPairs i hi j hj hij).2)⟩

/-- The dense/sparse dichotomy needed before treating regular and singular
cardinals separately. In the sparse case the reservoir retains exact size κ. -/
theorem omega_homogeneous_or_small_forward_neighborhoods (hAC : HasChoice V) (κ B : V) :
    (∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B) ∨
    ∃ A, A ⊆ κ ∧ A ≋ κ ∧ ∀ x ∈ A, forwardPairNeighbors B A x <# κ := by
  classical
  by_cases hDense : ∀ A ⊆ κ, A ≋ κ → ∃ x ∈ A, forwardPairNeighbors B A x ≋ κ
  · exact Or.inl (exists_omega_homogeneous_of_large_forward_neighborhoods hAC hDense)
  · right
    push_neg at hDense
    obtain ⟨A,hA,hSize,hSmall⟩ := hDense
    refine ⟨A,hA,hSize,fun x hx ↦ ?_⟩
    have hle : forwardPairNeighbors B A x ≤# κ :=
      (cardLE_of_subset (show forwardPairNeighbors B A x ⊆ A from sep_subset)).trans hSize.le
    exact ⟨hle,fun h ↦ hSmall x hx ⟨hle,h⟩⟩

end LO.FirstOrder.SetTheory
