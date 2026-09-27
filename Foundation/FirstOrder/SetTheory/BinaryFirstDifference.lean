module

public import Foundation.FirstOrder.SetTheory.CardinalSubsets
public import Foundation.FirstOrder.SetTheory.FiniteOrdinalPadding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem pair_cardEQ_two {x y : V} (hxy : x ≠ y) : insert x ({y} : V) ≋ (2 : V) := by
  have hy : ({y} : V) ≋ (1 : V) := by
    simpa [succ, one_def] using (CardEQ.refl (∅ : V)).insert_succ (not_mem_empty (x := y))
  exact hy.insert_succ (fun h ↦ hxy (mem_singleton_iff.mp h))

theorem pair_mem_subsetsOfCardinality_two {x y X : V} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) : insert x ({y} : V) ∈ subsetsOfCardinality X 2 :=
  mem_subsetsOfCardinality.mpr ⟨fun z hz ↦ by
    rcases mem_insert.mp hz with he | hz
    · exact he.symm ▸ hx
    · exact (mem_singleton_iff.mp hz).symm ▸ hy,
    pair_cardEQ_two hxy⟩

theorem mem_subsetsOfCardinality_two_iff {p X : V} :
    p ∈ subsetsOfCardinality X 2 ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ p = insert x ({y} : V) := by
  constructor
  · intro hp
    obtain ⟨hpX, hpTwo⟩ := mem_subsetsOfCardinality.mp hp
    obtain ⟨e, he⟩ := hpTwo.symm.exists_bijective
    have h0 : (0 : V) ∈ (2 : V) := by simp
    have h1 : (1 : V) ∈ (2 : V) := by simp
    obtain ⟨x, hx, h0x⟩ := exists_of_mem_function he.mem_function 0 h0
    obtain ⟨y, hy, h1y⟩ := exists_of_mem_function he.mem_function 1 h1
    have hxy : x ≠ y := by
      intro h
      exact zero_ne_one (he.injective 0 1 y (h ▸ h0x) h1y)
    refine ⟨x, hpX x hx, y, hpX y hy, hxy, ?_⟩
    apply mem_ext
    intro z
    constructor
    · intro hz
      obtain ⟨i, hiz⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hz)
      rcases (mem_two_iff i).mp (mem_of_mem_functions he.mem_function hiz).1 with rfl | rfl
      · have heq := (value_eq_of_kpair_mem he.mem_function hiz).symm.trans
          (value_eq_of_kpair_mem he.mem_function h0x)
        exact mem_insert.mpr (Or.inl heq)
      · have heq := (value_eq_of_kpair_mem he.mem_function hiz).symm.trans
          (value_eq_of_kpair_mem he.mem_function h1y)
        exact mem_insert.mpr (Or.inr (mem_singleton_iff.mpr heq))
    · intro hz
      exact (mem_insert.mp hz).elim (fun h ↦ h.symm ▸ hx)
        (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hy)
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact pair_mem_subsetsOfCardinality_two hx hy hxy

/-- A symmetric definition, independent of how an unordered pair is listed. -/
def IsFirstBinaryDifference (κ p i : V) : Prop :=
  i ∈ κ ∧ (∀ f ∈ p, ∀ g ∈ p, ∀ j ∈ i, f ‘ j = g ‘ j) ∧
    ∃ f ∈ p, ∃ g ∈ p, f ‘ i ≠ g ‘ i

instance IsFirstBinaryDifference.definable : ℒₛₑₜ-relation₃[V] IsFirstBinaryDifference := by
  unfold IsFirstBinaryDifference
  definability

theorem IsFirstBinaryDifference.unique {κ p i j : V} (hκ : IsOrdinal κ)
    (hi : IsFirstBinaryDifference κ p i) (hj : IsFirstBinaryDifference κ p j) : i = j := by
  letI := hκ.of_mem hi.1
  letI := hκ.of_mem hj.1
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · obtain ⟨f,hf,g,hg,hne⟩ := hi.2.2
    exact (hne (hj.2.1 f hf g hg i hij)).elim
  · exact he
  · obtain ⟨f,hf,g,hg,hne⟩ := hj.2.2
    exact (hne (hi.2.1 f hf g hg j hji)).elim

theorem IsFirstBinaryDifference.pair_unequal {κ f g i : V}
    (h : IsFirstBinaryDifference κ (insert f ({g} : V)) i) : f ‘ i ≠ g ‘ i := by
  intro he
  obtain ⟨x,hx,y,hy,hne⟩ := h.2.2
  have hx' : x = f ∨ x = g := by simpa only [mem_insert, mem_singleton_iff] using hx
  have hy' : y = f ∨ y = g := by simpa only [mem_insert, mem_singleton_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all

theorem exists_firstBinaryDifference {κ p : V} (hκ : IsOrdinal κ)
    (hp : p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2) : ∃ i, IsFirstBinaryDifference κ p i := by
  obtain ⟨f,hf,g,hg,hfg,rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hp
  have hDiff : ∃ i ∈ κ, f ‘ i ≠ g ‘ i := by
    by_contra hNo
    apply hfg
    apply function_ext hf hg
    intro i hi y hy hiy
    have he : f ‘ i = g ‘ i := by
      by_contra hne
      exact hNo ⟨i,hi,hne⟩
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hg i hi
    have hyz := (value_eq_of_kpair_mem hf hiy).symm.trans (he.trans (value_eq_of_kpair_mem hg hiz))
    exact hyz.symm ▸ hiz
  obtain ⟨i,hi,hneq⟩ := hDiff
  obtain ⟨j,hjOrd,⟨hjκ,hjDiff⟩,hLeast⟩ := exists_least_ordinal_of_exists
    (fun j : V ↦ j ∈ κ ∧ f ‘ j ≠ g ‘ j) (by definability) ⟨i,hκ.of_mem hi,hi,hneq⟩
  have hEarlier (k : V) (hk : k ∈ j) : f ‘ k = g ‘ k := by
    by_contra hne
    have hjk := hLeast k (hjOrd.of_mem hk) ⟨hκ.transitive _ hjκ _ hk,hne⟩
    exact mem_irrefl k (hjk k hk)
  refine ⟨j,hjκ,?_,f,by simp,g,by simp,hjDiff⟩
  intro x hx y hy k hk
  have hx' : x = f ∨ x = g := by simpa only [mem_insert, mem_singleton_iff] using hx
  have hy' : y = f ∨ y = g := by simpa only [mem_insert, mem_singleton_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · rfl
  · exact hEarlier k hk
  · exact (hEarlier k hk).symm
  · rfl

/-- Every coordinate occurs, witnessed by the zero function and a single bit. -/
theorem firstBinaryDifference_coordinate_realized {κ i : V} (hκ : IsOrdinal κ) (hi : i ∈ κ) :
    ∃ p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2, IsFirstBinaryDifference κ p i := by
  classical
  obtain ⟨f,hf,hff⟩ := graph_exists_mem_function_of_definableFunction κ (2 : V)
    (fun _ ↦ (0 : V)) (by definability) (by intro j hj; simp)
  have hfv (j : V) (hj : j ∈ κ) : f ‘ j = 0 := value_eq_of_kpair_mem hf ((hff j hj _).mpr rfl)
  let G : V → V := fun j ↦ if j = i then (1 : V) else 0
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : ℒₛₑₜ-relation[V] (fun y j ↦ (j = i ∧ y = 1) ∨ (j ≠ i ∧ y = 0)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = (if v 1 = i then (1 : V) else 0) ↔ _
    split_ifs with h <;> simp [h]
  obtain ⟨g,hg,hgg⟩ := graph_exists_mem_function_of_definableFunction κ (2 : V) G hG
    (by intro j hj; dsimp [G]; split_ifs <;> simp)
  have hgv (j : V) (hj : j ∈ κ) : g ‘ j = G j := value_eq_of_kpair_mem hg ((hgg j hj _).mpr rfl)
  have hgi : g ‘ i = 1 := by rw [hgv i hi]; simp [G]
  have hfi := hfv i hi
  have hneq : f ‘ i ≠ g ‘ i := by rw [hfi,hgi]; exact zero_ne_one
  have hfg : f ≠ g := fun he ↦ hneq (congrArg (fun z : V ↦ z ‘ i) he)
  refine ⟨insert f ({g} : V),pair_mem_subsetsOfCardinality_two hf hg hfg,hi,?_,f,by simp,g,by simp,hneq⟩
  intro x hx y hy j hj
  have hjκ := hκ.transitive _ hi _ hj
  have hgj : g ‘ j = 0 := by
    rw [hgv j hjκ]
    exact if_neg (ne_of_mem hj)
  have hx' : x = f ∨ x = g := by simpa only [mem_insert,mem_singleton_iff] using hx
  have hy' : y = f ∨ y = g := by simpa only [mem_insert,mem_singleton_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [hfv j hjκ,hgj]

end LO.FirstOrder.SetTheory
