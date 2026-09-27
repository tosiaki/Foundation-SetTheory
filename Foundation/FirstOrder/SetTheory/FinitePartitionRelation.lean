module

public import Foundation.FirstOrder.SetTheory.BinaryFirstDifference
public import Foundation.FirstOrder.SetTheory.SmallSubsetUnions
public import Foundation.FirstOrder.SetTheory.PartitionCoding
public import Foundation.FirstOrder.SetTheory.Beth

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Homogeneity for a set-coded coloring of subsets of prescribed size. -/
def IsHomogeneousFor (f H n : V) : Prop :=
  ∃ c, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c

instance IsHomogeneousFor.definable : ℒₛₑₜ-relation₃[V] IsHomogeneousFor := by
  unfold IsHomogeneousFor
  definability

/-- The internal partition relation `X → (μ)^n_ν`. The color set can have
any size at most ν; neither surjectivity nor nonempty color classes is required. -/
def HasPartitionRelation (X μ n ν : V) : Prop :=
  ∀ C, C ≤# ν → ∀ f ∈ C ^ subsetsOfCardinality X n,
    ∃ H, H ⊆ X ∧ H ≋ μ ∧ IsHomogeneousFor f H n

instance HasPartitionRelation.definable : ℒₛₑₜ-relation₄[V] HasPartitionRelation := by
  unfold HasPartitionRelation
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma subsetsOfCardinality_mono {H X n : V} (h : H ⊆ X) :
    subsetsOfCardinality H n ⊆ subsetsOfCardinality X n := by
  intro s hs
  obtain ⟨hs,he⟩ := mem_subsetsOfCardinality.mp hs
  exact mem_subsetsOfCardinality.mpr ⟨subset_trans hs h,he⟩

lemma singleton_cardEQ_one (x : V) : ({x} : V) ≋ (1 : V) := by
  simpa [succ,one_def] using (CardEQ.refl (∅ : V)).insert_succ (not_mem_empty (x := x))

lemma mem_subsetsOfCardinality_one_iff {s X : V} :
    s ∈ subsetsOfCardinality X 1 ↔ ∃ x ∈ X, s = {x} := by
  constructor
  · intro hs
    obtain ⟨hsX,he⟩ := mem_subsetsOfCardinality.mp hs
    obtain ⟨e,he,hi⟩ := he.le
    have hsne : IsNonempty s := by
      by_contra hn
      have hz : s = ∅ := by
        apply subset_empty_iff_eq_empty.mp
        intro x hx
        exact False.elim (hn ⟨x,hx⟩)
      have hsize := (mem_subsetsOfCardinality.mp hs).2.ge
      obtain ⟨g,hg,_⟩ := hsize
      obtain ⟨y,hy,_⟩ := exists_of_mem_function hg 0 zero_mem_one
      exact not_mem_empty (hz ▸ hy)
    obtain ⟨x,hx⟩ := hsne
    refine ⟨x,hsX _ hx,?_⟩
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro hy
      obtain ⟨a,ha,hya⟩ := exists_of_mem_function he y hy
      obtain ⟨b,hb,hxb⟩ := exists_of_mem_function he x hx
      have ha0 : a = 0 := by simpa [one_def] using ha
      have hb0 : b = 0 := by simpa [one_def] using hb
      have hab : a = b := ha0.trans hb0.symm
      exact mem_singleton_iff.mpr (hi y x b (hab ▸ hya) hxb)
    · intro hy
      exact (mem_singleton_iff.mp hy).symm ▸ hx
  · rintro ⟨x,hx,rfl⟩
    exact mem_subsetsOfCardinality.mpr ⟨fun y hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx,
      singleton_cardEQ_one x⟩

/-- Regular-cardinal pigeonhole principle, with explicit object-level choice. -/
theorem HasChoice.exists_large_constant_subset (hAC : HasChoice V) {κ C f : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : C <# κ) (hf : f ∈ C ^ κ) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ ∃ c ∈ C, ∀ x ∈ H, f ‘ x = c := by
  classical
  let fibers : V := {A ∈ ℘ κ ; ∃ c ∈ C, ∀ x, x ∈ A ↔ x ∈ κ ∧ f ‘ x = c}
  have hDef : ℒₛₑₜ-function₁[V] (fun c ↦ {x ∈ κ ; f ‘ x = c}) := by
    have hd : ℒₛₑₜ-relation[V] (fun A c : V ↦ ∀ x, x ∈ A ↔ x ∈ κ ∧ f ‘ x = c) := by
      definability
    apply hd.of_iff
    intro v
    change v 0 = {x ∈ κ ; f ‘ x = v 1} ↔ _
    simp only [mem_ext_iff,mem_sep_iff]
  obtain ⟨g,hg,hGraph⟩ := graph_exists_mem_function_of_definableFunction C (℘ κ)
    (fun c ↦ {x ∈ κ ; f ‘ x = c}) hDef (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hRange : range g = fibers := by
    apply mem_ext_iff.mpr
    intro A
    constructor
    · intro hA
      obtain ⟨c,hc⟩ := mem_range_iff.mp hA
      have hcC := (mem_of_mem_functions hg hc).1
      have he := (hGraph c hcC A).mp hc
      exact mem_sep_iff.mpr ⟨(mem_of_mem_functions hg hc).2,c,hcC,fun x ↦ by simp [he]⟩
    · intro hA
      obtain ⟨_,c,hc,he⟩ := mem_sep_iff.mp hA
      have hEq : A = {x ∈ κ ; f ‘ x = c} := mem_ext_iff.mpr (fun x ↦ by simpa using he x)
      exact mem_range_of_kpair_mem ((hGraph c hc A).mpr hEq)
  have hUnion : ⋃ˢ fibers = κ := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨A,hA,hx⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (mem_sep_iff.mp hA).1 x hx
    · intro x hx
      have hc := range_subset_of_mem_function hf _ (value_mem_range hf hx)
      refine mem_sUnion_iff.mpr ⟨{y ∈ κ ; f ‘ y = f ‘ x},?_,by simp [hx]⟩
      exact mem_sep_iff.mpr ⟨mem_power_iff.mpr sep_subset,f ‘ x,hc,fun y ↦ by simp⟩
  have hSmall : fibers <# κ := by
    have hle : fibers ≤# C := hRange ▸ hAC.range_cardLE hg
    exact ⟨hle.trans hC.1,fun h ↦ hC.2 (h.trans hle)⟩
  have hLarge : ∃ A ∈ fibers, κ ≤# A := by
    by_contra hn
    have hu := hAC.sUnion_cardLT_of_regular hκ hr hω hSmall (fun A hA ↦
      ⟨cardLE_of_subset (mem_power_iff.mp (mem_sep_iff.mp hA).1),fun h ↦ hn ⟨A,hA,h⟩⟩)
    exact hu.2 (hUnion.symm ▸ CardLE.refl κ)
  obtain ⟨A,hA,hκA⟩ := hLarge
  obtain ⟨hA,c,hc,hEq⟩ := mem_sep_iff.mp hA
  have hAκ := mem_power_iff.mp hA
  exact ⟨A,hAκ,⟨cardLE_of_subset hAκ,hκA⟩,c,hc,fun x hx ↦ ((hEq x).mp hx).2⟩

/-- The arity-one partition relation for any uncountable regular cardinal. -/
theorem HasChoice.partitionRelation_one (hAC : HasChoice V) {κ ν : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) (hν : ν <# κ) :
    HasPartitionRelation κ κ 1 ν := by
  intro C hC f hf
  obtain ⟨g,hg,hGraph⟩ := graph_exists_mem_function_of_definableFunction κ C
    (fun x ↦ f ‘ ({x} : V)) (by definability) (by
      intro x hx
      exact range_subset_of_mem_function hf _ (value_mem_range hf
        (mem_subsetsOfCardinality_one_iff.mpr ⟨x,hx,rfl⟩)))
  have hCκ : C <# κ := ⟨hC.trans hν.1,fun h ↦ hν.2 (h.trans hC)⟩
  obtain ⟨H,hH,hSize,c,_hc,hConstant⟩ := hAC.exists_large_constant_subset hκ hr hω hCκ hg
  refine ⟨H,hH,hSize,c,fun s hs ↦ ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_subsetsOfCardinality_one_iff.mp hs
  exact (value_eq_of_kpair_mem hg ((hGraph x (hH _ hx) _).mpr rfl)).symm.trans (hConstant x hx)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Passing from labeled colorings to literal partitions into nonempty blocks.
The arity bound ensures the homogeneous family actually has a member. -/
theorem HasPartitionRelation.homogeneous_block {X μ n ν P : V}
    (hArrow : HasPartitionRelation X μ n ν)
    (hP : IsPartitionOn P (subsetsOfCardinality X n)) (hColors : P ≤# ν) (hn : n ≤# μ) :
    ∃ H, H ⊆ X ∧ H ≋ μ ∧ ∃ B ∈ P, subsetsOfCardinality H n ⊆ B := by
  let F : V → V := fun s ↦ ⋃ˢ {B ∈ P ; s ∈ B}
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun A s : V ↦
        ∀ x, x ∈ A ↔ ∃ B, (B ∈ P ∧ s ∈ B) ∧ x ∈ B) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    simp only [mem_ext_iff,F,mem_sUnion_iff,mem_sep_iff]
  have hValue {s B : V} (hB : B ∈ P) (hs : s ∈ B) : F s = B := by
    have he : {D ∈ P ; s ∈ D} = ({B} : V) := by
      apply mem_ext_iff.mpr
      intro D
      simp only [mem_sep_iff,mem_singleton_iff]
      constructor
      · intro hd
        exact hP.eq_of_common_mem hd.1 hB hd.2 hs
      · rintro rfl
        exact ⟨hB,hs⟩
    simp [F,he]
  obtain ⟨f,hf,hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (subsetsOfCardinality X n) P F hDef (by
      intro s hs
      obtain ⟨B,hB,hsB⟩ := hP.block_of_point hs
      exact (hValue hB hsB).symm ▸ hB)
  obtain ⟨H,hH,hSize,c,hHom⟩ := hArrow P hColors f hf
  obtain ⟨s,hs⟩ := isNonempty_subsetsOfCardinality_iff.mpr (hn.trans hSize.ge)
  have hsX := subsetsOfCardinality_mono hH _ hs
  have hfc : f ‘ s = c := hHom s hs
  have hc : c ∈ P := hfc ▸ range_subset_of_mem_function hf _ (value_mem_range hf hsX)
  refine ⟨H,hH,hSize,c,hc,fun t ht ↦ ?_⟩
  have htX := subsetsOfCardinality_mono hH _ ht
  obtain ⟨B,hB,htB⟩ := hP.block_of_point htX
  have he : B = c := (hValue hB htB).symm.trans
    ((value_eq_of_kpair_mem hf ((hGraph t htX _).mpr rfl)).symm.trans (hHom t ht))
  exact he ▸ htB

/-- The n = 0 base of the finite beth partition theorem. -/
theorem HasChoice.beth_partitionRelation_zero (hAC : HasChoice V) :
    HasPartitionRelation (hartogs (bethValue (0 : V))) (hartogs (ω : V)) 1 ω := by
  rw [bethValue_zero]
  have hh := hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))
  exact hAC.partitionRelation_one hh.1 (hAC.hartogs_isRegular isCardinal_ω (subset_refl _))
    hh.2.1 ((cardLT_iff_mem_of_isCardinal isCardinal_ω hh.1).mpr hh.2.1)

end LO.FirstOrder.SetTheory
