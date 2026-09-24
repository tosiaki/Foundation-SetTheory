module

public import Foundation.FirstOrder.SetTheory.SmallSubsetClubTails

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasChoice.image_cardLE_of_subset (hAC : HasChoice V) {f X Y A : V}
    (hf : f ∈ Y ^ X) (hA : A ⊆ X) : (f “ A) ≤# A := by
  let r := f ↾ A
  letI : IsFunction f := IsFunction.of_mem hf
  letI : IsFunction r := IsFunction.restrict f A
  have hd : domain r = A := by
    rw [domain_restrict_eq, domain_eq_of_mem_function hf]
    exact inter_eq_right_of_subset hA
  have hr : r ∈ (range r) ^ A := by simpa only [hd] using IsFunction.mem_function r
  exact hAC.range_cardLE hr

def IsBinaryClosed (q B : V) : Prop := ∀ a ∈ B, ∀ b ∈ B, q ‘ ⟨a,b⟩ₖ ∈ B
instance IsBinaryClosed.definable : ℒₛₑₜ-relation[V] IsBinaryClosed := by
  unfold IsBinaryClosed
  definability

noncomputable def binarySubsetHull (q H A : V) : V :=
  intersectionWithin H (sep (℘ H) (fun B ↦ A ⊆ B ∧ IsBinaryClosed q B) (by definability))

@[simp] theorem mem_binarySubsetHull {q H A x : V} : x ∈ binarySubsetHull q H A ↔
    x ∈ H ∧ ∀ B, B ⊆ H → A ⊆ B → IsBinaryClosed q B → x ∈ B := by
  simp only [binarySubsetHull, mem_intersectionWithin, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ ⟨h.1, fun B hBH hAB hB ↦ h.2 B ⟨hBH, hAB, hB⟩⟩,
    fun h ↦ ⟨h.1, fun B hB ↦ h.2 B hB.1 hB.2.1 hB.2.2⟩⟩

instance binarySubsetHull.definable : ℒₛₑₜ-function₃[V] binarySubsetHull := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K q H A ↦ ∀ x, x ∈ K ↔
      x ∈ H ∧ ∀ B, B ⊆ H → A ⊆ B → IsBinaryClosed q B → x ∈ B) := by definability
  apply hd.of_iff
  intro v
  change v 0 = binarySubsetHull (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_binarySubsetHull]

theorem binarySubsetHull_subset (q H A : V) : binarySubsetHull q H A ⊆ H :=
  fun x hx ↦ (mem_binarySubsetHull.mp hx).1

theorem subset_binarySubsetHull {q H A : V} (hA : A ⊆ H) : A ⊆ binarySubsetHull q H A :=
  fun x hx ↦ mem_binarySubsetHull.mpr ⟨hA x hx, fun B _ hAB _ ↦ hAB x hx⟩

theorem binarySubsetHull_least {q H A B : V} (hB : B ⊆ H) (hAB : A ⊆ B)
    (hClosed : IsBinaryClosed q B) : binarySubsetHull q H A ⊆ B :=
  fun x hx ↦ (mem_binarySubsetHull.mp hx).2 B hB hAB hClosed

theorem binarySubsetHull_closed {q H A : V} (hq : q ∈ H ^ (H ×ˢ H)) :
    IsBinaryClosed q (binarySubsetHull q H A) := by
  intro a ha b hb
  have haH := (mem_binarySubsetHull.mp ha).1
  have hbH := (mem_binarySubsetHull.mp hb).1
  refine mem_binarySubsetHull.mpr ⟨range_subset_of_mem_function hq _
    (value_mem_range hq (kpair_mem_iff.mpr ⟨haH,hbH⟩)), fun B hBH hAB hB ↦ ?_⟩
  exact hB a ((mem_binarySubsetHull.mp ha).2 B hBH hAB hB)
    b ((mem_binarySubsetHull.mp hb).2 B hBH hAB hB)

theorem binarySubsetHull_mono {q H A B : V} (hAB : A ⊆ B) :
    binarySubsetHull q H A ⊆ binarySubsetHull q H B := by
  intro x hx
  obtain ⟨hxH, hx⟩ := mem_binarySubsetHull.mp hx
  exact mem_binarySubsetHull.mpr ⟨hxH, fun K hKH hBK hK ↦ hx K hKH (subset_trans hAB hBK) hK⟩

/-- Closing a seed under one binary operation increases its size to at most
any infinite cardinal already bounding the seed. -/
theorem binarySubsetHull_cardLE (hAC : HasChoice V) {q H A ν : V}
    (hq : q ∈ H ^ (H ×ˢ H)) (hA : A ⊆ H) (hν : IsCardinal ν)
    (hων : (ω : V) ⊆ ν) (hSize : A ≤# ν) : binarySubsetHull q H A ≤# ν := by
  let Z := sep (℘ H) (fun B ↦ B ≤# ν) (by definability)
  let F : V → V := fun B ↦ B ∪ (q “ (B ×ˢ B))
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hF (B : V) (hB : B ∈ Z) : F B ∈ Z := by
    obtain ⟨hBP, hSize⟩ := mem_sep_iff.mp hB
    have hBH := mem_power_iff.mp hBP
    have hi := hAC.image_cardLE_of_subset hq (prod_subset_prod_of_subset hBH hBH)
    have hProd := (hSize.prod hSize).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun x hx ↦
      (mem_union_iff.mp hx).elim (hBH x) (image_subset_of_mem_function hq x)),
      hAC.union_cardLE_of_bound hν hων hSize (hi.trans hProd)⟩
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration F hFd
    (mem_sep_iff.mpr ⟨mem_power_iff.mpr hA, hSize⟩ : A ∈ Z) hF
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ Z :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hStep (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ f ‘ (succ n) := by
    rw [hfs n hn]
    exact subset_union_left _ _
  have hInc := subsetIncreasing_omega_of_successor hf hStep
  let K := ⋃ˢ range f
  have hKH : K ⊆ H := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).1 x hxB
  have hAK : A ⊆ K := hf0 ▸ subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)
  have hKSize : K ≤# ν := hAC.sUnion_cardLE_of_bound hν hων
    ((hAC.range_cardLE hf).trans (cardLE_of_subset hων))
    (fun B hB ↦ (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).2)
  have hKClosed : IsBinaryClosed q K := by
    intro a ha b hb
    obtain ⟨B, hB, haB⟩ := mem_sUnion_iff.mp ha
    obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
    have hn := (mem_of_mem_functions hf hnB).1
    have han : a ∈ f ‘ n := (value_eq_of_kpair_mem hf hnB).symm ▸ haB
    obtain ⟨E, hE, hbE⟩ := mem_sUnion_iff.mp hb
    obtain ⟨m, hmE⟩ := mem_range_iff.mp hE
    have hm := (mem_of_mem_functions hf hmE).1
    have hbm : b ∈ f ‘ m := (value_eq_of_kpair_mem hf hmE).symm ▸ hbE
    letI := IsOrdinal.nat hn
    letI := IsOrdinal.nat hm
    have hk : n ∪ m ∈ (ω : V) := by
      rcases IsOrdinal.subset_or_supset (α := n) (β := m) with h | h
      · exact (union_eq_iff_left.mpr h).symm ▸ hm
      · exact (union_eq_iff_right.mpr h).symm ▸ hn
    have hak := hInc.mono IsOrdinal.ω hn hk (subset_union_left _ _) a han
    have hbk := hInc.mono IsOrdinal.ω hm hk (subset_union_right _ _) b hbm
    have hp : ⟨a,b⟩ₖ ∈ (f ‘ (n ∪ m)) ×ˢ (f ‘ (n ∪ m)) := kpair_mem_iff.mpr ⟨hak,hbk⟩
    have hqim : q ‘ ⟨a,b⟩ₖ ∈ q “ ((f ‘ (n ∪ m)) ×ˢ (f ‘ (n ∪ m))) := by
      obtain ⟨c, _, hpc⟩ := exists_of_mem_function hq _ (kpair_mem_iff.mpr ⟨hKH a ha, hKH b hb⟩)
      exact (value_eq_of_kpair_mem hq hpc).symm ▸ mem_image_iff.mpr ⟨_, hp, hpc⟩
    refine mem_sUnion_iff.mpr ⟨f ‘ (succ (n ∪ m)), value_mem_range hf (ω_succ_closed hk), ?_⟩
    rw [hfs _ hk]
    exact mem_union_iff.mpr (Or.inr hqim)
  exact (cardLE_of_subset (binarySubsetHull_least hKH hAK hKClosed)).trans hKSize

end LO.FirstOrder.SetTheory
