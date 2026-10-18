module

public import Foundation.FirstOrder.SetTheory.BaireImagePrefixClosures
public import Foundation.FirstOrder.SetTheory.PerfectTree
public import Foundation.FirstOrder.SetTheory.SmallSubsets

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The part of a closed kernel in one finite Baire cylinder. -/
noncomputable def baireKernelCell (K p : V) : V :=
  K ∩ bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)

instance baireKernelCell.definable : ℒₛₑₜ-function₂[V] baireKernelCell := by
  unfold baireKernelCell
  definability

/-- Finite cylinders meeting the kernel. -/
noncomputable def baireKernelPrefixes (K : V) : V :=
  {p ∈ (denseSequencePrefixParameters : V); IsNonempty (baireKernelCell K p)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_baireKernelPrefixes {K p : V} :
    p ∈ baireKernelPrefixes K ↔ p ∈ (denseSequencePrefixParameters : V) ∧
      IsNonempty (baireKernelCell K p) := mem_sep_iff

instance baireKernelPrefixes.definable : ℒₛₑₜ-function₁[V] baireKernelPrefixes := by
  have hd : ℒₛₑₜ-relation[V] (fun D K ↦ ∀ p,
    p ∈ D ↔ p ∈ (denseSequencePrefixParameters : V) ∧ IsNonempty (baireKernelCell K p)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = baireKernelPrefixes (v 1) ↔ _
  simp only [mem_ext_iff, mem_baireKernelPrefixes]

/-- Strict extension of length-tagged prefixes. -/
def IsStrictBairePrefixExtension (p q : V) : Prop :=
  kpair.π₁ p ∈ kpair.π₁ q ∧ kpair.π₂ p ⊆ kpair.π₂ q

instance IsStrictBairePrefixExtension.definable :
    ℒₛₑₜ-relation[V] IsStrictBairePrefixExtension := by
  unfold IsStrictBairePrefixExtension
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem bairePrefixNeighborhood_antitone {c m n : V} (h : m ⊆ n) :
    bairePrefixNeighborhood c n ⊆ bairePrefixNeighborhood c m := by
  intro b hb
  obtain ⟨hb, hValues⟩ := mem_bairePrefixNeighborhood.mp hb
  exact mem_bairePrefixNeighborhood.mpr ⟨hb, fun i hi ↦ hValues i (h i hi)⟩

/-- Prefix neighborhoods can be required to have any prescribed minimum
length while refining an open neighborhood. -/
theorem bairePrefixNeighborhood_refines_open_long {c O N : V}
    (hO : O ∈ Topology.topology (baireSpace : V)) (hcO : c ∈ O)
    (hN : N ∈ (ω : V)) :
    ∃ n ∈ (ω : V), N ⊆ n ∧ bairePrefixNeighborhood c n ⊆ O := by
  obtain ⟨n, hn, hSub⟩ := bairePrefixNeighborhood_refines_open hO hcO
  rcases IsOrdinal.ω.trichotomy n hn N hN with hlt | heq | hgt
  · exact ⟨N, hN, subset_refl _, subset_trans
      (bairePrefixNeighborhood_antitone ((IsOrdinal.nat hN).transitive _ hlt)) hSub⟩
  · exact ⟨n, hn, heq ▸ subset_refl n, hSub⟩
  · exact ⟨n, hn, (IsOrdinal.nat hn).transitive _ hgt, hSub⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A longer initial segment of a member of a cylinder extends its label. -/
theorem strictBairePrefixExtension_of_mem {p c n : V}
    (hp : p ∈ (denseSequencePrefixParameters : V))
    (hc : c ∈ bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p))
    (hnat : n ∈ (ω : V)) (hn : kpair.π₁ p ∈ n) :
    IsStrictBairePrefixExtension p ⟨n, c ↾ n⟩ₖ := by
  obtain ⟨hcFun, hAgree⟩ := mem_bairePrefixNeighborhood.mp hc
  have hpFun := (mem_denseSequencePrefixParameters_iff.mp hp).2
  have hplen : kpair.π₁ p ∈ (ω : V) := by
    obtain ⟨m, hm, v, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
    simpa only [he, kpair.π₁_kpair] using hm
  refine ⟨by simpa only [kpair.π₁_kpair] using hn, ?_⟩
  simp only [kpair.π₂_kpair]
  intro z hz
  obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hpFun z hz)
  have hEq : c ‘ i = y := (hAgree i hi).trans (value_eq_of_kpair_mem hpFun hz)
  have hci : ⟨i, y⟩ₖ ∈ c := by
    obtain ⟨v, _, hiv⟩ := exists_of_mem_function hcFun i
      (IsOrdinal.ω.transitive _ hplen i hi)
    exact (value_eq_of_kpair_mem hcFun hiv).symm.trans hEq ▸ hiv
  have hnOrd : IsOrdinal n := IsOrdinal.nat hnat
  exact kpair_mem_restrict_iff.mpr ⟨hci, hnOrd.transitive _ hn i hi⟩

/-- An uncountable internal set contains two distinct points. -/
theorem exists_two_of_not_cardLE_omega {A : V} (hA : ¬ A ≤# (ω : V)) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
  have hNe : IsNonempty A := by
    by_contra h
    apply hA
    have hEmpty : A = ∅ := by
      apply subset_antisymm ?_ (empty_subset _)
      intro x hx
      exact False.elim (h ⟨x, hx⟩)
    rw [hEmpty]
    exact cardLE_empty _
  obtain ⟨x, hx⟩ := hNe
  by_contra h
  apply hA
  have hSub : A ⊆ ({x} : V) := by
    intro y hy
    by_contra hyn
    exact h ⟨x, hx, y, hy, fun he ↦ hyn (by simp only [mem_singleton_iff]; exact he.symm)⟩
  exact (cardLE_of_subset hSub).trans
    ((IsFinite.singleton x).cardLE_of_omega_subset (subset_refl _))


/-- An uncountable cylinder image admits two longer kernel cylinders with
disjoint images. Only Hausdorff separation and continuity are used. -/
theorem exists_baireKernel_split {f T K p : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hHaus : IsHausdorff T)
    (hp : p ∈ baireKernelPrefixes K)
    (hUncount : ¬ image f (baireKernelCell K p) ≤# (ω : V)) :
    ∃ q ∈ baireKernelPrefixes K, ∃ r ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p q ∧ IsStrictBairePrefixExtension p r ∧
      image f (baireKernelCell K q) ∩ image f (baireKernelCell K r) = ∅ := by
  obtain ⟨hp, _⟩ := mem_baireKernelPrefixes.mp hp
  have hlen : kpair.π₁ p ∈ (ω : V) := by
    obtain ⟨n, hn, v, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
    simpa only [he, kpair.π₁_kpair] using hn
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_two_of_not_cardLE_omega hUncount
  obtain ⟨a, ha, hax⟩ := mem_image_iff.mp hx
  obtain ⟨b, hb, hby⟩ := mem_image_iff.mp hy
  have hxT := (mem_of_mem_functions hf.1 hax).2
  have hyT := (mem_of_mem_functions hf.1 hby).2
  obtain ⟨U, hU, hxU, W, hW, hyW, hUW⟩ := hHaus.exists_disjoint_open hxT hyT hxy
  obtain ⟨haK, haP⟩ := mem_inter_iff.mp ha
  obtain ⟨hbK, hbP⟩ := mem_inter_iff.mp hb
  have haB := (mem_bairePrefixNeighborhood.mp haP).1
  have hbB := (mem_bairePrefixNeighborhood.mp hbP).1
  have haPre : a ∈ filterPreimage f (Topology.space (baireSpace : V)) U :=
    mem_filterPreimage.mpr ⟨by rwa [baireSpace_carrier_eq],
      (value_eq_of_kpair_mem hf.1 hax).symm ▸ hxU⟩
  have hbPre : b ∈ filterPreimage f (Topology.space (baireSpace : V)) W :=
    mem_filterPreimage.mpr ⟨by rwa [baireSpace_carrier_eq],
      (value_eq_of_kpair_mem hf.1 hby).symm ▸ hyW⟩
  obtain ⟨n, hn, hBoundN, hN⟩ := bairePrefixNeighborhood_refines_open_long
    (hf.2 U hU) haPre (ω_succ_closed hlen)
  obtain ⟨m, hm, hBoundM, hM⟩ := bairePrefixNeighborhood_refines_open_long
    (hf.2 W hW) hbPre (ω_succ_closed hlen)
  let q : V := ⟨n, a ↾ n⟩ₖ
  let r : V := ⟨m, b ↾ m⟩ₖ
  have hq : q ∈ (denseSequencePrefixParameters : V) :=
    kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset haB (IsOrdinal.ω.transitive _ hn)⟩
  have hr : r ∈ (denseSequencePrefixParameters : V) :=
    kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hm, restrict_mem_function_of_subset hbB (IsOrdinal.ω.transitive _ hm)⟩
  have hCq : baireKernelCell K q = K ∩ bairePrefixNeighborhood a n := by
    simp only [baireKernelCell, q, kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter haB hn]
  have hCr : baireKernelCell K r = K ∩ bairePrefixNeighborhood b m := by
    simp only [baireKernelCell, r, kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter hbB hm]
  refine ⟨q, mem_baireKernelPrefixes.mpr ⟨hq, ?_⟩,
    r, mem_baireKernelPrefixes.mpr ⟨hr, ?_⟩,
    strictBairePrefixExtension_of_mem hp haP hn (hBoundN _ (mem_succ_self _)),
    strictBairePrefixExtension_of_mem hp hbP hm (hBoundM _ (mem_succ_self _)), ?_⟩
  · rw [hCq]
    exact ⟨a, mem_inter_iff.mpr ⟨haK, mem_bairePrefixNeighborhood.mpr ⟨haB, fun _ _ ↦ rfl⟩⟩⟩
  · rw [hCr]
    exact ⟨b, mem_inter_iff.mpr ⟨hbK, mem_bairePrefixNeighborhood.mpr ⟨hbB, fun _ _ ↦ rfl⟩⟩⟩
  · apply subset_empty_iff_eq_empty.mp
    intro z hz
    obtain ⟨hzL, hzR⟩ := mem_inter_iff.mp hz
    obtain ⟨u, hu, huz⟩ := mem_image_iff.mp hzL
    obtain ⟨v, hv, hvz⟩ := mem_image_iff.mp hzR
    rw [hCq] at hu
    rw [hCr] at hv
    have hzU := (mem_filterPreimage.mp (hN u (mem_inter_iff.mp hu).2)).2
    have hzW := (mem_filterPreimage.mp (hM v (mem_inter_iff.mp hv).2)).2
    rw [value_eq_of_kpair_mem hf.1 huz] at hzU
    rw [value_eq_of_kpair_mem hf.1 hvz] at hzW
    have hzBoth : z ∈ U ∩ W := mem_inter_iff.mpr ⟨hzU, hzW⟩
    exact hUW ▸ hzBoth

/-- All binary splittings can be selected by least countable codes. The
selector is one internal function, and does not require dependent choice. -/
theorem exists_baireKernel_splitSelector {f T K : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hHaus : IsHausdorff T)
    (hThick : ∀ p ∈ baireKernelPrefixes K, ¬ image f (baireKernelCell K p) ≤# (ω : V)) :
    ∃ s ∈ ((baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K)) ^ (baireKernelPrefixes K),
      ∀ p ∈ baireKernelPrefixes K,
        IsStrictBairePrefixExtension p (kpair.π₁ (s ‘ p)) ∧
        IsStrictBairePrefixExtension p (kpair.π₂ (s ‘ p)) ∧
        image f (baireKernelCell K (kpair.π₁ (s ‘ p))) ∩
          image f (baireKernelCell K (kpair.π₂ (s ‘ p))) = ∅ := by
  have hCount : baireKernelPrefixes K ≤# (ω : V) :=
    (cardLE_of_subset (sep_subset : baireKernelPrefixes K ⊆ _)).trans
      denseSequencePrefixParameters_cardLE_omega
  obtain ⟨e, he, hei⟩ := prod_cardLE_omega_of_cardLE_omega hCount hCount
  let R : V → V → Prop := fun p q ↦
    IsStrictBairePrefixExtension p (kpair.π₁ q) ∧
    IsStrictBairePrefixExtension p (kpair.π₂ q) ∧
    image f (baireKernelCell K (kpair.π₁ q)) ∩ image f (baireKernelCell K (kpair.π₂ q)) = ∅
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  apply exists_leastCodeSelector he hei hR
  intro p hp
  obtain ⟨q, hq, r, hr, hExtQ, hExtR, hDisj⟩ :=
    exists_baireKernel_split hf hHaus hp (hThick p hp)
  exact ⟨⟨q, r⟩ₖ, kpair_mem_iff.mpr ⟨hq, hr⟩, by
    simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using ⟨hExtQ, hExtR, hDisj⟩⟩

end LO.FirstOrder.SetTheory

