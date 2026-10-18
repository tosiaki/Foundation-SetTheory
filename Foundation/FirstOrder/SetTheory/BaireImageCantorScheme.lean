module

public import Foundation.FirstOrder.SetTheory.BaireImageSplitting
public import Foundation.FirstOrder.SetTheory.BairePrefixLimits
public import Foundation.FirstOrder.SetTheory.BaireSchemeBranches
public import Foundation.FirstOrder.SetTheory.CantorPrefixNeighborhood
public import Foundation.FirstOrder.SetTheory.ContinuousMapOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem baireKernelPrefix_length_mem {K p : V} (hp : p ∈ baireKernelPrefixes K) :
    kpair.π₁ p ∈ (ω : V) := by
  obtain ⟨n, hn, c, _, he⟩ := mem_prod_iff.mp
    (mem_denseSequencePrefixParameters_iff.mp (mem_baireKernelPrefixes.mp hp).1).1
  simpa only [he, kpair.π₁_kpair] using hn

private theorem binaryKernelSchemeNode_strict {K F r c n : V}
    (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ)))
    (hn : n ∈ (ω : V)) :
    IsStrictBairePrefixExtension (binarySchemeNode F r c n)
      (binarySchemeNode F r c (succ n)) := by
  have hh := hStrict n hn _ (binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := c) hn)
  rw [binarySchemeNode_succ F r c hn]
  by_cases hi : c ‘ n = 0
  · simpa only [binaryPairChild, if_pos hi] using hh.1
  · simpa only [binaryPairChild, if_neg hi] using hh.2

private theorem binaryKernelSchemeNode_long {K F r c : V}
    (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) :
    ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (binarySchemeNode F r c n) := by
  letI := binarySchemeNode_definable (V := V) F r
  apply naturalNumber_induction
    (fun n ↦ n ⊆ kpair.π₁ (binarySchemeNode F r c n)) (by definability)
  · exact empty_subset _
  · intro n hn ih
    have hNode (m : V) (hm : m ∈ (ω : V)) :=
      binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := c) hm
    have hStep := binaryKernelSchemeNode_strict hr hF hStrict (c := c) hn
    letI : IsOrdinal n := IsOrdinal.nat hn
    letI : IsOrdinal (kpair.π₁ (binarySchemeNode F r c n)) :=
      IsOrdinal.nat (baireKernelPrefix_length_mem (hNode n hn))
    have hNextOrd := IsOrdinal.nat
      (baireKernelPrefix_length_mem (hNode (succ n) (ω_succ_closed hn)))
    letI : IsOrdinal (kpair.π₁ (binarySchemeNode F r c (succ n))) := hNextOrd
    have hnNext : n ∈ kpair.π₁ (binarySchemeNode F r c (succ n)) := by
      rcases IsOrdinal.subset_iff.mp ih with he | hlt
      · have hh := hStep.1
        rwa [← he] at hh
      · exact hNextOrd.transitive _ hStep.1 _ hlt
    exact IsOrdinal.succ_subset_of_mem hnNext

private theorem existsUnique_baireKernel_schemePoint {K F r c : V}
    (hK : IsClosed (baireSpace : V) K) (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) :
    ∃! a, a ∈ K ∧ ∀ n ∈ (ω : V), kpair.π₂ (binarySchemeNode F r c n) ⊆ a := by
  obtain ⟨b, hb, hVal⟩ := exists_binarySchemeBranch F r (baireKernelPrefixes K) c hr hF
  have hbP : b ∈ (denseSequencePrefixParameters : V) ^ (ω : V) :=
    mem_function_of_mem_function_of_subset hb (fun p hp ↦ (mem_baireKernelPrefixes.mp hp).1)
  have hLongB : ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (b ‘ n) := by
    intro n hn
    rw [hVal n hn]
    exact binaryKernelSchemeNode_long hr hF hStrict n hn
  obtain ⟨a, ha, hExt, hOnly⟩ := exists_bairePoint_of_increasing_prefixes hbP (by
    intro n hn
    rw [hVal n hn, hVal _ (ω_succ_closed hn)]
    exact (binaryKernelSchemeNode_strict hr hF hStrict (c := c) hn).2) hLongB
  have haK : a ∈ K := hK.mem_of_bairePrefix_meets hbP hLongB ha hExt (by
    intro n hn
    rw [hVal n hn]
    exact (mem_baireKernelPrefixes.mp
      (binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := c) hn)).2)
  refine ExistsUnique.intro a ⟨haK, ?_⟩ ?_
  · intro n hn
    simpa only [hVal n hn] using hExt n hn
  · intro d hd
    have hdB : d ∈ (ω : V) ^ (ω : V) := by
      simpa only [baireSpace_carrier_eq] using hK.subset_space d hd.1
    apply hOnly d hdB
    intro n hn
    simpa only [hVal n hn] using hd.2 n hn

/-- Strict, active prefix splitting determines a continuous Baire point on
every binary branch. Unique prefix limits assemble the map without choice. -/
theorem exists_continuous_baireKernel_schemeMap {K F r : V}
    (hK : IsClosed (baireSpace : V) K) (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) :
    ∃ h, IsContinuousMap h (cantorSpace : V) (baireSpace : V) ∧
      ∀ c ∈ (2 : V) ^ (ω : V), ∀ n ∈ (ω : V),
        h ‘ c ∈ baireKernelCell K (binarySchemeNode F r c n) := by
  letI := binarySchemeNode_definable (V := V) F r
  have hNode (c n : V) (hn : n ∈ (ω : V)) :
      binarySchemeNode F r c n ∈ baireKernelPrefixes K :=
    binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF hn
  have hLong (c : V) := binaryKernelSchemeNode_long hr hF hStrict (c := c)
  let R : V → V → Prop := fun c a ↦ a ∈ K ∧ ∀ n ∈ (ω : V),
    kpair.π₂ (binarySchemeNode F r c n) ⊆ a
  have hR : ℒₛₑₜ-relation[V] R := by
    change ℒₛₑₜ-relation[V] (fun c a ↦ a ∈ K ∧ ∀ n ∈ (ω : V),
      kpair.π₂ (binarySchemeNode F r c n) ⊆ a)
    apply Language.Definable.and
    · definability
    · apply Language.Definable.all
      apply Language.Definable.imp
      · definability
      · apply Language.DefinableRel.comp (P := fun x y : V ↦ x ⊆ y)
        · exact Language.DefinableFunction₁.comp (F := kpair.π₂)
            (Language.DefinableFunction₂.comp (F := binarySchemeNode F r)
              (by definability) (by definability))
        · definability
  letI : ℒₛₑₜ-relation[V] R := hR
  have hUnique : ∀ c ∈ (2 : V) ^ (ω : V), ∃! a, R c a := by
    intro c _hc
    exact existsUnique_baireKernel_schemePoint hK hr hF hStrict
  letI : ℒₛₑₜ-predicate[V] (fun q ↦ R (kpair.π₁ q) (kpair.π₂ q)) :=
    Language.DefinableRel.comp (P := R) (by definability) (by definability)
  let h : V := {q ∈ ((2 : V) ^ (ω : V)) ×ˢ K; R (kpair.π₁ q) (kpair.π₂ q)}
  have hPair {c a : V} (hc : c ∈ (2 : V) ^ (ω : V)) :
      ⟨c, a⟩ₖ ∈ h ↔ R c a := by
    simp only [h, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨⟨hc, hh.1⟩, hh⟩⟩
  have hh : h ∈ K ^ ((2 : V) ^ (ω : V)) := by
    apply mem_function.intro sep_subset
    intro c hc
    obtain ⟨a, ha, hOnly⟩ := hUnique c hc
    exact ⟨a, (hPair hc).mpr ha, fun d hd ↦ hOnly d ((hPair hc).mp hd)⟩
  have hValue (c : V) (hc : c ∈ (2 : V) ^ (ω : V)) : R c (h ‘ c) := by
    obtain ⟨a, _, hca⟩ := exists_of_mem_function hh c hc
    exact (value_eq_of_kpair_mem hh hca).symm ▸ (hPair hc).mp hca
  have hFull (c : V) (hc : c ∈ (2 : V) ^ (ω : V)) : h ‘ c ∈ (ω : V) ^ (ω : V) := by
    simpa only [baireSpace_carrier_eq] using hK.subset_space _ (hValue c hc).1
  have hFun : h ∈ (Topology.space (baireSpace : V)) ^ (Topology.space (cantorSpace : V)) := by
    rw [cantorSpace_carrier_eq]
    exact mem_function_of_mem_function_of_subset hh hK.subset_space
  have hAgree {c d n : V} (hc : c ∈ (2 : V) ^ (ω : V))
      (hd : d ∈ (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V))
      (hcd : ∀ i ∈ n, d ‘ i = c ‘ i) : ∀ i ∈ n, (h ‘ d) ‘ i = (h ‘ c) ‘ i := by
    have heq := binarySchemeNode_eq_of_prefix F r hn hcd
    have hBody := (mem_denseSequencePrefixParameters_iff.mp
      (mem_baireKernelPrefixes.mp (hNode c n hn)).1).2
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hBody i (hLong c n hn i hi)
    have hdi : ⟨i, y⟩ₖ ∈ h ‘ d := (hValue d hd).2 n hn _ (heq.symm ▸ hiy)
    have hci : ⟨i, y⟩ₖ ∈ h ‘ c := (hValue c hc).2 n hn _ hiy
    exact (value_eq_of_kpair_mem (hFull d hd) hdi).trans
      (value_eq_of_kpair_mem (hFull c hc) hci).symm
  have hCont : IsContinuousMap h (cantorSpace : V) (baireSpace : V) := by
    refine ⟨hFun, ?_⟩
    intro O hO
    apply cantorSpace_isTopologicalSpace.basisTopology_subset
      (B := Topology.topology (cantorSpace : V)) (subset_refl _)
    refine mem_basisTopology_iff.mpr ⟨fun c hc ↦ (mem_filterPreimage.mp hc).1, ?_⟩
    intro c hc
    obtain ⟨hcS, hcO⟩ := mem_filterPreimage.mp hc
    have hcB : c ∈ (2 : V) ^ (ω : V) := by rwa [← cantorSpace_carrier_eq]
    obtain ⟨n, hn, hSub⟩ := bairePrefixNeighborhood_refines_open hO hcO
    refine ⟨cantorPrefixNeighborhood c n, cantorPrefixNeighborhood_open hcB hn,
      mem_cantorPrefixNeighborhood.mpr ⟨hcB, fun _ _ ↦ rfl⟩, ?_⟩
    intro d hd
    obtain ⟨hdB, hdc⟩ := mem_cantorPrefixNeighborhood.mp hd
    refine mem_filterPreimage.mpr ⟨by rwa [cantorSpace_carrier_eq], hSub _ ?_⟩
    exact mem_bairePrefixNeighborhood.mpr ⟨hFull d hdB, hAgree hcB hdB hn hdc⟩
  refine ⟨h, hCont, ?_⟩
  intro c hc n hn
  exact mem_inter_iff.mpr ⟨(hValue c hc).1,
    mem_bairePrefixNeighborhood_of_prefix_subset
      (mem_baireKernelPrefixes.mp (hNode c n hn)).1 (hFull c hc) ((hValue c hc).2 n hn)⟩

private theorem binaryKernelBranches_eq_of_common_image {K F r f c b x : V}
    (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hDisjoint : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      image f (baireKernelCell K (kpair.π₁ (F ‘ ⟨n, p⟩ₖ))) ∩
        image f (baireKernelCell K (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) = ∅)
    (hc : c ∈ (2 : V) ^ (ω : V)) (hb : b ∈ (2 : V) ^ (ω : V))
    (hxc : ∀ n ∈ (ω : V), x ∈ image f (baireKernelCell K (binarySchemeNode F r c n)))
    (hxb : ∀ n ∈ (ω : V), x ∈ image f (baireKernelCell K (binarySchemeNode F r b n))) :
    c = b := by
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ n, c ‘ i = b ‘ i := by
    apply naturalNumber_induction (fun n ↦ ∀ i ∈ n, c ‘ i = b ‘ i) (by definability)
    · intro i hi
      exact False.elim (not_mem_empty hi)
    · intro n hn ih
      have hDigit : c ‘ n = b ‘ n := by
        by_contra hne
        have hNode := binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := b) hn
        have hDisj : image f (baireKernelCell K (binarySchemeNode F r c (succ n))) ∩
            image f (baireKernelCell K (binarySchemeNode F r b (succ n))) = ∅ := by
          rw [binarySchemeNode_succ F r c hn, binarySchemeNode_succ F r b hn,
            binarySchemeNode_eq_of_prefix F r hn ih]
          have hLeft := range_subset_of_mem_function hc _ (value_mem_range hc hn)
          have hRight := range_subset_of_mem_function hb _ (value_mem_range hb hn)
          rcases (mem_two_iff _).mp hLeft with hLeft | hLeft <;>
            rcases (mem_two_iff _).mp hRight with hRight | hRight
          · exact False.elim (hne (hLeft.trans hRight.symm))
          · simpa only [hLeft, hRight, binaryPairChild_zero, binaryPairChild_one] using hDisjoint n hn _ hNode
          · simpa only [hLeft, hRight, binaryPairChild_zero, binaryPairChild_one, inter_comm] using hDisjoint n hn _ hNode
          · exact False.elim (hne (hLeft.trans hRight.symm))
        have hxBoth := mem_inter_iff.mpr
          ⟨hxc (succ n) (ω_succ_closed hn), hxb (succ n) (ω_succ_closed hn)⟩
        rw [hDisj] at hxBoth
        exact not_mem_empty hxBoth
      intro i hi
      rcases mem_succ_iff.mp hi with rfl | hi
      · exact hDigit
      · exact ih i hi
  apply function_ext hc hb
  intro n hn y _ hny
  have hEq := hAll (succ n) (ω_succ_closed hn) n (mem_succ_self n)
  obtain ⟨z, _, hnz⟩ := exists_of_mem_function hb n hn
  have hzy : z = y := (value_eq_of_kpair_mem hb hnz).symm.trans
    (hEq.symm.trans (value_eq_of_kpair_mem hc hny))
  exact hzy ▸ hnz

/-- A closed kernel with uncountable image in every active cylinder yields
a continuous injection of Cantor space into the original Baire image.
Least-code splitting and unique prefix limits require no internal choice. -/
theorem IsContinuousMap.exists_cantor_injection_of_thick_kernel {f T K : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hHaus : IsHausdorff T)
    (hK : IsClosed (baireSpace : V) K) (hNonemptyK : IsNonempty K)
    (hThick : ∀ p ∈ baireKernelPrefixes K,
      ¬ image f (baireKernelCell K p) ≤# (ω : V)) :
    ∃ g, IsContinuousMap g (cantorSpace : V) T ∧ Injective g ∧ range g ⊆ range f := by
  obtain ⟨s, hs, hSplit⟩ := exists_baireKernel_splitSelector hf hHaus hThick
  obtain ⟨F, hF, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    ((ω : V) ×ˢ baireKernelPrefixes K) ((baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (fun q ↦ s ‘ (kpair.π₂ q)) (by definability) (by
      intro q hq
      obtain ⟨n, _, p, hp, rfl⟩ := mem_prod_iff.mp hq
      simpa only [kpair.π₂_kpair] using range_subset_of_mem_function hs _ (value_mem_range hs hp))
  have hFValue (n : V) (hn : n ∈ (ω : V)) (p : V) (hp : p ∈ baireKernelPrefixes K) :
      F ‘ ⟨n, p⟩ₖ = s ‘ p := by
    simpa only [kpair.π₂_kpair] using value_eq_of_kpair_mem hF
      ((hGraph _ (kpair_mem_iff.mpr ⟨hn, hp⟩) _).mpr rfl)
  have hFActive (n : V) (hn : n ∈ (ω : V)) (p : V) (hp : p ∈ baireKernelPrefixes K) :
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K) :=
    range_subset_of_mem_function hF _ (value_mem_range hF (kpair_mem_iff.mpr ⟨hn, hp⟩))
  have hRoot : (baireSchemeRoot : V) ∈ baireKernelPrefixes K := by
    obtain ⟨a, ha⟩ := hNonemptyK
    have haB : a ∈ (ω : V) ^ (ω : V) := by
      simpa only [baireSpace_carrier_eq] using hK.subset_space a ha
    refine mem_baireKernelPrefixes.mpr ⟨baireSchemeRoot_mem, a, mem_inter_iff.mpr ⟨ha, ?_⟩⟩
    simp only [baireSchemeRoot, kpair.π₁_kpair, kpair.π₂_kpair, mem_bairePrefixNeighborhood]
    exact ⟨haB, fun i hi ↦ False.elim (not_mem_empty hi)⟩
  obtain ⟨h, hCont, hCell⟩ := exists_continuous_baireKernel_schemeMap hK hRoot hFActive (by
    intro n hn p hp
    rw [hFValue n hn p hp]
    exact ⟨(hSplit p hp).1, (hSplit p hp).2.1⟩)
  have hg := hCont.comp hf
  refine ⟨compose h f, hg, ?_, ?_⟩
  · intro c b x hcx hbx
    have hcS := (mem_of_mem_functions hg.1 hcx).1
    have hbS := (mem_of_mem_functions hg.1 hbx).1
    have hc : c ∈ (2 : V) ^ (ω : V) := by rwa [← cantorSpace_carrier_eq]
    have hb : b ∈ (2 : V) ^ (ω : V) := by rwa [← cantorSpace_carrier_eq]
    obtain ⟨a, hca, hax⟩ := kpair_mem_compose_iff.mp hcx
    obtain ⟨d, hbd, hdx⟩ := kpair_mem_compose_iff.mp hbx
    rw [← value_eq_of_kpair_mem hCont.1 hca] at hax
    rw [← value_eq_of_kpair_mem hCont.1 hbd] at hdx
    apply binaryKernelBranches_eq_of_common_image hRoot hFActive ?_ hc hb
      (fun n hn ↦ mem_image_iff.mpr ⟨h ‘ c, hCell c hc n hn, hax⟩)
      (fun n hn ↦ mem_image_iff.mpr ⟨h ‘ b, hCell b hb n hn, hdx⟩)
    intro n hn p hp
    rw [hFValue n hn p hp]
    exact (hSplit p hp).2.2
  · intro x hx
    obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    obtain ⟨a, _, hax⟩ := kpair_mem_compose_iff.mp hcx
    exact mem_range_iff.mpr ⟨a, hax⟩

end LO.FirstOrder.SetTheory
