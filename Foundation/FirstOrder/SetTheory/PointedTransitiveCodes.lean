module

public import Foundation.FirstOrder.SetTheory.TransitiveClassRigidity
public import Foundation.FirstOrder.SetTheory.Ordinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A domain, a binary relation on the ambient bound, and a distinguished
point. Keeping the domain records isolated points as well as relation edges. -/
noncomputable def pointedRelationCodes (lam : V) : V :=
  ℘ lam ×ˢ (℘ (lam ×ˢ lam) ×ˢ lam)

instance pointedRelationCodes.definable : ℒₛₑₜ-function₁[V] pointedRelationCodes := by
  unfold pointedRelationCodes
  definability

/-- A pointed relation code presents a point of a transitive set.
The presentation is existential, not a chosen collapse or well-ordering. -/
def IsPointedTransitiveCode (c x : V) : Prop :=
  ∃ T f, IsTransitive T ∧
    IsOrderIso (kpair.π₁ (kpair.π₂ c)) (kpair.π₁ c) (IsOrdinal.memRelOn T) T f ∧
    kpair.π₂ (kpair.π₂ c) ∈ kpair.π₁ c ∧ f ‘ (kpair.π₂ (kpair.π₂ c)) = x

instance IsPointedTransitiveCode.definable : ℒₛₑₜ-relation[V] IsPointedTransitiveCode := by
  unfold IsPointedTransitiveCode
  definability

/-- The set of all bounded codes of x. No representative is selected. -/
noncomputable def pointedTransitiveCodeSet (lam x : V) : V :=
  {c ∈ pointedRelationCodes lam; IsPointedTransitiveCode c x}

instance pointedTransitiveCodeSet.definable : ℒₛₑₜ-function₂[V] pointedTransitiveCodeSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y lam x ↦ ∀ c,
      c ∈ Y ↔ c ∈ pointedRelationCodes lam ∧ IsPointedTransitiveCode c x) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, pointedTransitiveCodeSet, mem_sep_iff]
  rfl

@[simp] theorem mem_pointedTransitiveCodeSet {lam x c : V} :
    c ∈ pointedTransitiveCodeSet lam x ↔
      c ∈ pointedRelationCodes lam ∧ IsPointedTransitiveCode c x := mem_sep_iff

theorem pointedTransitiveCodeSet_subset (lam x : V) :
    pointedTransitiveCodeSet lam x ⊆ pointedRelationCodes lam := sep_subset

/-- A small transitive carrier supplies a pointed code even if its point
has no incident membership edges. -/
theorem pointedTransitiveCodeSet_nonempty {lam x T : V}
    (hT : IsTransitive T) (hx : x ∈ T) (hSmall : T ≤# lam) :
    IsNonempty (pointedTransitiveCodeSet lam x) := by
  obtain ⟨e, he, heInj⟩ := hSmall
  let D := range e
  let f := inverse e
  have hD : D ⊆ lam := range_subset_of_mem_function he
  have hf : f ∈ T ^ D := inverse_mem_function_of_mem_function_of_injective he heInj
  have hfInj : Injective f := inverse_injective_of_mem_function he
  have hfRange : range f = T := by
    simp only [f, range_inverse, domain_eq_of_mem_function he]
  let R : V := {p ∈ D ×ˢ D; f ‘ (kpair.π₁ p) ∈ f ‘ (kpair.π₂ p)}
  have hR : R ⊆ lam ×ˢ lam := subset_trans sep_subset
    (prod_subset_prod_of_subset hD hD)
  have hIso : IsOrderIso R D (IsOrdinal.memRelOn T) T f := by
    refine ⟨hf, hfInj, hfRange, ?_⟩
    intro a ha b hb
    have hfa := range_subset_of_mem_function hf _ (value_mem_range hf ha)
    have hfb := range_subset_of_mem_function hf _ (value_mem_range hf hb)
    simp only [R, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair,
      IsOrdinal.kpair_mem_memRelOn_iff, ha, hb, hfa, hfb, true_and, and_self]
  have hd : e ‘ x ∈ D := value_mem_range he hx
  have hPoint : f ‘ (e ‘ x) = x := by
    obtain ⟨d, _, hxd⟩ := exists_of_mem_function he x hx
    rw [value_eq_of_kpair_mem he hxd]
    exact value_eq_of_kpair_mem hf (kpair_mem_inverse_iff.mpr hxd)
  let c := ⟨D, ⟨R, e ‘ x⟩ₖ⟩ₖ
  have hc : c ∈ pointedRelationCodes lam := by
    exact kpair_mem_iff.mpr ⟨mem_power_iff.mpr hD,
      kpair_mem_iff.mpr ⟨mem_power_iff.mpr hR, hD _ hd⟩⟩
  refine ⟨c, mem_pointedTransitiveCodeSet.mpr ⟨hc, ?_⟩⟩
  simp only [IsPointedTransitiveCode, c, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨T, f, hT, hIso, hd, hPoint⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- A single pointed code cannot present two different transitive points.
This is internal membership rigidity, not external well-founded recursion. -/
theorem IsPointedTransitiveCode.unique {c x y : V}
    (hx : IsPointedTransitiveCode c x) (hy : IsPointedTransitiveCode c y) : x = y := by
  obtain ⟨T, f, hT, hf, hd, hfx⟩ := hx
  obtain ⟨U, g, hU, hg, _, hgy⟩ := hy
  let k := compose (inverse f) g
  have hk : IsOrderIso (IsOrdinal.memRelOn T) T (IsOrdinal.memRelOn U) U k :=
    hf.inv.comp hg
  have hMap (z : V) (hz : z ∈ T) : k ‘ z ∈ U :=
    range_subset_of_mem_function hk.mem_function _ (value_mem_range hk.mem_function hz)
  have hOnto : ∀ z : V, z ∈ U → ∃ w : V, w ∈ T ∧ k ‘ w = z := by
    intro z hz
    obtain ⟨w, hwz⟩ := mem_range_iff.mp (hk.range_eq.symm ▸ hz)
    exact ⟨w, (mem_of_mem_functions hk.mem_function hwz).1,
      value_eq_of_kpair_mem hk.mem_function hwz⟩
  have hMem : ∀ a : V, a ∈ T → ∀ b : V, b ∈ T → (a ∈ b ↔ k ‘ a ∈ k ‘ b) := by
    intro a ha b hb
    simpa only [IsOrdinal.kpair_mem_memRelOn_iff, ha, hb, hMap a ha, hMap b hb,
      true_and] using hk.rel_iff ha hb
  have hId := transitiveClass_map_eq_self
    (fun z : V ↦ z ∈ T) (fun z : V ↦ z ∈ U) (fun z : V ↦ k ‘ z)
    (by definability) (by definability)
    (fun a ha b hb ↦ hT.transitive a ha b hb)
    (fun a ha b hb ↦ hU.transitive a ha b hb) hMap hOnto hMem
  obtain ⟨z, hz, hdz⟩ := exists_of_mem_function hf.mem_function _ hd
  have hfVal : f ‘ (kpair.π₂ (kpair.π₂ c)) = z := value_eq_of_kpair_mem hf.mem_function hdz
  have hInv : (inverse f) ‘ z = kpair.π₂ (kpair.π₂ c) :=
    value_eq_of_kpair_mem hf.inv.mem_function (kpair_mem_inverse_iff.mpr hdz)
  have hkVal := hId z hz
  change k ‘ z = z at hkVal
  rw [show k ‘ z = g ‘ ((inverse f) ‘ z) from
    value_compose_eq hf.inv.mem_function hg.mem_function hz, hInv] at hkVal
  exact hfx.symm.trans (hfVal.trans (hkVal.symm.trans hgy))

/-- Scott's all-codes injection: local small transitive presentations give
one definable injection into a power set, without choosing presentations. -/
theorem cardLE_power_pointedRelationCodes {X lam : V}
    (hCover : ∀ x ∈ X, ∃ T, IsTransitive T ∧ x ∈ T ∧ T ≤# lam) :
    X ≤# ℘ (pointedRelationCodes lam) := by
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    X (℘ (pointedRelationCodes lam)) (pointedTransitiveCodeSet lam)
    (by definability)
    (fun x _ ↦ mem_power_iff.mpr (pointedTransitiveCodeSet_subset lam x))
  refine ⟨f, hf, ?_⟩
  intro x y S hxS hyS
  have hx := (mem_of_mem_functions hf hxS).1
  have hy := (mem_of_mem_functions hf hyS).1
  have hEq : pointedTransitiveCodeSet lam x = pointedTransitiveCodeSet lam y :=
    ((hGraph x hx S).mp hxS).symm.trans ((hGraph y hy S).mp hyS)
  obtain ⟨T, hT, hxT, hSmall⟩ := hCover x hx
  obtain ⟨c, hc⟩ := pointedTransitiveCodeSet_nonempty hT hxT hSmall
  have hc' : c ∈ pointedTransitiveCodeSet lam y := hEq ▸ hc
  exact (mem_pointedTransitiveCodeSet.mp hc).2.unique (mem_pointedTransitiveCodeSet.mp hc').2

end LO.FirstOrder.SetTheory

