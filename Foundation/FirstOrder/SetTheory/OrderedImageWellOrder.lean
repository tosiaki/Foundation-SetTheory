module

public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A least code in one fiber, expressed using only bounds supplied by
the code domain. This predicate is meaningful even on malformed raw data. -/
def IsLeastFiberCode (R D f c y : V) : Prop :=
  c ∈ D ∧ ⟨c,y⟩ₖ ∈ f ∧
    ∀ z ∈ D, ⟨z,y⟩ₖ ∈ f → z = c ∨ ⟨c,z⟩ₖ ∈ R

instance IsLeastFiberCode.definable : ℒₛₑₜ-relation₅[V] (IsLeastFiberCode : V → V → V → V → V → Prop) := by
  unfold IsLeastFiberCode
  definability

/-- Compare distinct outputs by their least codes. No validity guard is
part of the definition: well-order assumptions enter only its theorems. -/
def orderedImageLt (R D f x y : V) : Prop :=
  ∃ c ∈ D, ∃ d ∈ D, IsLeastFiberCode R D f c x ∧
    IsLeastFiberCode R D f d y ∧ ⟨c,d⟩ₖ ∈ R

instance orderedImageLt.definable : ℒₛₑₜ-relation₅[V] (orderedImageLt : V → V → V → V → V → Prop) := by
  unfold orderedImageLt
  definability

/-- A native graph selecting the least point of every nonempty fiber.
Separation constructs the whole graph without any choice axiom. -/
noncomputable def leastFiberCodeGraph (R D f : V) : V :=
  {p ∈ range f ×ˢ D ; IsLeastFiberCode R D f (kpair.π₂ p) (kpair.π₁ p)}

@[simp] theorem kpair_mem_leastFiberCodeGraph {R D f y c : V} :
    ⟨y,c⟩ₖ ∈ leastFiberCodeGraph R D f ↔
      y ∈ range f ∧ IsLeastFiberCode R D f c y := by
  simp only [leastFiberCodeGraph,mem_sep_iff,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

instance leastFiberCodeGraph.definable : ℒₛₑₜ-function₃[V] (leastFiberCodeGraph : V → V → V → V) := by
  have h : ℒₛₑₜ-relation₄[V] (fun S R D f : V ↦ ∀ p, p ∈ S ↔
    p ∈ range f ×ˢ D ∧ IsLeastFiberCode R D f (kpair.π₂ p) (kpair.π₁ p)) := by definability
  apply h.of_iff
  intro e
  change e 0 = leastFiberCodeGraph (e 1) (e 2) (e 3) ↔ _
  simp only [mem_ext_iff,leastFiberCodeGraph,mem_sep_iff]

/-- Push a raw code order to the outputs, keeping exactly one least code
per output when the code relation is a well-order. -/
noncomputable def orderedImageOrder (R D f : V) : V :=
  {p ∈ range f ×ˢ range f ; orderedImageLt R D f (kpair.π₁ p) (kpair.π₂ p)}

@[simp] theorem kpair_mem_orderedImageOrder {R D f x y : V} :
    ⟨x,y⟩ₖ ∈ orderedImageOrder R D f ↔
      x ∈ range f ∧ y ∈ range f ∧ orderedImageLt R D f x y := by
  simp only [orderedImageOrder,mem_sep_iff,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]

theorem orderedImageOrder_subset_prod (R D f : V) :
    orderedImageOrder R D f ⊆ range f ×ˢ range f := sep_subset

instance orderedImageOrder.definable : ℒₛₑₜ-function₃[V] (orderedImageOrder : V → V → V → V) := by
  have h : ℒₛₑₜ-relation₄[V] (fun S R D f : V ↦ ∀ p, p ∈ S ↔
    p ∈ range f ×ˢ range f ∧ orderedImageLt R D f (kpair.π₁ p) (kpair.π₂ p)) := by definability
  apply h.of_iff
  intro e
  change e 0 = orderedImageOrder (e 1) (e 2) (e 3) ↔ _
  simp only [mem_ext_iff,orderedImageOrder,mem_sep_iff]

theorem IsLeastFiberCode.unique {R D f c d y : V} (hR : IsStrictLinearOrderOn R D)
    (hc : IsLeastFiberCode R D f c y) (hd : IsLeastFiberCode R D f d y) : c = d := by
  rcases hc.2.2 d hd.1 hd.2.1 with he | hcd
  · exact he.symm
  rcases hd.2.2 c hc.1 hc.2.1 with he | hdc
  · exact he
  · exact (hR.asymm hc.1 hd.1 hcd hdc).elim

theorem IsWellOrderOn.existsUnique_leastFiberCode {R D f Y y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) (hy : y ∈ range f) :
    ∃! c : V, IsLeastFiberCode R D f c y := by
  let A : V := {c ∈ D ; ⟨c,y⟩ₖ ∈ f}
  have hA : A ≠ ∅ := by
    obtain ⟨c,hc⟩ := mem_range_iff.mp hy
    exact ne_empty_iff_isNonempty.mpr
      ⟨c,mem_sep_iff.mpr ⟨(mem_of_mem_functions hf hc).1,hc⟩⟩
  obtain ⟨c,hc⟩ := hR.2 A sep_subset hA
  have hCode : IsLeastFiberCode R D f c y :=
    ⟨(mem_sep_iff.mp hc.1).1,(mem_sep_iff.mp hc.1).2,
      fun z hz hzy ↦ hc.2 z (mem_sep_iff.mpr ⟨hz,hzy⟩)⟩
  exact ⟨c,hCode,fun d hd ↦ hd.unique hR.1 hCode⟩

/-- The selector graph is an actual native function on the entire range. -/
theorem IsWellOrderOn.leastFiberCodeGraph_mem_function {R D f Y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) :
    leastFiberCodeGraph R D f ∈ D ^ range f := by
  apply mem_function.intro sep_subset
  intro y hy
  obtain ⟨c,hc,hu⟩ := hR.existsUnique_leastFiberCode hf hy
  refine ⟨c,kpair_mem_leastFiberCodeGraph.mpr ⟨hy,hc⟩,?_⟩
  intro d hd
  exact hu d (kpair_mem_leastFiberCodeGraph.mp hd).2

/-- Different outputs have different selected codes because f is functional. -/
theorem leastFiberCodeGraph_injective {R D f Y : V} (hf : f ∈ Y ^ D) :
    Injective (leastFiberCodeGraph R D f) := by
  letI := IsFunction.of_mem hf
  intro x y c hxc hyc
  exact IsFunction.unique (kpair_mem_leastFiberCodeGraph.mp hxc).2.2.1
    (kpair_mem_leastFiberCodeGraph.mp hyc).2.2.1

theorem IsWellOrderOn.leastFiberCodeGraph_value {R D f Y y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) (hy : y ∈ range f) :
    IsLeastFiberCode R D f ((leastFiberCodeGraph R D f) ‘ y) y := by
  have hs := hR.leastFiberCodeGraph_mem_function hf
  obtain ⟨c,_hc,hc⟩ := exists_of_mem_function hs y hy
  rw [value_eq_of_kpair_mem hs hc]
  exact (kpair_mem_leastFiberCodeGraph.mp hc).2

theorem IsWellOrderOn.leastFiberCodeGraph_rightInverse {R D f Y y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) (hy : y ∈ range f) :
    f ‘ ((leastFiberCodeGraph R D f) ‘ y) = y :=
  value_eq_of_kpair_mem hf (hR.leastFiberCodeGraph_value hf hy).2.1

/-- Explicit least-code comparison can equivalently use the values of
the native selector graph; neither formulation uses external choices. -/
theorem IsWellOrderOn.orderedImageLt_iff_values {R D f Y x y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D)
    (hx : x ∈ range f) (hy : y ∈ range f) :
    orderedImageLt R D f x y ↔
      ⟨(leastFiberCodeGraph R D f) ‘ x,(leastFiberCodeGraph R D f) ‘ y⟩ₖ ∈ R := by
  have hcx := hR.leastFiberCodeGraph_value hf hx
  have hcy := hR.leastFiberCodeGraph_value hf hy
  constructor
  · rintro ⟨c,_hc,d,_hd,hc,hd,hcd⟩
    have hec := hc.unique hR.1 hcx
    have hed := hd.unique hR.1 hcy
    exact hec ▸ hed ▸ hcd
  · intro h
    exact ⟨_,hcx.1,_,hcy.1,hcx,hcy,h⟩

/-- A well-ordered code domain induces a well-order of its image, even
when many codes have the same output. This requires no choice axiom. -/
theorem IsWellOrderOn.orderedImageOrder {R D f Y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) :
    IsWellOrderOn (SetTheory.orderedImageOrder R D f) (range f) := by
  let s : V := leastFiberCodeGraph R D f
  have hs : s ∈ D ^ range f := hR.leastFiberCodeGraph_mem_function hf
  have hCode (x : V) (hx : x ∈ range f) : IsLeastFiberCode R D f (s ‘ x) x :=
    hR.leastFiberCodeGraph_value hf hx
  have hInj (x y : V) (hx : x ∈ range f) (hy : y ∈ range f)
      (he : s ‘ x = s ‘ y) : x = y := by
    letI := IsFunction.of_mem hf
    exact IsFunction.unique (hCode x hx).2.1 (he.symm ▸ (hCode y hy).2.1)
  have hPair (x y : V) (hx : x ∈ range f) (hy : y ∈ range f) :
      ⟨x,y⟩ₖ ∈ SetTheory.orderedImageOrder R D f ↔ ⟨s ‘ x,s ‘ y⟩ₖ ∈ R := by
    rw [kpair_mem_orderedImageOrder]
    exact ⟨fun h ↦ (hR.orderedImageLt_iff_values hf hx hy).mp h.2.2,
      fun h ↦ ⟨hx,hy,(hR.orderedImageLt_iff_values hf hx hy).mpr h⟩⟩
  refine ⟨⟨orderedImageOrder_subset_prod _ _ _,?_,?_,?_⟩,?_⟩
  · intro x hx hxx
    exact hR.1.irrefl (hCode x hx).1 ((hPair x x hx hx).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hPair x z hx hz).mpr
      (hR.1.trans (hCode x hx).1 (hCode y hy).1 (hCode z hz).1
        ((hPair x y hx hy).mp hxy) ((hPair y z hy hz).mp hyz))
  · intro x hx y hy
    rcases hR.1.trichotomy (hCode x hx).1 (hCode y hy).1 with hxy | he | hyx
    · exact Or.inl ((hPair x y hx hy).mpr hxy)
    · exact Or.inr (Or.inl (hInj x y hx hy he))
    · exact Or.inr (Or.inr ((hPair y x hy hx).mpr hyx))
  · intro A hA hn
    have hB : (s “ A) ⊆ D := image_subset_of_mem_function hs
    have hBn : (s “ A) ≠ ∅ := by
      obtain ⟨a,ha⟩ := ne_empty_iff_isNonempty.mp hn
      obtain ⟨c,_hc,hac⟩ := exists_of_mem_function hs a (hA a ha)
      exact ne_empty_iff_isNonempty.mpr ⟨c,mem_image_iff.mpr ⟨a,ha,hac⟩⟩
    obtain ⟨c,hc,hLeast⟩ := hR.2 _ hB hBn
    obtain ⟨a,ha,hac⟩ := mem_image_iff.mp hc
    have hsc : s ‘ a = c := value_eq_of_kpair_mem hs hac
    refine ⟨a,ha,?_⟩
    intro b hb
    obtain ⟨d,_hd,hbd⟩ := exists_of_mem_function hs b (hA b hb)
    have hsd : s ‘ b = d := value_eq_of_kpair_mem hs hbd
    rcases hLeast d (mem_image_iff.mpr ⟨b,hb,hbd⟩) with he | hcd
    · exact Or.inl (hInj b a (hA b hb) (hA a ha) (hsd.trans (he.trans hsc.symm)))
    · exact Or.inr ((hPair a b (hA a ha) (hA b hb)).mpr (by
        rw [hsc,hsd]
        exact hcd))

end LO.FirstOrder.SetTheory
