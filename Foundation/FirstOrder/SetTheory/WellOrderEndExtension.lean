module

public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- End extension, including exact agreement on the old carrier. All
clauses are set-bounded; no well-foundedness guard enters this predicate. -/
def IsOrderEndExtension (R X S Y : V) : Prop :=
  X ⊆ Y ∧ R ⊆ S ∧
    (∀ x ∈ X, ∀ y ∈ X, ⟨x,y⟩ₖ ∈ S ↔ ⟨x,y⟩ₖ ∈ R) ∧
    ∀ x ∈ X, ∀ y ∈ Y, ⟨y,x⟩ₖ ∈ S → y ∈ X

instance IsOrderEndExtension.definable :
    ℒₛₑₜ-relation₄[V] IsOrderEndExtension := by
  unfold IsOrderEndExtension
  definability

theorem IsOrderEndExtension.refl (R X : V) : IsOrderEndExtension R X R X :=
  ⟨subset_refl X,subset_refl R,fun _ _ _ _ ↦ Iff.rfl,fun _ _ _ hy _ ↦ hy⟩

theorem IsOrderEndExtension.trans {R X S Y T Z : V}
    (h : IsOrderEndExtension R X S Y) (k : IsOrderEndExtension S Y T Z) :
    IsOrderEndExtension R X T Z := by
  refine ⟨subset_trans h.1 k.1,subset_trans h.2.1 k.2.1,?_,?_⟩
  · intro x hx y hy
    exact (k.2.2.1 x (h.1 x hx) y (h.1 y hy)).trans (h.2.2.1 x hx y hy)
  · intro x hx y hy hyx
    have hyY := k.2.2.2 x (h.1 x hx) y hy hyx
    exact h.2.2.2 x hx y hyY ((k.2.2.1 y hyY x (h.1 x hx)).mp hyx)

/-- Restricting the larger order to an intermediate carrier preserves
the old initial segment. Relation support is explicit, not a validity guard. -/
theorem IsOrderEndExtension.restrict_target {R X S Y Z : V}
    (h : IsOrderEndExtension R X S Y) (hR : R ⊆ X ×ˢ X)
    (hXZ : X ⊆ Z) (hZY : Z ⊆ Y) :
    IsOrderEndExtension R X (S ∩ (Z ×ˢ Z)) Z := by
  refine ⟨hXZ,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hR p hp)
    exact mem_inter_iff.mpr ⟨h.2.1 _ hp,kpair_mem_iff.mpr ⟨hXZ _ hx,hXZ _ hy⟩⟩
  · intro x hx y hy
    constructor
    · intro hxy
      exact (h.2.2.1 x hx y hy).mp (mem_inter_iff.mp hxy).1
    · intro hxy
      exact mem_inter_iff.mpr ⟨(h.2.2.1 x hx y hy).mpr hxy,
        kpair_mem_iff.mpr ⟨hXZ _ hx,hXZ _ hy⟩⟩
  · intro x hx y hy hyx
    exact h.2.2.2 x hx y (hZY _ hy) (mem_inter_iff.mp hyx).1

/-- A family is represented by pairs (carrier, strict relation). -/
noncomputable def wellOrderFamilyCarrier (F : V) : V := ⋃ˢ domain F

noncomputable def wellOrderFamilyRelation (F : V) : V := ⋃ˢ range F

instance wellOrderFamilyCarrier.definable : ℒₛₑₜ-function₁[V] wellOrderFamilyCarrier := by
  unfold wellOrderFamilyCarrier
  definability

instance wellOrderFamilyRelation.definable : ℒₛₑₜ-function₁[V] wellOrderFamilyRelation := by
  unfold wellOrderFamilyRelation
  definability

theorem mem_wellOrderFamilyCarrier {F x : V} :
    x ∈ wellOrderFamilyCarrier F ↔ ∃ X R, ⟨X,R⟩ₖ ∈ F ∧ x ∈ X := by
  rw [wellOrderFamilyCarrier,mem_sUnion_iff]
  constructor
  · rintro ⟨X,hX,hx⟩
    obtain ⟨R,hR⟩ := mem_domain_iff.mp hX
    exact ⟨X,R,hR,hx⟩
  · rintro ⟨X,R,hR,hx⟩
    exact ⟨X,mem_domain_iff.mpr ⟨R,hR⟩,hx⟩

theorem mem_wellOrderFamilyRelation {F p : V} :
    p ∈ wellOrderFamilyRelation F ↔ ∃ X R, ⟨X,R⟩ₖ ∈ F ∧ p ∈ R := by
  rw [wellOrderFamilyRelation,mem_sUnion_iff]
  constructor
  · rintro ⟨R,hR,hp⟩
    obtain ⟨X,hX⟩ := mem_range_iff.mp hR
    exact ⟨X,R,hX,hp⟩
  · rintro ⟨X,R,hR,hp⟩
    exact ⟨R,mem_range_iff.mpr ⟨X,hR⟩,hp⟩

/-- A directed union of end-extending native wellorders is a wellorder.
Only finite witness selections from the directedness assertion are used. -/
theorem wellOrderFamily_isWellOrderOn {F : V}
    (hWO : ∀ X R : V, ⟨X,R⟩ₖ ∈ F → IsWellOrderOn R X)
    (hDir : ∀ X R : V, ⟨X,R⟩ₖ ∈ F →
      ∀ Y S : V, ⟨Y,S⟩ₖ ∈ F →
        ∃ Z T : V, ⟨Z,T⟩ₖ ∈ F ∧
          IsOrderEndExtension R X T Z ∧ IsOrderEndExtension S Y T Z) :
    IsWellOrderOn (wellOrderFamilyRelation F) (wellOrderFamilyCarrier F) := by
  have hCarrier {X R x : V} (hXR : ⟨X,R⟩ₖ ∈ F) (hx : x ∈ X) :
      x ∈ wellOrderFamilyCarrier F := mem_wellOrderFamilyCarrier.mpr ⟨X,R,hXR,hx⟩
  have hRel {X R p : V} (hXR : ⟨X,R⟩ₖ ∈ F) (hp : p ∈ R) :
      p ∈ wellOrderFamilyRelation F := mem_wellOrderFamilyRelation.mpr ⟨X,R,hXR,hp⟩
  have hLin : IsStrictLinearOrderOn (wellOrderFamilyRelation F) (wellOrderFamilyCarrier F) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨X,R,hXR,hpR⟩ := mem_wellOrderFamilyRelation.mp hp
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ((hWO X R hXR).1.1 p hpR)
      exact kpair_mem_iff.mpr ⟨hCarrier hXR hx,hCarrier hXR hy⟩
    · intro x _hx hxx
      obtain ⟨X,R,hXR,hxxR⟩ := mem_wellOrderFamilyRelation.mp hxx
      have hxX := (kpair_mem_iff.mp ((hWO X R hXR).1.1 _ hxxR)).1
      exact (hWO X R hXR).1.irrefl hxX hxxR
    · intro x _hx y _hy z _hz hxy hyz
      obtain ⟨X,R,hXR,hxyR⟩ := mem_wellOrderFamilyRelation.mp hxy
      obtain ⟨Y,S,hYS,hyzS⟩ := mem_wellOrderFamilyRelation.mp hyz
      obtain ⟨Z,T,hZT,hRT,hST⟩ := hDir X R hXR Y S hYS
      have hxyT := hRT.2.1 _ hxyR
      have hyzT := hST.2.1 _ hyzS
      have hxyZ := kpair_mem_iff.mp ((hWO Z T hZT).1.1 _ hxyT)
      have hyzZ := kpair_mem_iff.mp ((hWO Z T hZT).1.1 _ hyzT)
      exact hRel hZT ((hWO Z T hZT).1.trans hxyZ.1 hxyZ.2 hyzZ.2 hxyT hyzT)
    · intro x hx y hy
      obtain ⟨X,R,hXR,hxX⟩ := mem_wellOrderFamilyCarrier.mp hx
      obtain ⟨Y,S,hYS,hyY⟩ := mem_wellOrderFamilyCarrier.mp hy
      obtain ⟨Z,T,hZT,hRT,hST⟩ := hDir X R hXR Y S hYS
      rcases (hWO Z T hZT).1.trichotomy (hRT.1 _ hxX) (hST.1 _ hyY) with h | h | h
      · exact Or.inl (hRel hZT h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hRel hZT h))
  refine ⟨hLin,?_⟩
  intro A hA hAne
  obtain ⟨a,ha⟩ := ne_empty_iff_isNonempty.mp hAne
  obtain ⟨X,R,hXR,haX⟩ := mem_wellOrderFamilyCarrier.mp (hA a ha)
  have hInter : A ∩ X ≠ (∅ : V) := by
    intro h
    exact not_mem_empty (h ▸ mem_inter_iff.mpr ⟨ha,haX⟩)
  obtain ⟨m,hm,hmLeast⟩ := (hWO X R hXR).2 (A ∩ X)
    (fun _ h ↦ (mem_inter_iff.mp h).2) hInter
  have hmA := (mem_inter_iff.mp hm).1
  have hmX := (mem_inter_iff.mp hm).2
  refine ⟨m,hmA,?_⟩
  intro y hyA
  by_cases hyX : y ∈ X
  · rcases hmLeast y (mem_inter_iff.mpr ⟨hyA,hyX⟩) with h | h
    · exact Or.inl h
    · exact Or.inr (hRel hXR h)
  · obtain ⟨Y,S,hYS,hyY⟩ := mem_wellOrderFamilyCarrier.mp (hA y hyA)
    obtain ⟨Z,T,hZT,hRT,hST⟩ := hDir X R hXR Y S hYS
    have hmZ := hRT.1 _ hmX
    have hyZ := hST.1 _ hyY
    rcases (hWO Z T hZT).1.trichotomy hmZ hyZ with h | h | h
    · exact Or.inr (hRel hZT h)
    · exact False.elim (hyX (h ▸ hmX))
    · exact False.elim (hyX (hRT.2.2.2 m hmX y hyZ h))

/-- Every member remains an initial segment of the directed union. -/
theorem wellOrderFamily_endExtension {F X R : V}
    (hWO : ∀ X R : V, ⟨X,R⟩ₖ ∈ F → IsWellOrderOn R X)
    (hDir : ∀ X R : V, ⟨X,R⟩ₖ ∈ F →
      ∀ Y S : V, ⟨Y,S⟩ₖ ∈ F →
        ∃ Z T : V, ⟨Z,T⟩ₖ ∈ F ∧
          IsOrderEndExtension R X T Z ∧ IsOrderEndExtension S Y T Z)
    (hXR : ⟨X,R⟩ₖ ∈ F) :
    IsOrderEndExtension R X (wellOrderFamilyRelation F) (wellOrderFamilyCarrier F) := by
  refine ⟨fun x hx ↦ mem_wellOrderFamilyCarrier.mpr ⟨X,R,hXR,hx⟩,
    fun p hp ↦ mem_wellOrderFamilyRelation.mpr ⟨X,R,hXR,hp⟩,?_,?_⟩
  · intro x hx y hy
    constructor
    · intro h
      obtain ⟨Y,S,hYS,hS⟩ := mem_wellOrderFamilyRelation.mp h
      obtain ⟨Z,T,_hZT,hRT,hST⟩ := hDir X R hXR Y S hYS
      exact (hRT.2.2.1 x hx y hy).mp (hST.2.1 _ hS)
    · intro h
      exact mem_wellOrderFamilyRelation.mpr ⟨X,R,hXR,h⟩
  · intro x hx y _hy h
    obtain ⟨Y,S,hYS,hS⟩ := mem_wellOrderFamilyRelation.mp h
    have hyY := (kpair_mem_iff.mp ((hWO Y S hYS).1.1 _ hS)).1
    obtain ⟨Z,T,_hZT,hRT,hST⟩ := hDir X R hXR Y S hYS
    exact hRT.2.2.2 x hx y (hST.1 _ hyY) (hST.2.1 _ hS)

end LO.FirstOrder.SetTheory

