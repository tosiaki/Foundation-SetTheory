module

public import Foundation.FirstOrder.SetTheory.ExtensionalClass
public import Foundation.FirstOrder.SetTheory.TransitiveCollapse
public import Foundation.FirstOrder.SetTheory.TransitiveClassRigidity

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A class bijection identifying R with membership. Definability of the
classes and map is supplied separately when using the internal theorems. -/
structure IsClassMembershipIso (C : V → Prop) (R : V → V → Prop)
    (D : V → Prop) (F : V → V) : Prop where
  mapsTo : ∀ x : V, C x → D (F x)
  onto : ∀ z : V, D z → ∃ x : V, C x ∧ F x = z
  injective : ∀ x : V, C x → ∀ y : V, C y → F x = F y → x = y
  mem_iff : ∀ x : V, C x → ∀ y : V, C y → (R x y ↔ F x ∈ F y)

/-- Least-rank collision argument, using the ordinary set rank of the
common collapse value, not the relation-ranks of its preimages. -/
theorem transitiveCollapse_injective (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R) :
    ∀ x : V, C x → ∀ y : V, C y →
      transitiveCollapse C R hC hR hWF x = transitiveCollapse C R hC hR hWF y → x = y := by
  letI := hC
  let p := transitiveCollapse C R hC hR hWF
  have hp : ℒₛₑₜ-function₁[V] p := transitiveCollapse.definable C R hC hR hWF
  letI := hp
  by_contra! hn
  obtain ⟨x, hx, y, hy, he, hne⟩ := hn
  let Bad : V → Prop := fun α ↦ ∃ x y : V, C x ∧ C y ∧ x ≠ y ∧ p x = p y ∧ rank (p x) = α
  have hBad : ℒₛₑₜ-predicate[V] Bad := by unfold Bad; definability
  obtain ⟨α, _, ⟨x, y, hx, hy, hne, he, hr⟩, hLeast⟩ :=
    exists_least_ordinal_of_exists Bad hBad
      ⟨rank (p x), rank_isOrdinal _, x, y, hx, hy, hne, he, rfl⟩
  have hLow (u v : V) (hu : C u) (hv : C v) (huv : p u = p v)
      (hrank : rank (p u) ∈ α) : u = v := by
    by_contra hne
    have hs := hLeast (rank (p u)) (rank_isOrdinal _) ⟨u, v, hu, hv, hne, huv, rfl⟩
    exact mem_irrefl _ (hs _ hrank)
  have hInc (u v : V) (hu : C u) (hv : C v) (huv : p u = p v)
      (hrank : rank (p u) = α) : ∀ z : V, C z → R z u → R z v := by
    intro z hz hzu
    have hzpu : p z ∈ p u := transitiveCollapse_mem_of_rel C R hC hR hWF hz hu hzu
    obtain ⟨w, hw, hwv, hzw⟩ := (mem_transitiveCollapse C R hC hR hWF hv).mp (huv ▸ hzpu)
    have hzwEq := hLow z w hz hw hzw (hrank ▸ rank_lt_of_mem hzpu)
    exact hzwEq.symm ▸ hwv
  apply hne
  apply hE x hx y hy
  intro z hz
  exact ⟨hInc x y hx hy he hr z hz,
    hInc y x hy hx he.symm (by rw [← he]; exact hr) z hz⟩

theorem transitiveCollapse_rel_iff_mem (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R)
    {x y : V} (hx : C x) (hy : C y) :
    R x y ↔ transitiveCollapse C R hC hR hWF x ∈ transitiveCollapse C R hC hR hWF y := by
  refine ⟨transitiveCollapse_mem_of_rel C R hC hR hWF hx hy, ?_⟩
  intro h
  obtain ⟨z, hz, hzy, he⟩ := (mem_transitiveCollapse C R hC hR hWF hy).mp h
  have hxz := transitiveCollapse_injective C R hC hR hWF hE x hx z hz he
  exact hxz.symm ▸ hzy

theorem transitiveCollapse_isClassMembershipIso (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R) :
    IsClassMembershipIso C R (transitiveCollapseImage C R hC hR hWF)
      (transitiveCollapse C R hC hR hWF) :=
  ⟨fun x hx ↦ ⟨x, hx, rfl⟩, fun _ h ↦ h,
    transitiveCollapse_injective C R hC hR hWF hE,
    fun _ hx _ hy ↦ transitiveCollapse_rel_iff_mem C R hC hR hWF hE hx hy⟩

/-- Compare two isomorphisms via G ∘ F⁻¹ on D. Its graph is definable by
unique preimages, with value 0 off D. Transitive-class rigidity then gives
equality of targets and agreement of the original maps on C. -/
theorem classMembershipIso_unique (C : V → Prop) (R : V → V → Prop)
    (D E : V → Prop) (F G : V → V)
    (hC : ℒₛₑₜ-predicate[V] C) (hD : ℒₛₑₜ-predicate[V] D)
    (hF : ℒₛₑₜ-function₁[V] F) (hG : ℒₛₑₜ-function₁[V] G)
    (hTD : IsTransitiveClass D) (hTE : IsTransitiveClass E)
    (hf : IsClassMembershipIso C R D F) (hg : IsClassMembershipIso C R E G) :
    D = E ∧ ∀ x : V, C x → F x = G x := by
  classical
  letI := hC
  letI := hD
  letI := hF
  letI := hG
  let T : V → V → Prop := fun z w ↦
    (∃ x : V, C x ∧ F x = z ∧ G x = w) ∨ (¬ D z ∧ w = 0)
  have hT : ℒₛₑₜ-relation[V] T := by unfold T; definability
  have hu : ∀ z : V, ∃! w : V, T z w := by
    intro z
    by_cases hz : D z
    · obtain ⟨x, hx, hfx⟩ := hf.onto z hz
      refine ⟨G x, Or.inl ⟨x, hx, hfx, rfl⟩, ?_⟩
      intro w hw
      rcases hw with ⟨y, hy, hfy, hgy⟩ | ⟨hn, _⟩
      · have hyx := hf.injective y hy x hx (hfy.trans hfx.symm)
        exact hgy.symm.trans (congrArg G hyx)
      · exact (hn hz).elim
    · refine ⟨0, Or.inr ⟨hz, rfl⟩, ?_⟩
      intro w hw
      rcases hw with ⟨x, hx, hfx, _⟩ | ⟨_, he⟩
      · exact (hz (hfx ▸ hf.mapsTo x hx)).elim
      · exact he
  let H : V → V := fun z ↦ Classical.choose! (hu z)
  have hSpec (z : V) : T z (H z) := Classical.choose!_spec (hu z)
  have hH : ℒₛₑₜ-function₁[V] H := by
    letI := hT
    have hd : ℒₛₑₜ-relation[V] (fun w z ↦ T z w) := by definability
    apply hd.of_iff
    intro v
    change v 0 = H (v 1) ↔ _
    exact ⟨fun he ↦ he.symm ▸ hSpec (v 1), fun h ↦ (hu (v 1)).unique h (hSpec (v 1))⟩
  have hEval (x : V) (hx : C x) : H (F x) = G x :=
    (hu (F x)).unique (hSpec (F x)) (Or.inl ⟨x, hx, rfl, rfl⟩)
  have hMap : ∀ z : V, D z → E (H z) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hf.onto z hz
    rw [hEval x hx]
    exact hg.mapsTo x hx
  have hOnto : ∀ w : V, E w → ∃ z : V, D z ∧ H z = w := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hg.onto w hw
    exact ⟨F x, hf.mapsTo x hx, hEval x hx⟩
  have hMem : ∀ z : V, D z → ∀ w : V, D w → (z ∈ w ↔ H z ∈ H w) := by
    intro z hz w hw
    obtain ⟨x, hx, rfl⟩ := hf.onto z hz
    obtain ⟨y, hy, rfl⟩ := hf.onto w hw
    rw [hEval x hx, hEval y hy]
    exact (hf.mem_iff x hx y hy).symm.trans (hg.mem_iff x hx y hy)
  obtain ⟨hId, hDE⟩ := transitiveClass_rigidity D E H hD hH hTD hTE hMap hOnto hMem
  exact ⟨hDE, fun x hx ↦ (hId (F x) (hf.mapsTo x hx)).symm.trans (hEval x hx)⟩

/-- Mostowski collapse for definable classes in internal ZF. Uniqueness is
of the target class and of the map on C, not of its arbitrary values off C. -/
theorem mostowskiCollapse (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R) :
    ∃ D : V → Prop, ∃ F : V → V,
      (ℒₛₑₜ-predicate[V] D) ∧ (ℒₛₑₜ-function₁[V] F) ∧ IsTransitiveClass D ∧
      IsClassMembershipIso C R D F ∧
      ∀ E : V → Prop, ∀ G : V → V,
        (ℒₛₑₜ-predicate[V] E) → (ℒₛₑₜ-function₁[V] G) → IsTransitiveClass E →
        IsClassMembershipIso C R E G → D = E ∧ ∀ x : V, C x → F x = G x := by
  refine ⟨transitiveCollapseImage C R hC hR hWF, transitiveCollapse C R hC hR hWF,
    transitiveCollapseImage.definable C R hC hR hWF, transitiveCollapse.definable C R hC hR hWF,
    transitiveCollapseImage_isTransitive C R hC hR hWF,
    transitiveCollapse_isClassMembershipIso C R hC hR hWF hE, ?_⟩
  intro E G _ hG hTE hg
  exact classMembershipIso_unique C R _ E _ G hC
    (transitiveCollapseImage.definable C R hC hR hWF)
    (transitiveCollapse.definable C R hC hR hWF) hG
    (transitiveCollapseImage_isTransitive C R hC hR hWF) hTE
    (transitiveCollapse_isClassMembershipIso C R hC hR hWF hE) hg

/-- Membership collapse fixes any definable transitive subclass. In fact,
extensionality of the larger class is unnecessary for this conclusion. -/
theorem transitiveCollapse_eq_self_on_transitive_subclass (C T : V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hT : ℒₛₑₜ-predicate[V] T)
    (hTrans : IsTransitiveClass T) (hSub : ∀ x : V, T x → C x) :
    ∀ x : V, T x → transitiveCollapse C (fun y x : V ↦ y ∈ x) hC (by definability)
      (membership_isWellFoundedClassRelation C hC) x = x := by
  apply membership_induction_on_class T
    (fun x ↦ transitiveCollapse C (fun y x : V ↦ y ∈ x) hC (by definability)
      (membership_isWellFoundedClassRelation C hC) x = x) hT (by definability) hTrans
  intro x hx ih
  apply mem_ext
  intro z
  rw [mem_transitiveCollapse C _ hC (by definability)
    (membership_isWellFoundedClassRelation C hC) (hSub x hx)]
  constructor
  · rintro ⟨y, _, hy, rfl⟩
    rw [ih y hy]
    exact hy
  · intro hz
    exact ⟨z, hSub z (hTrans x hx z hz), hz, (ih z hz).symm⟩

end LO.FirstOrder.SetTheory
