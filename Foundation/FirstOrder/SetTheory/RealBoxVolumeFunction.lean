module

public import Foundation.FirstOrder.SetTheory.RealBoxVolumeRepresentation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The set-based volume relation, including the explicitly adjoined empty box. -/
def HasRealHalfOpenBoxSetVolume (n K r : V) : Prop :=
  (K = ∅ ∧ r = realZero) ∨
    ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
      K = realHalfOpenBox n a b ∧ r = realBoxVolume n a b

instance HasRealHalfOpenBoxSetVolume.definable :
    ℒₛₑₜ-relation₃[V] HasRealHalfOpenBoxSetVolume := by
  unfold HasRealHalfOpenBoxSetVolume realZero
  apply Language.Definable.or
  · definability
  apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  exact Language.Definable.substitution
    (f := ![(fun v : Fin 5 → V ↦ v 4),
      (fun v ↦ realBoxVolume (v 2) (v 1) (v 0))]) Language.Definable.eq (by
      intro i
      fin_cases i
      · exact .projection 4
      · exact Language.DefinableFunction₃.comp (F := realBoxVolume)
          (.projection 2) (.projection 1) (.projection 0))

theorem HasRealHalfOpenBoxSetVolume.unique {n K r s : V}
    (hr : HasRealHalfOpenBoxSetVolume n K r)
    (hs : HasRealHalfOpenBoxSetVolume n K s) : r = s := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨a, ha, b, hb, hK, rfl⟩
  · rcases hs with ⟨_, rfl⟩ | ⟨c, hc, d, hd, he, rfl⟩
    · rfl
    · exact (realBoxVolume_empty he.symm).symm
  · rcases hs with ⟨he, rfl⟩ | ⟨c, hc, d, hd, hL, rfl⟩
    · exact realBoxVolume_empty (hK.symm.trans he)
    · exact realBoxVolume_eq_of_box_eq ha hb hc hd (hK.symm.trans hL)

/-- The volume assignment is an internal function on the entire box semiring. -/
theorem exists_realHalfOpenBoxVolumeFunction {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ, μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧ μ ‘ (∅ : V) = realZero ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      (∀ K ∈ realHalfOpenBoxes n, realLE realZero (μ ‘ K)) := by
  have hTotal : ∀ K ∈ realHalfOpenBoxes n,
      ∃ r ∈ (reals : V), HasRealHalfOpenBoxSetVolume n K r := by
    intro K hK
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
    · exact ⟨realZero, realZero_mem_reals, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨realBoxVolume n a b, realBoxVolume_mem_reals hn ha hb,
        Or.inr ⟨a, ha, b, hb, rfl, rfl⟩⟩
  obtain ⟨μ, hFunc, hDom, hgraph⟩ := replacement_graph_exists_on_of_definableRelation
    (realHalfOpenBoxes n) (fun K r ↦ r ∈ (reals : V) ∧ HasRealHalfOpenBoxSetVolume n K r)
    (by definability) (by
      intro K hK
      obtain ⟨r, hr, hv⟩ := hTotal K hK
      exact ⟨r, ⟨hr, hv⟩, fun s hs ↦ hs.2.unique hv⟩)
  have hμ : μ ∈ (reals : V) ^ realHalfOpenBoxes n := by
    have hbase : μ ∈ range μ ^ realHalfOpenBoxes n := by
      rw [← hDom]
      exact hFunc.mem_function
    apply mem_function_of_mem_function_of_subset hbase
    intro r hr
    obtain ⟨K, hz⟩ := mem_range_iff.mp hr
    have hK : K ∈ realHalfOpenBoxes n := by
      rw [← hDom]
      exact mem_domain_iff.mpr ⟨r, hz⟩
    exact ((hgraph K hK r).mp hz).1
  have hValue : ∀ K ∈ realHalfOpenBoxes n, ∀ r ∈ (reals : V),
      HasRealHalfOpenBoxSetVolume n K r → μ ‘ K = r := by
    intro K hK r hr hv
    exact value_eq_of_kpair_mem hμ ((hgraph K hK r).mpr ⟨hr, hv⟩)
  refine ⟨μ, hμ, ?_, ?_, ?_⟩
  · exact hValue ∅ (realHalfOpenBoxes_empty_mem n) realZero realZero_mem_reals
      (Or.inl ⟨rfl, rfl⟩)
  · intro a ha b hb
    exact hValue _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)) _
      (realBoxVolume_mem_reals hn ha hb) (Or.inr ⟨a, ha, b, hb, rfl, rfl⟩)
  · intro K hK
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
    · rw [hValue ∅ (realHalfOpenBoxes_empty_mem n) realZero realZero_mem_reals
        (Or.inl ⟨rfl, rfl⟩)]
      exact realLE_refl realZero_mem_reals
    · rw [hValue _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)) _
        (realBoxVolume_mem_reals hn ha hb) (Or.inr ⟨a, ha, b, hb, rfl, rfl⟩)]
      exact realBoxVolume_nonnegative hn ha hb

end LO.FirstOrder.SetTheory
