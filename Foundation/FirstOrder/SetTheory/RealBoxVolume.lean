module

public import Foundation.FirstOrder.SetTheory.RealBoxSemiring
public import Foundation.FirstOrder.SetTheory.RealPartialProducts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Volume is zero for an empty box, otherwise the finite product of side lengths.
Only the first n entries of the witnessing real sequence matter. -/
def HasRealBoxVolume (n a b r : V) : Prop :=
  (realHalfOpenBox n a b = ∅ ∧ r = realZero) ∨
  (realHalfOpenBox n a b ≠ ∅ ∧ ∃ f, f ∈ (reals : V) ^ (ω : V) ∧
    (∀ i ∈ n, f ‘ i = realAdd (b ‘ i) (realNeg (a ‘ i))) ∧ HasRealFiniteProduct f n r)

instance HasRealBoxVolume.definable : ℒₛₑₜ-relation₄[V] HasRealBoxVolume := by
  unfold HasRealBoxVolume realZero
  definability

theorem exists_realBoxVolume {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    ∃ r ∈ (reals : V), HasRealBoxVolume n a b r := by
  classical
  by_cases he : realHalfOpenBox n a b = ∅
  · exact ⟨realZero, realZero_mem_reals, Or.inl ⟨he, rfl⟩⟩
  let F := fun i : V ↦ if i ∈ n then realAdd (b ‘ i) (realNeg (a ‘ i)) else realZero
  letI hDiff : ℒₛₑₜ-function₁[V] (fun i ↦ realAdd (b ‘ i) (realNeg (a ‘ i))) :=
    Language.DefinableFunction₂.comp (F := realAdd)
      (Language.DefinableFunction₂.comp (F := value) (.const b) (.projection 0))
      (Language.DefinableFunction₁.comp (F := realNeg)
        (Language.DefinableFunction₂.comp (F := value) (.const a) (.projection 0)))
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun r i ↦
        (i ∈ n ∧ r = realAdd (b ‘ i) (realNeg (a ‘ i))) ∨
        (i ∉ n ∧ r = realZero)) := by
      definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all only [true_and, false_and, or_false, false_or, not_true_eq_false,
      not_false_eq_true]
  have hInto : ∀ i ∈ (ω : V), F i ∈ (reals : V) := by
    intro i _
    dsimp [F]
    split
    · next hi =>
      exact realAdd_mem_reals
        (range_subset_of_mem_function hb _ (value_mem_range hb hi))
        (realNeg_mem_reals (range_subset_of_mem_function ha _ (value_mem_range ha hi)))
    · exact realZero_mem_reals
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction ω reals F hF hInto
  have hfv : ∀ i ∈ n, f ‘ i = realAdd (b ‘ i) (realNeg (a ‘ i)) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hn _ hi
    rw [value_eq_of_kpair_mem hf ((hfg i hiω _).mpr rfl)]
    simp only [F, if_pos hi]
  obtain ⟨r, hr, hprod⟩ := exists_realFiniteProduct hf hn
  exact ⟨r, hr, Or.inr ⟨he, f, hf, hfv, hprod⟩⟩

theorem HasRealBoxVolume.unique {n a b r s : V}
    (hr : HasRealBoxVolume n a b r) (hs : HasRealBoxVolume n a b s) : r = s := by
  rcases hr with ⟨he, rfl⟩ | ⟨hne, f, _, hfv, hn, p, hp, hpr⟩
  · rcases hs with ⟨_, rfl⟩ | ⟨hne, _⟩
    · rfl
    · exact False.elim (hne he)
  · rcases hs with ⟨he, _⟩ | ⟨_, g, _, hgv, _, q, hq, hqs⟩
    · exact False.elim (hne he)
    · exact hpr.symm.trans ((hp.prefix_congr hq hn
        (fun i hi ↦ (hfv i hi).trans (hgv i hi).symm)).trans hqs)

/-- A definable value, obtained as the union of its singleton set of witnesses. -/
noncomputable def realBoxVolume (n a b : V) : V :=
  ⋃ˢ {r ∈ (reals : V); HasRealBoxVolume n a b r}

instance realBoxVolume.definable : ℒₛₑₜ-function₃[V] realBoxVolume := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z n a b ↦ ∀ x,
      x ∈ z ↔ ∃ r ∈ (reals : V), HasRealBoxVolume n a b r ∧ x ∈ r) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = realBoxVolume (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, realBoxVolume, mem_sUnion_iff, mem_sep_iff]
  constructor
  · intro h x
    rw [h x]
    exact ⟨fun ⟨r, ⟨hr, hv⟩, hx⟩ ↦ ⟨r, hr, hv, hx⟩,
      fun ⟨r, hr, hv, hx⟩ ↦ ⟨r, ⟨hr, hv⟩, hx⟩⟩
  · intro h x
    rw [h x]
    exact ⟨fun ⟨r, hr, hv, hx⟩ ↦ ⟨r, ⟨hr, hv⟩, hx⟩,
      fun ⟨r, ⟨hr, hv⟩, hx⟩ ↦ ⟨r, hr, hv, hx⟩⟩

theorem HasRealBoxVolume.value_eq {n a b r : V} (hr : HasRealBoxVolume n a b r)
    (hrR : r ∈ (reals : V)) : realBoxVolume n a b = r := by
  have he : {s ∈ (reals : V); HasRealBoxVolume n a b s} = ({r} : V) := by
    ext s
    simp only [mem_sep_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.2.unique hr, fun h ↦ h ▸ ⟨hrR, hr⟩⟩
  simp only [realBoxVolume, he, sUnion_singleton_eq]

theorem realBoxVolume_mem_reals {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    realBoxVolume n a b ∈ (reals : V) := by
  obtain ⟨r, hr, hv⟩ := exists_realBoxVolume hn ha hb
  rw [hv.value_eq hr]
  exact hr

theorem realBoxVolume_empty {n a b : V} (he : realHalfOpenBox n a b = ∅) :
    realBoxVolume n a b = realZero :=
  HasRealBoxVolume.value_eq (Or.inl ⟨he, rfl⟩) realZero_mem_reals

theorem realBoxVolume_spec {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    HasRealBoxVolume n a b (realBoxVolume n a b) := by
  obtain ⟨r, hr, hv⟩ := exists_realBoxVolume hn ha hb
  rw [hv.value_eq hr]
  exact hv

theorem realBoxVolume_nonnegative {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    realLE realZero (realBoxVolume n a b) := by
  classical
  rcases realBoxVolume_spec hn ha hb with ⟨he, hv⟩ | ⟨hne, f, _, hfv, _, p, hp, hv⟩
  · rw [hv]
    exact realLE_refl realZero_mem_reals
  · rw [← hv]
    apply hp.prefix_nonnegative hn
    intro i hi
    have hlt : realLT (a ‘ i) (b ‘ i) := by
      by_contra hbad
      exact hne (realHalfOpenBox_eq_empty_of_bad_coordinate hi hbad)
    rw [hfv i hi]
    exact realLE_of_realLT ((realLT_iff_realZero_LT_add_neg hlt.1 hlt.2.1).mp hlt)

/-- The zero-dimensional box is a singleton, so its volume is one, not zero. -/
theorem realBoxVolume_zero_dimension {a b : V}
    (ha : a ∈ realCoordinateSpace (0 : V)) (hb : b ∈ realCoordinateSpace (0 : V)) :
    realBoxVolume 0 a b = realOne := by
  have hne : realHalfOpenBox 0 a b ≠ ∅ := by
    have hnon := (realHalfOpenBox_nonempty_iff (b := b) ha).mpr
      (fun i hi ↦ False.elim (not_mem_empty hi))
    intro he
    obtain ⟨x, hx⟩ := hnon
    rw [he] at hx
    exact not_mem_empty hx
  rcases realBoxVolume_spec zero_mem_ω ha hb with ⟨he, _⟩ | ⟨_, f, hf, _, hprod⟩
  · exact False.elim (hne he)
  · exact (HasRealFiniteProduct.zero_iff hf).mp hprod

end LO.FirstOrder.SetTheory
