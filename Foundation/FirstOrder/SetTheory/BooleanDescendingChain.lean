module

public import Foundation.FirstOrder.SetTheory.BooleanSaturation
public import Foundation.FirstOrder.SetTheory.BooleanCompleteHomomorphism

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Strict decrease at every pair of ordinal indices, not merely at
successor indices. This distinction matters at limit stages. -/
def IsStrictlyDescendingBooleanSequence (f κ B m c z : V) : Prop :=
  f ∈ B ^ κ ∧ ∀ α ∈ κ, ∀ β ∈ κ, α ∈ β →
    ⟨f ‘ β, f ‘ α⟩ₖ ∈ booleanOrder B m c z ∧ f ‘ β ≠ f ‘ α

instance IsStrictlyDescendingBooleanSequence.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsStrictlyDescendingBooleanSequence (V := V)) := by
  unfold IsStrictlyDescendingBooleanSequence
  definability

def HasBooleanCardinalChainCondition (B m c z κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧
    ¬ ∃ f : V, IsStrictlyDescendingBooleanSequence f κ B m c z

instance HasBooleanCardinalChainCondition.definable :
    ℒₛₑₜ-relation₅[V] HasBooleanCardinalChainCondition := by
  unfold HasBooleanCardinalChainCondition
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.not
  apply Language.Definable.exs
  exact IsStrictlyDescendingBooleanSequence.definable.retraction ![0, 5, 1, 2, 3, 4]

/-- The countable chain condition is the aleph-one chain condition,
not the omega chain condition. -/
def HasBooleanCountableChainCondition [V ⊧ₘ* 𝗭𝗙] (B m c z : V) : Prop :=
  HasBooleanCardinalChainCondition B m c z (hartogs (ω : V))

namespace IsBooleanAlgebraOn
variable {B j m c z o H s b : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Disjointness from a join is equivalent to disjointness from every
summand. The complement is an upper bound, so no choice is involved. -/
theorem booleanJoin_disjoint_iff (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s)
    (hb : b ∈ B) :
    m ‘ ⟨s, b⟩ₖ = z ↔ ∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z := by
  have hTest : ∀ x ∈ B, m ‘ ⟨x, b⟩ₖ = z ↔
      ⟨x, c ‘ b⟩ₖ ∈ booleanOrder B m c z := by
    intro x hx
    rw [mem_booleanOrder]
    simp only [hx, h.compl_mem hb, booleanDifference, h.compl_involutive hb,
      true_and]
  constructor
  · intro hsb a ha
    exact (hTest a (hH a ha)).mpr
      (h.order_trans (hH a ha) hs.1.1 (h.compl_mem hb) (hs.1.2 a ha)
        ((hTest s hs.1.1).mp hsb))
  · intro hDis
    exact (hTest s hs.1.1).mpr (hs.2 _
      ⟨h.compl_mem hb, fun a ha ↦ (hTest a (hH a ha)).mp (hDis a ha)⟩)

end IsBooleanAlgebraOn

namespace IsCompleteBooleanAlgebraOn
variable [V ⊧ₘ* 𝗭𝗙] {B j m c z o κ H f : V}

/-- A well-ordered antichain gives the descending sequence of tail joins.
The joins are unique, so Replacement constructs their graph in ZF. -/
theorem antichain_tail_sequence (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hκ : IsOrdinal κ) (hH : IsBooleanAntichainOn H B m z)
    (hf : f ∈ H ^ κ) (hi : Injective f) :
    ∃ g : V, IsStrictlyDescendingBooleanSequence g κ B m c z ∧
      ∀ α ∈ κ, IsBooleanJoin B m c z (f “ (κ \ α)) (g ‘ α) := by
  let T : V → V := fun α ↦ f “ (κ \ α)
  have hTB : ∀ α : V, T α ⊆ B := fun α ↦
    subset_trans (image_subset_of_mem_function hf) hH.1
  let R : V → V → Prop := fun α s ↦ IsBooleanJoin B m c z (T α) s
  have hR : ℒₛₑₜ-relation[V] R := by
    exact Language.Definable.substitution
      (f := ![(fun _ : Fin 2 → V ↦ B), (fun _ ↦ m), (fun _ ↦ c), (fun _ ↦ z),
        (fun v ↦ image f (κ \ v 0)), (fun v ↦ v 1)])
      IsBooleanJoin.definable (by intro i; fin_cases i <;> definability)
  obtain ⟨g, hg, hdom, hgraph⟩ := replacement_graph_exists_on_of_definableRelation κ R hR
    (fun α _ ↦ by
      obtain ⟨s, hs⟩ := (h.2 (T α) (hTB α)).1
      exact ⟨s, hs, fun t ht ↦ h.1.booleanJoin_unique ht hs⟩)
  have hRange : range g ⊆ B := by
    intro s hs
    obtain ⟨α, hαs⟩ := mem_range_iff.mp hs
    have hα : α ∈ κ := hdom ▸ mem_domain_of_kpair_mem hαs
    exact ((hgraph α hα s).mp hαs).1.1
  have hgFun : g ∈ B ^ κ := by
    simpa only [hdom] using mem_function_of_mem_function_of_subset
      (isFunction_iff.mp hg) hRange
  have hJoin : ∀ α ∈ κ, IsBooleanJoin B m c z (T α) (g ‘ α) := by
    intro α hα
    obtain ⟨s, hs, _⟩ := exists_unique_of_mem_function hgFun α hα
    rw [value_eq_of_kpair_mem hgFun hs]
    exact (hgraph α hα s).mp hs
  have hfH : ∀ α ∈ κ, f ‘ α ∈ H := fun α hα ↦
    range_subset_of_mem_function hf _ (value_mem_range hf hα)
  refine ⟨g, ⟨hgFun, ?_⟩, hJoin⟩
  intro α hα β hβ hαβ
  have hβα : T β ⊆ T α := by
    apply image_mono
    intro γ hγ
    obtain ⟨hγκ, hγβ⟩ := mem_sdiff_iff.mp hγ
    exact mem_sdiff_iff.mpr ⟨hγκ, fun hγα ↦ hγβ ((hκ.of_mem hβ).transitive _ hαβ _ hγα)⟩
  have hLe : ⟨g ‘ β, g ‘ α⟩ₖ ∈ booleanOrder B m c z :=
    (hJoin β hβ).2 _ ⟨(hJoin α hα).1.1,
      fun a ha ↦ (hJoin α hα).1.2 a (hβα a ha)⟩
  refine ⟨hLe, ?_⟩
  intro he
  have hDis : m ‘ ⟨g ‘ β, f ‘ α⟩ₖ = z := by
    apply (h.1.booleanJoin_disjoint_iff (hTB β) (hJoin β hβ) (hH.1 _ (hfH α hα))).mpr
    intro a ha
    obtain ⟨γ, hγ, hγa⟩ := mem_image_iff.mp ha
    obtain ⟨hγκ, hγβ⟩ := mem_sdiff_iff.mp hγ
    have hva : f ‘ γ = a := value_eq_of_kpair_mem hf hγa
    apply hH.2.2 a (hva ▸ hfH γ hγκ) (f ‘ α) (hfH α hα)
    intro hae
    have hγα := function_injective_value hf hi hγκ hα (hva.trans hae)
    exact hγβ (hγα ▸ hαβ)
  have hSelfTail : f ‘ α ∈ T α := function_value_mem_image hf hα
    (mem_sdiff_iff.mpr ⟨hα, mem_irrefl α⟩)
  have hSelfLe := (hJoin α hα).1.2 _ hSelfTail
  have hm := (h.1.order_iff_meet_eq (hH.1 _ (hfH α hα)) (hJoin α hα).1.1).mp hSelfLe
  rw [he, h.1.meet_comm (hJoin α hα).1.1 (hH.1 _ (hfH α hα)), hm] at hDis
  exact hH.2.1 (hDis ▸ hfH α hα)

end IsCompleteBooleanAlgebraOn

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem differences_disjoint_of_le {a b d e : V}
    (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hdb : ⟨d, b⟩ₖ ∈ booleanOrder B m c z) :
    m ‘ ⟨booleanDifference m c a b, booleanDifference m c d e⟩ₖ = z := by
  letI := h.carrierAlgebra
  let aa : {x : V // x ∈ B} := ⟨a, ha⟩
  let bb : {x : V // x ∈ B} := ⟨b, hb⟩
  let dd : {x : V // x ∈ B} := ⟨d, hd⟩
  let ee : {x : V // x ∈ B} := ⟨e, he⟩
  have hh : (aa ⊓ bbᶜ) ⊓ (dd ⊓ eeᶜ) = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      (aa ⊓ bbᶜ) ⊓ (dd ⊓ eeᶜ) ≤ bbᶜ ⊓ bb :=
        inf_le_inf inf_le_right (le_trans inf_le_left (show dd ≤ bb from hdb))
      _ = ⊥ := by simp
  exact congrArg Subtype.val hh

/-- Successive differences of a descending sequence are distinct nonzero
elements. This direction does not require the algebra to be complete. -/
theorem descending_sequence_antichain {κ f : V} (hκ : IsLimitOrdinal κ)
    (hf : IsStrictlyDescendingBooleanSequence f κ B m c z) :
    ∃ H : V, IsBooleanAntichainOn H B m z ∧ H ≋ κ := by
  have hv : ∀ α ∈ κ, f ‘ α ∈ B := fun α hα ↦
    range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hα)
  let D : V → V := fun α ↦ booleanDifference m c (f ‘ α) (f ‘ (succ α))
  have hDB : ∀ α ∈ κ, D α ∈ B := fun α hα ↦
    h.difference_mem (hv α hα) (hv (succ α) (hκ.succ_mem hα))
  have hDz : ∀ α ∈ κ, D α ≠ z := by
    intro α hα hz
    have hDec := hf.2 α hα (succ α) (hκ.succ_mem hα) (by simp)
    have hUp : ⟨f ‘ α, f ‘ (succ α)⟩ₖ ∈ booleanOrder B m c z :=
      mem_booleanOrder.mpr ⟨hv α hα, hv _ (hκ.succ_mem hα), hz⟩
    exact hDec.2 (h.order_antisymm (hv _ (hκ.succ_mem hα)) (hv α hα) hDec.1 hUp)
  have hDisLT : ∀ α ∈ κ, ∀ β ∈ κ, α ∈ β → m ‘ ⟨D α, D β⟩ₖ = z := by
    intro α hα β hβ hαβ
    letI : IsOrdinal α := hκ.1.of_mem hα
    letI : IsOrdinal β := hκ.1.of_mem hβ
    have hSucc : succ α ⊆ β := IsOrdinal.succ_subset_of_mem hαβ
    have hLe : ⟨f ‘ β, f ‘ (succ α)⟩ₖ ∈ booleanOrder B m c z := by
      rcases IsOrdinal.subset_iff.mp hSucc with he | hm
      · simpa only [he] using h.order_refl (hv β hβ)
      · exact (hf.2 (succ α) (hκ.succ_mem hα) β hβ hm).1
    exact h.differences_disjoint_of_le (hv α hα) (hv _ (hκ.succ_mem hα))
      (hv β hβ) (hv _ (hκ.succ_mem hβ)) hLe
  have hDis : ∀ α ∈ κ, ∀ β ∈ κ, α ≠ β → m ‘ ⟨D α, D β⟩ₖ = z := by
    intro α hα β hβ hne
    letI : IsOrdinal α := hκ.1.of_mem hα
    letI : IsOrdinal β := hκ.1.of_mem hβ
    rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hm | he | hm
    · exact hDisLT α hα β hβ hm
    · exact (hne he).elim
    · rw [h.meet_comm (hDB α hα) (hDB β hβ)]
      exact hDisLT β hβ α hα hm
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction κ B D
    (by dsimp [D, booleanDifference]; definability) hDB
  have hgv : ∀ α ∈ κ, g ‘ α = D α := fun α hα ↦
    value_eq_of_kpair_mem hg ((hGraph α hα _).mpr rfl)
  have hi : Injective g := by
    intro α β a hαa hβa
    have hα := (mem_of_mem_functions hg hαa).1
    have hβ := (mem_of_mem_functions hg hβa).1
    have he : D α = D β := ((hGraph α hα a).mp hαa).symm.trans
      ((hGraph β hβ a).mp hβa)
    by_contra hne
    have hm := hDis α hα β hβ hne
    rw [he, h.meet_self (hDB β hβ)] at hm
    exact hDz β hβ hm
  refine ⟨range g, ⟨range_subset_of_mem_function hg, ?_, ?_⟩,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hg, hi, rfl⟩).symm⟩
  · intro hz
    obtain ⟨α, hα, hαz⟩ := function_range_preimage hg hz
    exact hDz α hα ((hgv α hα).symm.trans hαz)
  · intro a ha b hb hab
    obtain ⟨α, hα, hαa⟩ := function_range_preimage hg ha
    obtain ⟨β, hβ, hβb⟩ := function_range_preimage hg hb
    have haD : a = D α := hαa.symm.trans (hgv α hα)
    have hbD : b = D β := hβb.symm.trans (hgv β hβ)
    rw [haD, hbD]
    exact hDis α hα β hβ (fun he ↦ hab (haD.trans (he ▸ hbD.symm)))

end IsBooleanAlgebraOn

section PartitionSize
variable [V ⊧ₘ* 𝗭𝗙]

/-- Adjoining one point preserves an infinite well-orderable cardinality.
This uses the explicit ordinal successor bijection, not AC. -/
theorem insert_cardEQ_of_infinite_cardEQ {H κ : V} (b : V)
    (hκ : IsOrdinal κ) (hωκ : (ω : V) ⊆ κ) (hH : H ≋ κ) :
    insert b H ≋ κ := by
  classical
  obtain ⟨f, hf, hi⟩ := hH.le
  let G : V → V := fun x ↦ if x = b then κ else f ‘ x
  have hOld : ∀ x ∈ insert b H, x ≠ b → x ∈ H := fun x hx hne ↦
    (mem_insert.mp hx).resolve_left hne
  have hv : ∀ x ∈ H, f ‘ x ∈ κ := fun x hx ↦
    range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : Language.Definable (L := ℒₛₑₜ) (fun v : Fin 2 → V ↦
        (v 1 = b ∧ v 0 = κ) ∨ (v 1 ≠ b ∧ v 0 = f ‘ (v 1))) := by definability
    apply hd.of_iff
    intro v
    by_cases he : v 1 = b <;> simp [G, he]
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (insert b H) (succ κ) G hG (by
      intro x hx
      by_cases he : x = b
      · simp [G, he]
      · exact mem_succ_iff.mpr (Or.inr (by simpa [G, he] using hv x (hOld x hx he))))
  have hgi : Injective g := by
    intro x y a hxa hya
    have hx := (mem_of_mem_functions hg hxa).1
    have hy := (mem_of_mem_functions hg hya).1
    have he : G x = G y := ((hGraph x hx a).mp hxa).symm.trans ((hGraph y hy a).mp hya)
    by_cases hxb : x = b
    · by_cases hyb : y = b
      · exact hxb.trans hyb.symm
      · have hh : κ = f ‘ y := by simpa [G, hxb, hyb] using he
        exact (mem_irrefl κ (hh ▸ hv y (hOld y hy hyb))).elim
    · by_cases hyb : y = b
      · have hh : f ‘ x = κ := by simpa [G, hxb, hyb] using he
        exact (mem_irrefl κ (hh ▸ hv x (hOld x hx hxb))).elim
      · apply function_injective_value hf hi (hOld x hx hxb) (hOld y hy hyb)
        simpa [G, hxb, hyb] using he
  letI : IsOrdinal κ := hκ
  exact ⟨(show insert b H ≤# succ κ from ⟨g, hg, hgi⟩).trans
      (succ_cardEQ_self_of_ω_subset hωκ).le,
    hH.ge.trans (cardLE_of_subset (fun x hx ↦ mem_insert.mpr (Or.inr hx)))⟩

theorem IsCompleteBooleanAlgebraOn.partition_of_infinite_antichain
    {B j m c z o H κ : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hκ : IsOrdinal κ) (hωκ : (ω : V) ⊆ κ)
    (hH : IsBooleanAntichainOn H B m z) (he : H ≋ κ) :
    ∃ K : V, IsBooleanPartitionOf K B m c z o ∧ K ≋ κ := by
  obtain ⟨s, hs⟩ := (h.2 H hH.1).1
  by_cases hso : s = o
  · exact ⟨H, ⟨hH, hso ▸ hs⟩, he⟩
  have hb : c ‘ s ∈ B := h.1.compl_mem hs.1.1
  have hbz : c ‘ s ≠ z := by
    intro hbz
    have hh := h.1.join_compl hs.1.1
    rw [hbz, h.1.join_zero hs.1.1] at hh
    exact hso hh
  have hDis : ∀ a ∈ H, m ‘ ⟨a, c ‘ s⟩ₖ = z := fun a ha ↦
    (mem_booleanOrder.mp (hs.1.2 a ha)).2.2
  have hAnti := h.1.antichain_insert hH hb hbz hDis
  refine ⟨insert (c ‘ s) H, ⟨hAnti, ?_⟩, insert_cardEQ_of_infinite_cardEQ _ hκ hωκ he⟩
  refine ⟨⟨h.1.one_mem, fun a ha ↦ h.1.le_one (hAnti.1 a ha)⟩, ?_⟩
  intro d hd
  have hsd := hs.2 d ⟨hd.1, fun a ha ↦ hd.2 a (mem_insert.mpr (Or.inr ha))⟩
  have hbd := hd.2 (c ‘ s) (mem_insert.mpr (Or.inl rfl))
  simpa only [h.1.join_compl hs.1.1] using h.1.join_le hs.1.1 hb hd.1 hsd hbd

/-- For infinite cardinal indices, saturation is equivalently the absence
of antichains of that size. The distinction from partitions disappears
because one may adjoin the complement of the join. -/
theorem IsCompleteBooleanAlgebraOn.saturated_iff_no_antichain
    {B j m c z o κ : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o κ ↔
      ¬ ∃ H : V, IsBooleanAntichainOn H B m z ∧ H ≋ κ := by
  constructor
  · rintro hSat ⟨H, hH, he⟩
    obtain ⟨K, hK, hKe⟩ := h.partition_of_infinite_antichain hκ.1 hωκ hH he
    exact hSat.2.2 K hK hKe
  · intro hNo
    exact ⟨hκ, hωκ, fun H hH he ↦ hNo ⟨H, hH.1, he⟩⟩

/-- In a complete Boolean algebra the descending-chain condition and
partition saturation coincide, with no use of object-level choice. -/
theorem IsCompleteBooleanAlgebraOn.chainCondition_iff_saturated
    {B j m c z o κ : V} (h : IsCompleteBooleanAlgebraOn B j m c z o) :
    HasBooleanCardinalChainCondition B m c z κ ↔
      IsCardinalSaturatedBooleanAlgebraOn B m c z o κ := by
  constructor
  · rintro ⟨hκ, hωκ, hNo⟩
    refine ⟨hκ, hωκ, ?_⟩
    intro H hH he
    obtain ⟨f, hf⟩ := he.symm.exists_bijective
    obtain ⟨g, hg, _⟩ := h.antichain_tail_sequence hκ.1 hH.1 hf.mem_function hf.injective
    exact hNo ⟨g, hg⟩
  · intro hSat
    refine ⟨hSat.1, hSat.2.1, ?_⟩
    rintro ⟨f, hf⟩
    obtain ⟨H, hH, he⟩ := h.1.descending_sequence_antichain
      (isLimitOrdinal_of_isCardinal_of_ω_subset hSat.1 hSat.2.1) hf
    exact (h.saturated_iff_no_antichain hSat.1 hSat.2.1).mp hSat ⟨H, hH, he⟩

theorem IsCompleteBooleanAlgebraOn.saturated_mono
    {B j m c z o κ μ : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hSat : IsCardinalSaturatedBooleanAlgebraOn B m c z o κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) (hκμ : κ ≤# μ) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o μ := by
  apply (h.saturated_iff_no_antichain hμ hωμ).mpr
  rintro ⟨H, hH, he⟩
  obtain ⟨f, hf, hi⟩ := hκμ.trans he.ge
  have hSub := range_subset_of_mem_function hf
  have hAnti : IsBooleanAntichainOn (range f) B m z := by
    refine ⟨subset_trans hSub hH.1, fun hz ↦ hH.2.1 (hSub z hz), ?_⟩
    intro a ha b hb hab
    exact hH.2.2 a (hSub a ha) b (hSub b hb) hab
  exact (h.saturated_iff_no_antichain hSat.1 hSat.2.1).mp hSat
    ⟨range f, hAnti,
      (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hi, rfl⟩).symm⟩

/-- Saturation is a genuine threshold for complete Boolean algebras. -/
theorem IsCompleteBooleanAlgebraOn.saturated_iff_saturation_subset
    {B j m c z o κ : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o κ ↔
      booleanSaturation B m c z o ⊆ κ := by
  exact ⟨fun hSat ↦ (booleanSaturation_spec B m c z o).2 κ hSat,
    fun hs ↦ h.saturated_mono (booleanSaturation_spec B m c z o).1 hκ hωκ
      (cardLE_of_subset hs)⟩

theorem IsCompleteBooleanAlgebraOn.countableChainCondition_iff_saturated
    {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o) :
    HasBooleanCountableChainCondition B m c z ↔
      IsCardinalSaturatedBooleanAlgebraOn B m c z o (hartogs (ω : V)) :=
  h.chainCondition_iff_saturated

end PartitionSize

end LO.FirstOrder.SetTheory
