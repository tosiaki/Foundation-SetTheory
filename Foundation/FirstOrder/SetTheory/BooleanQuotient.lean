module

public import Foundation.FirstOrder.SetTheory.BooleanIdealCongruence

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance binaryOperation_value_definable (op : V) :
    ℒₛₑₜ-function₂[V] (fun a b ↦ op ‘ ⟨a, b⟩ₖ) := by definability
instance unaryOperation_value_definable (op : V) :
    ℒₛₑₜ-function₁[V] (fun a ↦ op ‘ a) := by definability

noncomputable def booleanQuotient (I B j m c : V) : V :=
  quotientSet (booleanIdealRelation I B j m c) B

/-- Lift an internal binary operation to classes without choosing representatives. -/
noncomputable def booleanQuotientBinary (R B op A D : V) : V :=
  quotientLift₂ R B (fun a b ↦ op ‘ ⟨a, b⟩ₖ) A D

noncomputable def booleanQuotientUnary (R B op A : V) : V :=
  quotientLift R B (fun a ↦ op ‘ a) A

instance booleanQuotientBinary.definable : Language.DefinableFunction₅ ℒₛₑₜ
    (booleanQuotientBinary (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun Y R B op A D : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ∃ b ∈ D, ⟨op ‘ ⟨a, b⟩ₖ, z⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanQuotientBinary (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, booleanQuotientBinary, mem_quotientLift₂_iff]

instance booleanQuotientUnary.definable : ℒₛₑₜ-function₄[V] booleanQuotientUnary := by
  have hd : ℒₛₑₜ-relation₅[V] (fun Y R B op A : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ⟨op ‘ a, z⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanQuotientUnary (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanQuotientUnary, mem_quotientLift_iff]

theorem quotientBinary_definable (R B op : V) :
    ℒₛₑₜ-function₂[V] (booleanQuotientBinary R B op) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y A D : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ∃ b ∈ D, ⟨op ‘ ⟨a, b⟩ₖ, z⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanQuotientBinary R B op (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, booleanQuotientBinary, mem_quotientLift₂_iff]

theorem quotientUnary_definable (R B op : V) :
    ℒₛₑₜ-function₁[V] (booleanQuotientUnary R B op) := by
  have hd : ℒₛₑₜ-relation[V] (fun Y A : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ⟨op ‘ a, z⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanQuotientUnary R B op (v 1) ↔ _
  simp only [mem_ext_iff, booleanQuotientUnary, mem_quotientLift_iff]

namespace IsBooleanAlgebraOn
variable {I B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
variable (hI : IsBooleanIdealOn I B j m c z o)
include h hI

/-- The quotient is an internal Boolean algebra and the canonical class map
is an onto homomorphism with kernel exactly I. All witnesses are function
graphs built by Separation; no representative selection is used. -/
theorem quotient_exists :
    let R := booleanIdealRelation I B j m c
    let Q := booleanQuotient I B j m c
    ∃ J M C π : V,
      IsBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) ∧
      IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) ∧
      range π = Q ∧ (∀ a ∈ B, π ‘ a = eqClass R B a) ∧
      booleanKernel π B (eqClass R B z) = I := by
  let R := booleanIdealRelation I B j m c
  let Q := quotientSet R B
  have hR : IsEquivalenceOn R B := h.idealRelation_isEquivalence hI
  have hjClosed : ∀ A ∈ Q, ∀ D ∈ Q, booleanQuotientBinary R B j A D ∈ Q :=
    fun _ hA _ hD ↦ hR.quotientLift₂_mem_quotientSet hR hR
      (fun _ ha _ hb ↦ h.join_mem ha hb)
      (fun _ ha _ hb _ hd _ he ↦ h.idealRelation_join hI ha hb hd he) hA hD
  have hmClosed : ∀ A ∈ Q, ∀ D ∈ Q, booleanQuotientBinary R B m A D ∈ Q :=
    fun _ hA _ hD ↦ hR.quotientLift₂_mem_quotientSet hR hR
      (fun _ ha _ hb ↦ h.meet_mem ha hb)
      (fun _ ha _ hb _ hd _ he ↦ h.idealRelation_meet hI ha hb hd he) hA hD
  have hcClosed : ∀ A ∈ Q, booleanQuotientUnary R B c A ∈ Q :=
    fun _ hA ↦ hR.quotientLift_mem_quotientSet hR (fun _ ha ↦ h.compl_mem ha)
      (fun _ ha _ hb ↦ h.idealRelation_compl hI ha hb) hA
  obtain ⟨J, hJ, hJv⟩ := exists_binaryOperation_on Q (booleanQuotientBinary R B j)
    (quotientBinary_definable R B j) hjClosed
  obtain ⟨M, hM, hMv⟩ := exists_binaryOperation_on Q (booleanQuotientBinary R B m)
    (quotientBinary_definable R B m) hmClosed
  obtain ⟨C, hC, hCg⟩ := graph_exists_mem_function_of_definableFunction Q Q
    (booleanQuotientUnary R B c) (quotientUnary_definable R B c) hcClosed
  have hCv : ∀ A ∈ Q, C ‘ A = booleanQuotientUnary R B c A :=
    fun A hA ↦ value_eq_of_kpair_mem hC ((hCg A hA _).mpr rfl)
  have hj : ∀ a ∈ B, ∀ b ∈ B,
      J ‘ ⟨eqClass R B a, eqClass R B b⟩ₖ = eqClass R B (j ‘ ⟨a, b⟩ₖ) := by
    intro a ha b hb
    rw [hJv _ (eqClass_mem_quotientSet ha) _ (eqClass_mem_quotientSet hb)]
    exact hR.quotientLift₂_eq_eqClass hR hR (fun _ hx _ hy ↦ h.join_mem hx hy)
      (fun _ hx _ hy _ hu _ hv ↦ h.idealRelation_join hI hx hy hu hv) ha hb
  have hm : ∀ a ∈ B, ∀ b ∈ B,
      M ‘ ⟨eqClass R B a, eqClass R B b⟩ₖ = eqClass R B (m ‘ ⟨a, b⟩ₖ) := by
    intro a ha b hb
    rw [hMv _ (eqClass_mem_quotientSet ha) _ (eqClass_mem_quotientSet hb)]
    exact hR.quotientLift₂_eq_eqClass hR hR (fun _ hx _ hy ↦ h.meet_mem hx hy)
      (fun _ hx _ hy _ hu _ hv ↦ h.idealRelation_meet hI hx hy hu hv) ha hb
  have hc : ∀ a ∈ B, C ‘ (eqClass R B a) = eqClass R B (c ‘ a) := by
    intro a ha
    rw [hCv _ (eqClass_mem_quotientSet ha)]
    exact hR.quotientLift_eq_eqClass hR (fun _ hx ↦ h.compl_mem hx)
      (fun _ hx _ hy ↦ h.idealRelation_compl hI hx hy) ha
  have hBA : IsBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) := by
    refine ⟨hJ, hM, hC, eqClass_mem_quotientSet h.zero_mem, eqClass_mem_quotientSet h.one_mem, ?_, ?_, ?_, ?_⟩
    · intro he
      have hr := (hR.eqClass_eq_iff h.one_mem h.zero_mem).mp he.symm
      exact hI.2.2.1 ((h.idealRelation_zero_iff hI h.one_mem).mp hr)
    · intro A hA D hD
      obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
      obtain ⟨b, hb, rfl⟩ := exists_eqClass_of_mem_quotientSet hD
      simp only [hj, hm, ha, hb, h.join_mem, h.meet_mem]
      exact ⟨congrArg (eqClass R B) (h.join_comm ha hb), congrArg (eqClass R B) (h.meet_comm ha hb),
        congrArg (eqClass R B) (h.join_absorb ha hb), congrArg (eqClass R B) (h.meet_absorb ha hb)⟩
    · intro A hA D hD E hE
      obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
      obtain ⟨b, hb, rfl⟩ := exists_eqClass_of_mem_quotientSet hD
      obtain ⟨d, hd, rfl⟩ := exists_eqClass_of_mem_quotientSet hE
      simp only [hj, hm, ha, hb, hd, h.join_mem, h.meet_mem]
      exact ⟨congrArg (eqClass R B) (h.join_assoc ha hb hd), congrArg (eqClass R B) (h.meet_assoc ha hb hd),
        congrArg (eqClass R B) (h.join_distrib ha hb hd), congrArg (eqClass R B) (h.meet_distrib ha hb hd)⟩
    · intro A hA
      obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
      rw [hc a ha, hj a ha _ (h.compl_mem ha), hm a ha _ (h.compl_mem ha), h.join_compl ha, h.meet_compl ha]
      exact ⟨rfl, rfl⟩
  obtain ⟨π, hπ, hπg⟩ := graph_exists_mem_function_of_definableFunction B Q (eqClass R B)
    (by definability) (fun _ ha ↦ eqClass_mem_quotientSet ha)
  have hπv : ∀ a ∈ B, π ‘ a = eqClass R B a :=
    fun a ha ↦ value_eq_of_kpair_mem hπ ((hπg a ha _).mpr rfl)
  have hHom : IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) := by
    refine ⟨hπ, hπv z h.zero_mem, hπv o h.one_mem, ?_, ?_, ?_⟩
    · intro a ha b hb
      rw [hπv _ (h.join_mem ha hb), hπv a ha, hπv b hb, hj a ha b hb]
    · intro a ha b hb
      rw [hπv _ (h.meet_mem ha hb), hπv a ha, hπv b hb, hm a ha b hb]
    · intro a ha
      rw [hπv _ (h.compl_mem ha), hπv a ha, hc a ha]
  have hOnto : range π = Q := by
    apply subset_antisymm (range_subset_of_mem_function hπ)
    intro A hA
    obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
    rw [← hπv a ha]
    exact value_mem_range hπ ha
  have hKer : booleanKernel π B (eqClass R B z) = I := by
    ext a
    rw [mem_booleanKernel]
    constructor
    · intro ha
      rw [hπv a ha.1] at ha
      exact (h.idealRelation_zero_iff hI ha.1).mp ((hR.eqClass_eq_iff ha.1 h.zero_mem).mp ha.2)
    · intro ha
      have haB := hI.1 a ha
      refine ⟨haB, ?_⟩
      rw [hπv a haB]
      exact (hR.eqClass_eq_iff haB h.zero_mem).mpr ((h.idealRelation_zero_iff hI haB).mpr ha)
  exact ⟨J, M, C, π, hBA, hHom, hOnto, hπv, hKer⟩

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
