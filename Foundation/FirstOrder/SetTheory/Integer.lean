module

public import Foundation.FirstOrder.SetTheory.Quotient
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def intPos (p : V) : V := kpair.π₁ p

noncomputable def intNeg (p : V) : V := kpair.π₂ p

instance intPos.definable : ℒₛₑₜ-function₁[V] intPos := by
  simpa [intPos] using (show ℒₛₑₜ-function₁[V] kpair.π₁ from inferInstance)

instance intNeg.definable : ℒₛₑₜ-function₁[V] intNeg := by
  simpa [intNeg] using (show ℒₛₑₜ-function₁[V] kpair.π₂ from inferInstance)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma intPos_kpair (a b : V) : intPos ⟨a, b⟩ₖ = a := by
  simp [intPos]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma intNeg_kpair (a b : V) : intNeg ⟨a, b⟩ₖ = b := by
  simp [intNeg]

lemma cardAdd_mem_ω {a b : V} (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    cardAdd a b ∈ (ω : V) := by
  let ao : Ordinal V := ⟨a, IsOrdinal.of_mem haω⟩
  let bo : Ordinal V := ⟨b, IsOrdinal.of_mem hbω⟩
  simpa [cardAdd_eq_addValue_of_mem_ω (V := V) haω hbω] using
    Ordinal.addValue_mem_ω (α := ao) (β := bo) haω hbω

lemma cardMul_mem_ω {a b : V} (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    cardMul a b ∈ (ω : V) := by
  let ao : Ordinal V := ⟨a, IsOrdinal.of_mem haω⟩
  let bo : Ordinal V := ⟨b, IsOrdinal.of_mem hbω⟩
  simpa [cardMul_eq_mulValue_of_mem_ω (V := V) haω hbω] using
    Ordinal.mulValue_mem_ω (α := ao) (β := bo) haω hbω

lemma cardAdd_comm_of_mem_ω {a b : V} (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    cardAdd a b = cardAdd b a :=
  cardAdd_comm_of_isCardinal (V := V)
    (isCardinal_of_mem_ω (V := V) haω)
    (isCardinal_of_mem_ω (V := V) hbω)

lemma cardMul_comm_of_mem_ω {a b : V} (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    cardMul a b = cardMul b a :=
  cardMul_comm_of_isCardinal (V := V)
    (isCardinal_of_mem_ω (V := V) haω)
    (isCardinal_of_mem_ω (V := V) hbω)

lemma cardAdd_assoc_of_mem_ω {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V)) :
    cardAdd (cardAdd a b) c = cardAdd a (cardAdd b c) :=
  cardAdd_assoc_of_isCardinal (V := V)
    (isCardinal_of_mem_ω (V := V) haω)
    (isCardinal_of_mem_ω (V := V) hbω)
    (isCardinal_of_mem_ω (V := V) hcω)

lemma cardMul_assoc_of_mem_ω {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V)) :
    cardMul (cardMul a b) c = cardMul a (cardMul b c) :=
  cardMul_assoc_of_isCardinal (V := V)
    (isCardinal_of_mem_ω (V := V) haω)
    (isCardinal_of_mem_ω (V := V) hbω)
    (isCardinal_of_mem_ω (V := V) hcω)

lemma cardMul_distrib_left_of_mem_ω {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V)) :
    cardMul a (cardAdd b c) = cardAdd (cardMul a b) (cardMul a c) :=
  cardMul_distrib_left_of_isCardinal (V := V)
    (isCardinal_of_mem_ω (V := V) haω)
    (isCardinal_of_mem_ω (V := V) hbω)
    (isCardinal_of_mem_ω (V := V) hcω)

lemma cardMul_distrib_right_of_mem_ω {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V)) :
    cardMul (cardAdd a b) c = cardAdd (cardMul a c) (cardMul b c) := by
  calc
    cardMul (cardAdd a b) c = cardMul c (cardAdd a b) := by
      rw [cardMul_comm_of_mem_ω (V := V) (cardAdd_mem_ω (V := V) haω hbω) hcω]
    _ = cardAdd (cardMul c a) (cardMul c b) := by
      rw [cardMul_distrib_left_of_mem_ω (V := V) hcω haω hbω]
    _ = cardAdd (cardMul a c) (cardMul b c) := by
      rw [cardMul_comm_of_mem_ω (V := V) hcω haω, cardMul_comm_of_mem_ω (V := V) hcω hbω]

lemma cardAdd_exchange_of_mem_ω {a b c d : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V)) (hdω : d ∈ (ω : V)) :
    cardAdd (cardAdd a b) (cardAdd c d) = cardAdd (cardAdd a c) (cardAdd b d) := by
  calc
    cardAdd (cardAdd a b) (cardAdd c d)
        = cardAdd a (cardAdd b (cardAdd c d)) := by
            rw [cardAdd_assoc_of_mem_ω (V := V) haω hbω (cardAdd_mem_ω (V := V) hcω hdω)]
    _ = cardAdd a (cardAdd (cardAdd b c) d) := by
          rw [← cardAdd_assoc_of_mem_ω (V := V) hbω hcω hdω]
    _ = cardAdd (cardAdd a (cardAdd b c)) d := by
          rw [← cardAdd_assoc_of_mem_ω (V := V) haω (cardAdd_mem_ω (V := V) hbω hcω) hdω]
    _ = cardAdd (cardAdd (cardAdd a b) c) d := by
          rw [cardAdd_assoc_of_mem_ω (V := V) haω hbω hcω]
    _ = cardAdd (cardAdd a (cardAdd b c)) d := by
          rw [← cardAdd_assoc_of_mem_ω (V := V) haω hbω hcω]
    _ = cardAdd (cardAdd a (cardAdd c b)) d := by
          rw [cardAdd_comm_of_mem_ω (V := V) hbω hcω]
    _ = cardAdd (cardAdd (cardAdd a c) b) d := by
          rw [cardAdd_assoc_of_mem_ω (V := V) haω hcω hbω]
    _ = cardAdd (cardAdd a c) (cardAdd b d) := by
          rw [cardAdd_assoc_of_mem_ω (V := V) (cardAdd_mem_ω (V := V) haω hcω) hbω hdω]

lemma cardAdd_reassoc_four_of_mem_ω {a b c d : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V)) (hdω : d ∈ (ω : V)) :
    cardAdd (cardAdd a b) (cardAdd c d) = cardAdd (cardAdd b c) (cardAdd a d) := by
  calc
    cardAdd (cardAdd a b) (cardAdd c d)
        = cardAdd (cardAdd a c) (cardAdd b d) :=
          cardAdd_exchange_of_mem_ω (V := V) haω hbω hcω hdω
    _ = cardAdd (cardAdd c a) (cardAdd b d) := by
          rw [cardAdd_comm_of_mem_ω (V := V) haω hcω]
    _ = cardAdd (cardAdd c b) (cardAdd a d) := by
          exact cardAdd_exchange_of_mem_ω (V := V) hcω haω hbω hdω
    _ = cardAdd (cardAdd b c) (cardAdd a d) := by
          rw [cardAdd_comm_of_mem_ω (V := V) hcω hbω]

lemma cardMul_swap_left_of_mem_ω {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V)) :
    cardMul (cardMul a b) c = cardMul b (cardMul a c) := by
  rw [cardMul_comm_of_mem_ω (V := V) haω hbω]
  rw [cardMul_assoc_of_mem_ω (V := V) hbω haω hcω]

lemma cardAdd_zero_right_of_mem_ω {a : V} (haω : a ∈ (ω : V)) :
    cardAdd a 0 = a := by
  rw [cardAdd_eq_addValue_of_mem_ω (V := V) haω zero_mem_ω]
  change Ordinal.addValue ⟨a, IsOrdinal.of_mem haω⟩ ⊥ = a
  simp

lemma cardAdd_zero_left_of_mem_ω {a : V} (haω : a ∈ (ω : V)) :
    cardAdd 0 a = a := by
  rw [cardAdd_comm_of_mem_ω (V := V) zero_mem_ω haω]
  exact cardAdd_zero_right_of_mem_ω (V := V) haω

lemma cardMul_zero_right_of_mem_ω {a : V} (haω : a ∈ (ω : V)) :
    cardMul a 0 = 0 := by
  rw [cardMul_eq_mulValue_of_mem_ω (V := V) haω zero_mem_ω]
  change Ordinal.mulValue ⟨a, IsOrdinal.of_mem haω⟩ ⊥ = 0
  simp

lemma cardMul_zero_left_of_mem_ω {a : V} (haω : a ∈ (ω : V)) :
    cardMul 0 a = 0 := by
  rw [cardMul_comm_of_mem_ω (V := V) zero_mem_ω haω]
  exact cardMul_zero_right_of_mem_ω (V := V) haω

lemma cardMul_one_right_of_mem_ω {a : V} (haω : a ∈ (ω : V)) :
    cardMul a 1 = a := by
  let ao : Ordinal V := ⟨a, IsOrdinal.of_mem haω⟩
  have honeV : (1 : V) = succ (0 : V) := by
    simpa using (num_succ_def (V := V) 0)
  have hone :
      (⟨(1 : V), IsOrdinal.of_mem one_mem_ω⟩ : Ordinal V) =
        (⟨succ (0 : V), IsOrdinal.of_mem (ω_succ_closed zero_mem_ω)⟩ : Ordinal V) := by
    ext z
    simpa using congrArg (fun t : V => z ∈ t) honeV
  have hsucc0 :
      (⟨succ (0 : V), IsOrdinal.of_mem (ω_succ_closed zero_mem_ω)⟩ : Ordinal V) =
        (⊥ : Ordinal V).succ := by
    ext z
    simp [Ordinal.bot_val_eq]
    rfl
  calc
    cardMul a 1 = Ordinal.mulValue ao ⟨(1 : V), IsOrdinal.of_mem one_mem_ω⟩ := by
      rw [cardMul_eq_mulValue_of_mem_ω (V := V) haω one_mem_ω]
    _ = Ordinal.mulValue ao ⟨succ (0 : V), IsOrdinal.of_mem (ω_succ_closed zero_mem_ω)⟩ := by
          rw [hone]
    _ = Ordinal.mulValue ao (⊥ : Ordinal V).succ := by
          rw [hsucc0]
    _ = IsOrdinal.ordinalAddValue (Ordinal.mulValue ao ⊥) a := by
          simp [ao]
    _ = IsOrdinal.ordinalAddValue 0 a := by
          rw [Ordinal.mulValue_bot]
    _ = Ordinal.addValue ⟨(0 : V), IsOrdinal.of_mem zero_mem_ω⟩ ao := by
          rfl
    _ = cardAdd 0 a := by
          symm
          rw [cardAdd_eq_addValue_of_mem_ω (V := V) zero_mem_ω haω]
    _ = cardAdd a 0 := by
          rw [cardAdd_comm_of_mem_ω (V := V) zero_mem_ω haω]
    _ = Ordinal.addValue ao ⊥ := by
          rw [cardAdd_eq_addValue_of_mem_ω (V := V) haω zero_mem_ω]
          rfl
    _ = ao.val := by
          exact Ordinal.addValue_bot ao
    _ = a := by
          rfl

lemma cardMul_one_left_of_mem_ω {a : V} (haω : a ∈ (ω : V)) :
    cardMul 1 a = a := by
  rw [cardMul_comm_of_mem_ω (V := V) one_mem_ω haω]
  exact cardMul_one_right_of_mem_ω (V := V) haω

omit [V ⊧ₘ* 𝗭𝗙] in
lemma zero_mem_of_ne_zero_mem_ω {n : V} (hnω : n ∈ (ω : V)) (hn0 : n ≠ (0 : V)) :
    (0 : V) ∈ n := by
  letI : IsOrdinal n := IsOrdinal.of_mem hnω
  have hnne : n ≠ ∅ := by simpa [zero_def] using hn0
  have hnnonempty : IsNonempty n := ne_empty_iff_isNonempty.mp hnne
  simpa [zero_def] using (IsOrdinal.empty_mem_iff_nonempty (α := n)).2 hnnonempty

omit [V ⊧ₘ* 𝗭𝗙] in
lemma one_subset_of_ne_zero_mem_ω {n : V} (hnω : n ∈ (ω : V)) (hn0 : n ≠ (0 : V)) :
    (1 : V) ⊆ n := by
  intro z hz
  have h0n : (0 : V) ∈ n := zero_mem_of_ne_zero_mem_ω (V := V) hnω hn0
  have hz0 : z = (0 : V) := by
    simpa [one_def] using hz
  simpa [hz0] using h0n

lemma cardAdd_cancel_left_of_mem_ω {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V))
    (hEq : cardAdd a b = cardAdd a c) :
    b = c := by
  by_contra hbc
  let ao : Ordinal V := ⟨a, IsOrdinal.of_mem haω⟩
  let bo : Ordinal V := ⟨b, IsOrdinal.of_mem hbω⟩
  let co : Ordinal V := ⟨c, IsOrdinal.of_mem hcω⟩
  letI : IsOrdinal b := bo.ordinal
  letI : IsOrdinal c := co.ordinal
  rcases IsOrdinal.subset_or_supset (α := b) (β := c) with (hbcSub | hcbSub)
  · have hbcMem : b ∈ c := by
      rcases (IsOrdinal.subset_iff (α := b) (β := c)).1 hbcSub with (hEq' | hMem)
      · exact False.elim (hbc hEq')
      · exact hMem
    have hlt : Ordinal.addValue ao bo ∈ Ordinal.addValue ao co := by
      exact Ordinal.addValue_strictIncreasing_right (α := ao) (β := bo) (γ := co) <|
        by simpa [Ordinal.lt_def] using hbcMem
    have hEq' : Ordinal.addValue ao bo = Ordinal.addValue ao co := by
      simpa [cardAdd_eq_addValue_of_mem_ω (V := V) haω hbω,
        cardAdd_eq_addValue_of_mem_ω (V := V) haω hcω] using hEq
    have : Ordinal.addValue ao bo ∈ Ordinal.addValue ao bo := by simp [hEq'] at hlt
    exact mem_irrefl _ this
  · have hcbMem : c ∈ b := by
      rcases (IsOrdinal.subset_iff (α := c) (β := b)).1 hcbSub with (hEq' | hMem)
      · exact False.elim (hbc hEq'.symm)
      · exact hMem
    have hlt : Ordinal.addValue ao co ∈ Ordinal.addValue ao bo := by
      exact Ordinal.addValue_strictIncreasing_right (α := ao) (β := co) (γ := bo) <|
        by simpa [Ordinal.lt_def] using hcbMem
    have hEq' : Ordinal.addValue ao co = Ordinal.addValue ao bo := by
      simpa [cardAdd_eq_addValue_of_mem_ω (V := V) haω hbω,
        cardAdd_eq_addValue_of_mem_ω (V := V) haω hcω] using hEq.symm
    have : Ordinal.addValue ao co ∈ Ordinal.addValue ao co := by simp [hEq'] at hlt
    exact mem_irrefl _ this

lemma cardAdd_cancel_right_of_mem_ω {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V))
    (hEq : cardAdd a b = cardAdd c b) :
    a = c := by
  apply cardAdd_cancel_left_of_mem_ω (V := V) hbω haω hcω
  simpa [cardAdd_comm_of_mem_ω (V := V) haω hbω,
    cardAdd_comm_of_mem_ω (V := V) hcω hbω] using hEq

lemma cardMul_cancel_left_of_mem_ω_of_ne_zero {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V))
    (ha0 : a ≠ (0 : V)) (hEq : cardMul a b = cardMul a c) :
    b = c := by
  by_contra hbc
  let ao : Ordinal V := ⟨a, IsOrdinal.of_mem haω⟩
  let bo : Ordinal V := ⟨b, IsOrdinal.of_mem hbω⟩
  let co : Ordinal V := ⟨c, IsOrdinal.of_mem hcω⟩
  letI : IsOrdinal b := bo.ordinal
  letI : IsOrdinal c := co.ordinal
  have haPos : (0 : V) ∈ a := zero_mem_of_ne_zero_mem_ω (V := V) haω ha0
  have hStepExtend : ∀ u x : V, u ∈ x → u ∈ IsOrdinal.OrdinalMulSuccStep a x := by
    intro u x hux
    simpa [IsOrdinal.OrdinalMulSuccStep] using
      IsOrdinal.ordinalAddValue_extend_left_of_pos a ao.ordinal haPos u x hux
  rcases IsOrdinal.subset_or_supset (α := b) (β := c) with (hbcSub | hcbSub)
  · have hbcMem : b ∈ c := by
      rcases (IsOrdinal.subset_iff (α := b) (β := c)).1 hbcSub with (hEq' | hMem)
      · exact False.elim (hbc hEq')
      · exact hMem
    have hlt : IsOrdinal.ordinalMulValue a b ∈ IsOrdinal.ordinalMulValue a c := by
      exact IsOrdinal.ordinalMulValue_strictIncreasing_right_of_left_pos
        a ao.ordinal haPos hStepExtend co.ordinal hbcMem
    have hEq' : IsOrdinal.ordinalMulValue a b = IsOrdinal.ordinalMulValue a c := by
      simpa [cardMul_eq_mulValue_of_mem_ω (V := V) haω hbω,
        cardMul_eq_mulValue_of_mem_ω (V := V) haω hcω] using hEq
    have : IsOrdinal.ordinalMulValue a b ∈ IsOrdinal.ordinalMulValue a b := by simp [hEq'] at hlt
    exact mem_irrefl _ this
  · have hcbMem : c ∈ b := by
      rcases (IsOrdinal.subset_iff (α := c) (β := b)).1 hcbSub with (hEq' | hMem)
      · exact False.elim (hbc hEq'.symm)
      · exact hMem
    have hlt : IsOrdinal.ordinalMulValue a c ∈ IsOrdinal.ordinalMulValue a b := by
      exact IsOrdinal.ordinalMulValue_strictIncreasing_right_of_left_pos
        a ao.ordinal haPos hStepExtend bo.ordinal hcbMem
    have hEq' : IsOrdinal.ordinalMulValue a c = IsOrdinal.ordinalMulValue a b := by
      simpa [cardMul_eq_mulValue_of_mem_ω (V := V) haω hbω,
        cardMul_eq_mulValue_of_mem_ω (V := V) haω hcω] using hEq.symm
    have : IsOrdinal.ordinalMulValue a c ∈ IsOrdinal.ordinalMulValue a c := by simp [hEq'] at hlt
    exact mem_irrefl _ this

lemma cardMul_cancel_right_of_mem_ω_of_ne_zero {a b c : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hcω : c ∈ (ω : V))
    (ha0 : a ≠ (0 : V)) (hEq : cardMul b a = cardMul c a) :
    b = c := by
  apply cardMul_cancel_left_of_mem_ω_of_ne_zero (V := V) haω hbω hcω ha0
  simpa [cardMul_comm_of_mem_ω (V := V) hbω haω,
    cardMul_comm_of_mem_ω (V := V) hcω haω] using hEq

lemma cardMul_ne_zero_of_mem_ω_of_ne_zero {a b : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V))
    (ha0 : a ≠ (0 : V)) (hb0 : b ≠ (0 : V)) :
    cardMul a b ≠ (0 : V) := by
  intro hab0
  have haEq0 : a = 0 := by
    apply cardMul_cancel_right_of_mem_ω_of_ne_zero (V := V) hbω haω zero_mem_ω hb0
    simpa [cardMul_zero_left_of_mem_ω (V := V) hbω] using hab0
  exact ha0 haEq0

noncomputable def integerRep : V := (ω : V) ×ˢ (ω : V)

@[definability] instance integerRep.definable :
    ℒₛₑₜ-predicate[V] (· = integerRep) := by
  change ℒₛₑₜ-predicate[V] (· = (ω : V) ×ˢ (ω : V))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_integerRep_iff {p : V} :
    p ∈ (integerRep : V) ↔ ∃ a ∈ (ω : V), ∃ b ∈ (ω : V), p = ⟨a, b⟩ₖ := by
  constructor
  · intro hp
    rcases mem_prod_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
    exact ⟨a, haω, b, hbω, rfl⟩
  · rintro ⟨a, haω, b, hbω, rfl⟩
    exact mem_prod_iff.mpr ⟨a, haω, b, hbω, rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma kpair_mem_integerRep_iff {a b : V} :
    ⟨a, b⟩ₖ ∈ (integerRep : V) ↔ a ∈ (ω : V) ∧ b ∈ (ω : V) := by
  constructor
  · intro hp
    rcases mem_prod_iff.mp hp with ⟨x, hxω, y, hyω, hxy⟩
    rcases kpair_inj hxy with ⟨rfl, rfl⟩
    exact ⟨hxω, hyω⟩
  · rintro ⟨haω, hbω⟩
    exact mem_prod_iff.mpr ⟨a, haω, b, hbω, rfl⟩

noncomputable def integerRel : V :=
  {r ∈ integerRep ×ˢ integerRep ;
    cardAdd (intPos (kpair.π₁ r)) (intNeg (kpair.π₂ r)) =
      cardAdd (intPos (kpair.π₂ r)) (intNeg (kpair.π₁ r))}

instance integerRel.definable :
    ℒₛₑₜ-predicate[V] (· = integerRel) := by
  change ℒₛₑₜ-predicate[V]
    (· = {r ∈ (integerRep : V) ×ˢ integerRep ;
      cardAdd (intPos (kpair.π₁ r)) (intNeg (kpair.π₂ r)) =
        cardAdd (intPos (kpair.π₂ r)) (intNeg (kpair.π₁ r))})
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma integerRel_subset_prod : (integerRel : V) ⊆ integerRep ×ˢ integerRep := sep_subset

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma kpair_mem_integerRel_iff {a b c d : V} :
    ⟨⟨a, b⟩ₖ, ⟨c, d⟩ₖ⟩ₖ ∈ (integerRel : V) ↔
      a ∈ (ω : V) ∧ b ∈ (ω : V) ∧ c ∈ (ω : V) ∧ d ∈ (ω : V) ∧
        cardAdd a d = cardAdd c b := by
  constructor
  · intro h
    rcases mem_sep_iff.mp h with ⟨hprod, hEq⟩
    have hab : ⟨a, b⟩ₖ ∈ integerRep := (kpair_mem_iff.mp hprod).1
    have hcd : ⟨c, d⟩ₖ ∈ integerRep := (kpair_mem_iff.mp hprod).2
    exact ⟨(kpair_mem_integerRep_iff.mp hab).1,
      (kpair_mem_integerRep_iff.mp hab).2,
      (kpair_mem_integerRep_iff.mp hcd).1,
      (kpair_mem_integerRep_iff.mp hcd).2,
      by simpa [integerRel, intPos, intNeg] using hEq⟩
  · rintro ⟨haω, hbω, hcω, hdω, hEq⟩
    refine mem_sep_iff.mpr ?_
    refine ⟨?_, ?_⟩
    · simpa [integerRep, mem_prod_iff] using
        And.intro (And.intro haω hbω) (And.intro hcω hdω)
    · simpa [intPos, intNeg] using hEq

lemma integerRel_isEquivalenceOn : IsEquivalenceOn (integerRel : V) integerRep := by
  refine ⟨integerRel_subset_prod, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
    exact (kpair_mem_integerRel_iff (V := V)).2 ⟨haω, hbω, haω, hbω, rfl⟩
  · intro p hp q hq hpq
    rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
    rcases mem_integerRep_iff.mp hq with ⟨c, hcω, d, hdω, rfl⟩
    rcases (kpair_mem_integerRel_iff (V := V)).1 hpq with ⟨-, -, -, -, hEq⟩
    exact (kpair_mem_integerRel_iff (V := V)).2 ⟨hcω, hdω, haω, hbω, hEq.symm⟩
  · intro p hp q hq r hr hpq hqr
    rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
    rcases mem_integerRep_iff.mp hq with ⟨c, hcω, d, hdω, rfl⟩
    rcases mem_integerRep_iff.mp hr with ⟨e, heω, f, hfω, rfl⟩
    rcases (kpair_mem_integerRel_iff (V := V)).1 hpq with ⟨-, -, -, -, hxy⟩
    rcases (kpair_mem_integerRel_iff (V := V)).1 hqr with ⟨-, -, -, -, hyz⟩
    have hmain : cardAdd d (cardAdd a f) = cardAdd d (cardAdd e b) := by
      calc
        cardAdd d (cardAdd a f)
            = cardAdd (cardAdd d a) f := (cardAdd_assoc_of_mem_ω (V := V) hdω haω hfω).symm
        _   = cardAdd (cardAdd a d) f := by
              rw [cardAdd_comm_of_mem_ω (V := V) hdω haω]
        _   = cardAdd (cardAdd c b) f := by rw [hxy]
        _   = cardAdd c (cardAdd b f) := cardAdd_assoc_of_mem_ω (V := V) hcω hbω hfω
        _   = cardAdd c (cardAdd f b) := by
              rw [cardAdd_comm_of_mem_ω (V := V) hbω hfω]
        _   = cardAdd (cardAdd c f) b := (cardAdd_assoc_of_mem_ω (V := V) hcω hfω hbω).symm
        _   = cardAdd (cardAdd e d) b := by rw [hyz]
        _   = cardAdd e (cardAdd d b) := cardAdd_assoc_of_mem_ω (V := V) heω hdω hbω
        _   = cardAdd e (cardAdd b d) := by
              rw [cardAdd_comm_of_mem_ω (V := V) hdω hbω]
        _   = cardAdd (cardAdd e b) d := (cardAdd_assoc_of_mem_ω (V := V) heω hbω hdω).symm
        _   = cardAdd d (cardAdd e b) := by
              rw [cardAdd_comm_of_mem_ω (V := V) (cardAdd_mem_ω (V := V) heω hbω) hdω]
    have hEq : cardAdd a f = cardAdd e b := by
      exact cardAdd_cancel_left_of_mem_ω (V := V) hdω
        (cardAdd_mem_ω (V := V) haω hfω)
        (cardAdd_mem_ω (V := V) heω hbω) hmain
    exact (kpair_mem_integerRel_iff (V := V)).2 ⟨haω, hbω, heω, hfω, hEq⟩

noncomputable def integers : V :=
  quotientSet integerRel integerRep

noncomputable def integerMk (a b : V) : V :=
  eqClass integerRel integerRep ⟨a, b⟩ₖ

omit [V ⊧ₘ* 𝗭𝗙] in
lemma integerMk_mem_integers {a b : V} (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    integerMk a b ∈ (integers : V) := by
  apply eqClass_mem_quotientSet
  simpa using And.intro haω hbω

lemma integerMk_eq_iff {a b c d : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V))
    (hcω : c ∈ (ω : V)) (hdω : d ∈ (ω : V)) :
    integerMk a b = integerMk c d ↔ cardAdd a d = cardAdd c b := by
  have hEqv := integerRel_isEquivalenceOn (V := V)
  have hab : ⟨a, b⟩ₖ ∈ (integerRep : V) := by simpa using And.intro haω hbω
  have hcd : ⟨c, d⟩ₖ ∈ (integerRep : V) := by simpa using And.intro hcω hdω
  constructor
  · intro hEq
    have hRel : ⟨⟨a, b⟩ₖ, ⟨c, d⟩ₖ⟩ₖ ∈ (integerRel : V) := by
      exact (IsEquivalenceOn.eqClass_eq_iff (R := integerRel) (X := integerRep) hEqv hab hcd).1 hEq
    exact (kpair_mem_integerRel_iff (V := V)).1 hRel |>.2.2.2.2
  · intro hRel
    exact (IsEquivalenceOn.eqClass_eq_iff (R := integerRel) (X := integerRep) hEqv hab hcd).2 <|
      (kpair_mem_integerRel_iff (V := V)).2 ⟨haω, hbω, hcω, hdω, hRel⟩

noncomputable def integerOfNat (n : V) : V :=
  integerMk n 0

omit [V ⊧ₘ* 𝗭𝗙] in
lemma integerOfNat_mem_integers {n : V} (hnω : n ∈ (ω : V)) :
    integerOfNat n ∈ (integers : V) :=
  integerMk_mem_integers (V := V) hnω zero_mem_ω

omit [V ⊧ₘ* 𝗭𝗙] in
lemma exists_integerMk_of_mem_integers {z : V} (hz : z ∈ (integers : V)) :
    ∃ a ∈ (ω : V), ∃ b ∈ (ω : V), z = integerMk a b := by
  rcases exists_eqClass_of_mem_quotientSet hz with ⟨p, hp, rfl⟩
  rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
  exact ⟨a, haω, b, hbω, rfl⟩

lemma integerOfNat_eq_iff {m n : V} (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerOfNat m = integerOfNat n ↔ m = n := by
  constructor
  · intro hEq
    have hNat : cardAdd m 0 = cardAdd n 0 := by
      exact (integerMk_eq_iff (V := V) hmω zero_mem_ω hnω zero_mem_ω).1 hEq
    exact cardAdd_cancel_right_of_mem_ω (V := V) hmω zero_mem_ω hnω hNat
  · intro hmn
    simp [integerOfNat, hmn]

lemma integerOfNat_ne_zero {n : V} (hnω : n ∈ (ω : V)) (hn0 : n ≠ (0 : V)) :
    integerOfNat n ≠ integerOfNat 0 := by
  intro hEq
  exact hn0 ((integerOfNat_eq_iff (V := V) hnω zero_mem_ω).1 hEq)

lemma integers_cardEQ_omega :
    (integers : V) ≋ (ω : V) := by
  let Q : V → V := fun p ↦ eqClass integerRel integerRep p
  have hQdef : ℒₛₑₜ-function₁[V] Q := by
    change ℒₛₑₜ-function₁[V] (fun p ↦ eqClass (integerRel : V) (integerRep : V) p)
    definability
  have hQmem : ∀ p ∈ (integerRep : V), Q p ∈ (integers : V) := by
    intro p hp
    exact eqClass_mem_quotientSet hp
  rcases graph_exists_mem_function_of_definableFunction
      (integerRep : V) (integers : V) Q hQdef hQmem with
    ⟨q, hqFun, hqGraph⟩
  have hqRange : range q = (integers : V) := by
    apply subset_antisymm
    · intro A hA
      rcases mem_range_iff.mp hA with ⟨p, hpA⟩
      have hpRep : p ∈ (integerRep : V) := (mem_of_mem_functions hqFun hpA).1
      have hAeq : A = Q p := (hqGraph p hpRep A).1 hpA
      rw [hAeq]
      exact hQmem p hpRep
    · intro A hA
      rcases exists_eqClass_of_mem_quotientSet hA with ⟨p, hpRep, hAeq⟩
      refine mem_range_iff.mpr ⟨p, ?_⟩
      exact (hqGraph p hpRep A).2 (by simpa [Q] using hAeq)
  have hRepLeω : (integerRep : V) ≤# (ω : V) := by
    have hωprod : ((ω : V) ×ˢ (ω : V)) ≋ (ω : V) :=
      prod_cardEQ_self_of_isCardinal_of_ω_subset (V := V)
        (isCardinal_ω (V := V)) (fun x hx ↦ hx)
    simpa [integerRep] using hωprod.le
  have hUpper : (integers : V) ≤# (ω : V) := by
    have hRangeLeω : range q ≤# (ω : V) :=
      range_cardLE_omega_of_mem_function_of_cardLE_omega (V := V) hRepLeω hqFun
    simpa [hqRange] using hRangeLeω
  let N : V → V := fun n ↦ integerOfNat n
  have hNdef : ℒₛₑₜ-function₁[V] N := by
    change ℒₛₑₜ-function₁[V] (fun n ↦ eqClass (integerRel : V) (integerRep : V) ⟨n, (0 : V)⟩ₖ)
    definability
  have hNmem : ∀ n ∈ (ω : V), N n ∈ (integers : V) := by
    intro n hnω
    exact integerOfNat_mem_integers (V := V) hnω
  rcases graph_exists_mem_function_of_definableFunction
      (ω : V) (integers : V) N hNdef hNmem with
    ⟨n, hnFun, hnGraph⟩
  have hnInj : Injective n := by
    intro m₁ m₂ z hm₁ hm₂
    have hm₁ω : m₁ ∈ (ω : V) := (mem_of_mem_functions hnFun hm₁).1
    have hm₂ω : m₂ ∈ (ω : V) := (mem_of_mem_functions hnFun hm₂).1
    have hz₁ : z = N m₁ := (hnGraph m₁ hm₁ω z).1 hm₁
    have hz₂ : z = N m₂ := (hnGraph m₂ hm₂ω z).1 hm₂
    have hNatEq : integerOfNat m₁ = integerOfNat m₂ := by
      simpa [N] using hz₁.symm.trans hz₂
    exact (integerOfNat_eq_iff (V := V) hm₁ω hm₂ω).1 hNatEq
  exact ⟨hUpper, ⟨n, hnFun, hnInj⟩⟩

noncomputable def integerAddRep (p q : V) : V :=
  ⟨cardAdd (intPos p) (intPos q), cardAdd (intNeg p) (intNeg q)⟩ₖ

instance integerAddRep.definable : ℒₛₑₜ-function₂[V] integerAddRep := by
  change ℒₛₑₜ-function₂[V] (fun p q ↦
    ⟨cardAdd (intPos p) (intPos q), cardAdd (intNeg p) (intNeg q)⟩ₖ)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma integerAddRep_kpair (a b c d : V) :
    integerAddRep ⟨a, b⟩ₖ ⟨c, d⟩ₖ = ⟨cardAdd a c, cardAdd b d⟩ₖ := by
  simp [integerAddRep]

lemma integerAddRep_mem_integerRep {p q : V} (hp : p ∈ (integerRep : V)) (hq : q ∈ (integerRep : V)) :
    integerAddRep p q ∈ (integerRep : V) := by
  rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
  rcases mem_integerRep_iff.mp hq with ⟨c, hcω, d, hdω, rfl⟩
  simpa [integerAddRep] using (kpair_mem_integerRep_iff (V := V)).2
    ⟨cardAdd_mem_ω (V := V) haω hcω, cardAdd_mem_ω (V := V) hbω hdω⟩

lemma integerAddRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (integerRep : V)) (hp₂ : p₂ ∈ (integerRep : V))
    (hq₁ : q₁ ∈ (integerRep : V)) (hq₂ : q₂ ∈ (integerRep : V))
    (hpp : ⟨p₁, p₂⟩ₖ ∈ (integerRel : V)) (hqq : ⟨q₁, q₂⟩ₖ ∈ (integerRel : V)) :
    ⟨integerAddRep p₁ q₁, integerAddRep p₂ q₂⟩ₖ ∈ (integerRel : V) := by
  rcases mem_integerRep_iff.mp hp₁ with ⟨a, haω, b, hbω, rfl⟩
  rcases mem_integerRep_iff.mp hp₂ with ⟨c, hcω, d, hdω, rfl⟩
  rcases mem_integerRep_iff.mp hq₁ with ⟨e, heω, f, hfω, rfl⟩
  rcases mem_integerRep_iff.mp hq₂ with ⟨g, hgω, h, hhω, rfl⟩
  rcases (kpair_mem_integerRel_iff (V := V)).1 hpp with ⟨_, _, _, _, hppEq⟩
  rcases (kpair_mem_integerRel_iff (V := V)).1 hqq with ⟨_, _, _, _, hqqEq⟩
  have hEq :
      cardAdd (cardAdd a e) (cardAdd d h) = cardAdd (cardAdd c g) (cardAdd b f) := by
    calc
    cardAdd (cardAdd a e) (cardAdd d h)
        = cardAdd (cardAdd a d) (cardAdd e h) :=
            cardAdd_exchange_of_mem_ω (V := V) haω heω hdω hhω
    _ = cardAdd (cardAdd c b) (cardAdd g f) := by rw [hppEq, hqqEq]
    _ = cardAdd (cardAdd c g) (cardAdd b f) := by
          exact (cardAdd_exchange_of_mem_ω (V := V) hcω hbω hgω hfω)
  simpa [integerAddRep] using (kpair_mem_integerRel_iff (V := V)).2 ⟨
    cardAdd_mem_ω (V := V) haω heω,
    cardAdd_mem_ω (V := V) hbω hfω,
    cardAdd_mem_ω (V := V) hcω hgω,
    cardAdd_mem_ω (V := V) hdω hhω,
    hEq⟩

noncomputable def integerMulRep (p q : V) : V :=
  ⟨cardAdd (cardMul (intPos p) (intPos q)) (cardMul (intNeg p) (intNeg q)),
    cardAdd (cardMul (intPos p) (intNeg q)) (cardMul (intNeg p) (intPos q))⟩ₖ

instance integerMulRep.definable : ℒₛₑₜ-function₂[V] integerMulRep := by
  change ℒₛₑₜ-function₂[V] (fun p q ↦
    ⟨cardAdd (cardMul (intPos p) (intPos q)) (cardMul (intNeg p) (intNeg q)),
      cardAdd (cardMul (intPos p) (intNeg q)) (cardMul (intNeg p) (intPos q))⟩ₖ)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma integerMulRep_kpair (a b c d : V) :
    integerMulRep ⟨a, b⟩ₖ ⟨c, d⟩ₖ =
      ⟨cardAdd (cardMul a c) (cardMul b d), cardAdd (cardMul a d) (cardMul b c)⟩ₖ := by
  simp [integerMulRep]

lemma integerMulRep_mem_integerRep {p q : V} (hp : p ∈ (integerRep : V)) (hq : q ∈ (integerRep : V)) :
    integerMulRep p q ∈ (integerRep : V) := by
  rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
  rcases mem_integerRep_iff.mp hq with ⟨c, hcω, d, hdω, rfl⟩
  have hPosω :
      cardAdd (cardMul a c) (cardMul b d) ∈ (ω : V) :=
    cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω hcω)
      (cardMul_mem_ω (V := V) hbω hdω)
  have hNegω :
      cardAdd (cardMul a d) (cardMul b c) ∈ (ω : V) :=
    cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω hdω)
      (cardMul_mem_ω (V := V) hbω hcω)
  simpa [integerMulRep] using (kpair_mem_integerRep_iff (V := V)).2 ⟨hPosω, hNegω⟩

lemma integerMulRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (integerRep : V)) (hp₂ : p₂ ∈ (integerRep : V))
    (hq₁ : q₁ ∈ (integerRep : V)) (hq₂ : q₂ ∈ (integerRep : V))
    (hpp : ⟨p₁, p₂⟩ₖ ∈ (integerRel : V)) (hqq : ⟨q₁, q₂⟩ₖ ∈ (integerRel : V)) :
    ⟨integerMulRep p₁ q₁, integerMulRep p₂ q₂⟩ₖ ∈ (integerRel : V) := by
  rcases mem_integerRep_iff.mp hp₁ with ⟨a, haω, b, hbω, rfl⟩
  rcases mem_integerRep_iff.mp hp₂ with ⟨c, hcω, d, hdω, rfl⟩
  rcases mem_integerRep_iff.mp hq₁ with ⟨e, heω, f, hfω, rfl⟩
  rcases mem_integerRep_iff.mp hq₂ with ⟨g, hgω, h, hhω, rfl⟩
  rcases (kpair_mem_integerRel_iff (V := V)).1 hpp with ⟨_, _, _, _, hppEq⟩
  rcases (kpair_mem_integerRel_iff (V := V)).1 hqq with ⟨_, _, _, _, hqqEq⟩
  have hae : cardMul a e ∈ (ω : V) := cardMul_mem_ω (V := V) haω heω
  have haf : cardMul a f ∈ (ω : V) := cardMul_mem_ω (V := V) haω hfω
  have hag : cardMul a g ∈ (ω : V) := cardMul_mem_ω (V := V) haω hgω
  have hah : cardMul a h ∈ (ω : V) := cardMul_mem_ω (V := V) haω hhω
  have hbe : cardMul b e ∈ (ω : V) := cardMul_mem_ω (V := V) hbω heω
  have hbf : cardMul b f ∈ (ω : V) := cardMul_mem_ω (V := V) hbω hfω
  have hbg : cardMul b g ∈ (ω : V) := cardMul_mem_ω (V := V) hbω hgω
  have hbh : cardMul b h ∈ (ω : V) := cardMul_mem_ω (V := V) hbω hhω
  have hcg : cardMul c g ∈ (ω : V) := cardMul_mem_ω (V := V) hcω hgω
  have hch : cardMul c h ∈ (ω : V) := cardMul_mem_ω (V := V) hcω hhω
  have hde : cardMul d e ∈ (ω : V) := cardMul_mem_ω (V := V) hdω heω
  have hdf : cardMul d f ∈ (ω : V) := cardMul_mem_ω (V := V) hdω hfω
  have hdg : cardMul d g ∈ (ω : V) := cardMul_mem_ω (V := V) hdω hgω
  have hdh : cardMul d h ∈ (ω : V) := cardMul_mem_ω (V := V) hdω hhω
  have hAE :
      cardAdd (cardMul a e) (cardMul a h) = cardAdd (cardMul a g) (cardMul a f) := by
    calc
      cardAdd (cardMul a e) (cardMul a h) = cardMul a (cardAdd e h) := by
        symm
        exact cardMul_distrib_left_of_mem_ω (V := V) haω heω hhω
      _ = cardMul a (cardAdd g f) := by rw [hqqEq]
      _ = cardAdd (cardMul a g) (cardMul a f) := by
        exact cardMul_distrib_left_of_mem_ω (V := V) haω hgω hfω
  have hBF :
      cardAdd (cardMul b f) (cardMul b g) = cardAdd (cardMul b e) (cardMul b h) := by
    calc
      cardAdd (cardMul b f) (cardMul b g) = cardAdd (cardMul b g) (cardMul b f) := by
        rw [cardAdd_comm_of_mem_ω (V := V) hbf hbg]
      _ = cardMul b (cardAdd g f) := by
        symm
        exact cardMul_distrib_left_of_mem_ω (V := V) hbω hgω hfω
      _ = cardMul b (cardAdd e h) := by rw [← hqqEq]
      _ = cardAdd (cardMul b e) (cardMul b h) := by
        exact cardMul_distrib_left_of_mem_ω (V := V) hbω heω hhω
  have hCH :
      cardAdd (cardMul c h) (cardMul b h) = cardAdd (cardMul a h) (cardMul d h) := by
    calc
      cardAdd (cardMul c h) (cardMul b h) = cardMul (cardAdd c b) h := by
        symm
        exact cardMul_distrib_right_of_mem_ω (V := V) hcω hbω hhω
      _ = cardMul (cardAdd a d) h := by rw [← hppEq]
      _ = cardAdd (cardMul a h) (cardMul d h) := by
        exact cardMul_distrib_right_of_mem_ω (V := V) haω hdω hhω
  have hDG :
      cardAdd (cardMul d g) (cardMul a g) = cardAdd (cardMul c g) (cardMul b g) := by
    calc
      cardAdd (cardMul d g) (cardMul a g) = cardAdd (cardMul a g) (cardMul d g) := by
        rw [cardAdd_comm_of_mem_ω (V := V) hdg hag]
      _ = cardMul (cardAdd a d) g := by
        symm
        exact cardMul_distrib_right_of_mem_ω (V := V) haω hdω hgω
      _ = cardMul (cardAdd c b) g := by rw [hppEq]
      _ = cardAdd (cardMul c g) (cardMul b g) := by
        exact cardMul_distrib_right_of_mem_ω (V := V) hcω hbω hgω
  let C : V :=
    cardAdd (cardAdd (cardMul a h) (cardMul b g)) (cardAdd (cardMul b h) (cardMul a g))
  have hCω : C ∈ (ω : V) := by
    dsimp [C]
    exact cardAdd_mem_ω (V := V)
      (cardAdd_mem_ω (V := V) hah hbg)
      (cardAdd_mem_ω (V := V) hbh hag)
  have hScaled :
      cardAdd
          (cardAdd (cardAdd (cardMul a e) (cardMul b f)) (cardAdd (cardMul c h) (cardMul d g)))
          C =
        cardAdd
          (cardAdd (cardAdd (cardMul c g) (cardMul d h)) (cardAdd (cardMul a f) (cardMul b e)))
          C := by
    calc
      cardAdd
          (cardAdd (cardAdd (cardMul a e) (cardMul b f)) (cardAdd (cardMul c h) (cardMul d g)))
          C
          =
        cardAdd
          (cardAdd (cardAdd (cardMul a e) (cardMul a h)) (cardAdd (cardMul b f) (cardMul b g)))
          (cardAdd (cardAdd (cardMul c h) (cardMul b h)) (cardAdd (cardMul d g) (cardMul a g))) := by
            dsimp [C]
            rw [cardAdd_exchange_of_mem_ω (V := V)
              (cardAdd_mem_ω (V := V) hae hbf)
              (cardAdd_mem_ω (V := V) hch hdg)
              (cardAdd_mem_ω (V := V) hah hbg)
              (cardAdd_mem_ω (V := V) hbh hag)]
            rw [cardAdd_exchange_of_mem_ω (V := V) hae hbf hah hbg]
            rw [cardAdd_exchange_of_mem_ω (V := V) hch hdg hbh hag]
      _ =
        cardAdd
          (cardAdd (cardAdd (cardMul a g) (cardMul a f)) (cardAdd (cardMul b e) (cardMul b h)))
          (cardAdd (cardAdd (cardMul a h) (cardMul d h)) (cardAdd (cardMul c g) (cardMul b g))) := by
            rw [hAE, hBF, hCH, hDG]
      _ =
        cardAdd
          (cardAdd (cardAdd (cardMul a f) (cardMul a g)) (cardAdd (cardMul b e) (cardMul b h)))
          (cardAdd (cardAdd (cardMul d h) (cardMul a h)) (cardAdd (cardMul c g) (cardMul b g))) := by
            rw [cardAdd_comm_of_mem_ω (V := V) hag haf,
              cardAdd_comm_of_mem_ω (V := V) hah hdh]
      _ =
        cardAdd
          (cardAdd (cardAdd (cardMul d h) (cardMul a h)) (cardAdd (cardMul c g) (cardMul b g)))
          (cardAdd (cardAdd (cardMul a f) (cardMul a g)) (cardAdd (cardMul b e) (cardMul b h))) := by
            rw [cardAdd_comm_of_mem_ω (V := V)
              (cardAdd_mem_ω (V := V)
                (cardAdd_mem_ω (V := V) haf hag)
                (cardAdd_mem_ω (V := V) hbe hbh))
              (cardAdd_mem_ω (V := V)
                (cardAdd_mem_ω (V := V) hdh hah)
                (cardAdd_mem_ω (V := V) hcg hbg))]
      _ =
        cardAdd
          (cardAdd (cardAdd (cardMul c g) (cardMul d h)) (cardAdd (cardMul a f) (cardMul b e)))
          C := by
            dsimp [C]
            rw [cardAdd_comm_of_mem_ω (V := V)
              (cardAdd_mem_ω (V := V) hdh hah)
              (cardAdd_mem_ω (V := V) hcg hbg)]
            rw [cardAdd_exchange_of_mem_ω (V := V) hcg hbg hdh hah]
            rw [cardAdd_exchange_of_mem_ω (V := V) haf hag hbe hbh]
            rw [cardAdd_exchange_of_mem_ω (V := V)
              (cardAdd_mem_ω (V := V) hcg hdh)
              (cardAdd_mem_ω (V := V) hbg hah)
              (cardAdd_mem_ω (V := V) haf hbe)
              (cardAdd_mem_ω (V := V) hag hbh)]
            rw [cardAdd_comm_of_mem_ω (V := V) hbg hah, cardAdd_comm_of_mem_ω (V := V) hag hbh]
  have hTarget :
      cardAdd (cardAdd (cardMul a e) (cardMul b f)) (cardAdd (cardMul c h) (cardMul d g)) =
        cardAdd (cardAdd (cardMul c g) (cardMul d h)) (cardAdd (cardMul a f) (cardMul b e)) := by
    exact cardAdd_cancel_right_of_mem_ω (V := V)
      (cardAdd_mem_ω (V := V)
        (cardAdd_mem_ω (V := V) hae hbf)
        (cardAdd_mem_ω (V := V) hch hdg))
      hCω
      (cardAdd_mem_ω (V := V)
        (cardAdd_mem_ω (V := V) hcg hdh)
        (cardAdd_mem_ω (V := V) haf hbe))
      hScaled
  simpa [integerMulRep] using (kpair_mem_integerRel_iff (V := V)).2 ⟨
    cardAdd_mem_ω (V := V) hae hbf,
    cardAdd_mem_ω (V := V) haf hbe,
    cardAdd_mem_ω (V := V) hcg hdh,
    cardAdd_mem_ω (V := V) hch hdg,
    hTarget⟩

noncomputable def integerAdd (x y : V) : V :=
  quotientLift₂ integerRel integerRep integerAddRep x y

instance integerAdd.definable : ℒₛₑₜ-function₂[V] integerAdd := by
  have hBody : ℒₛₑₜ-relation₄[V] (fun w z x y ↦
      w ∈ z ↔ w ∈ (integerRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨integerAddRep p q, w⟩ₖ ∈ (integerRel : V)) := by
    definability
  have hRdef : ℒₛₑₜ-relation₃[V] (fun z x y ↦
      ∀ w : V, w ∈ z ↔ w ∈ integerRep ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨integerAddRep p q, w⟩ₖ ∈ integerRel) :=
    Language.Definable.all hBody
  have hEq : (fun z x y ↦ z = integerAdd x y) =
      (fun z x y ↦
        ∀ w : V, w ∈ (z : V) ↔ w ∈ (integerRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨integerAddRep p q, w⟩ₖ ∈ (integerRel : V)) := by
    funext z x y
    exact propext (by simp [integerAdd, mem_ext_iff, mem_quotientLift₂_iff])
  show ℒₛₑₜ-relation₃[V] (fun z x y ↦ z = integerAdd x y)
  exact hEq ▸ hRdef

lemma integerAdd_mem_integers {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerAdd x y ∈ (integers : V) := by
  exact (integerRel_isEquivalenceOn (V := V)).quotientLift₂_mem_quotientSet
    (integerRel_isEquivalenceOn (V := V))
    (integerRel_isEquivalenceOn (V := V))
    (fun p hp q hq ↦ integerAddRep_mem_integerRep (V := V) hp hq)
    (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
      integerAddRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
    hx hy

lemma integerAdd_eq {a b c d : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V))
    (hcω : c ∈ (ω : V)) (hdω : d ∈ (ω : V)) :
    integerAdd (integerMk a b) (integerMk c d) =
      integerMk (cardAdd a c) (cardAdd b d) := by
  have hab : ⟨a, b⟩ₖ ∈ (integerRep : V) := by
    exact (kpair_mem_integerRep_iff (V := V)).2 ⟨haω, hbω⟩
  have hcd : ⟨c, d⟩ₖ ∈ (integerRep : V) := by
    exact (kpair_mem_integerRep_iff (V := V)).2 ⟨hcω, hdω⟩
  simpa [integerAdd, integerMk, integerAddRep_kpair] using
    (integerRel_isEquivalenceOn (V := V)).quotientLift₂_eq_eqClass
    (integerRel_isEquivalenceOn (V := V))
    (integerRel_isEquivalenceOn (V := V))
      (fun p hp q hq ↦ integerAddRep_mem_integerRep (V := V) hp hq)
      (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
        integerAddRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
      hab hcd

noncomputable def integerMul (x y : V) : V :=
  quotientLift₂ integerRel integerRep integerMulRep x y

instance integerMul.definable : ℒₛₑₜ-function₂[V] integerMul := by
  have hBody : ℒₛₑₜ-relation₄[V] (fun w z x y ↦
      w ∈ z ↔ w ∈ (integerRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨integerMulRep p q, w⟩ₖ ∈ (integerRel : V)) := by
    definability
  have hRdef : ℒₛₑₜ-relation₃[V] (fun z x y ↦
      ∀ w : V, w ∈ z ↔ w ∈ integerRep ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨integerMulRep p q, w⟩ₖ ∈ integerRel) :=
    Language.Definable.all hBody
  have hEq : (fun z x y ↦ z = integerMul x y) =
      (fun z x y ↦
        ∀ w : V, w ∈ (z : V) ↔ w ∈ (integerRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨integerMulRep p q, w⟩ₖ ∈ (integerRel : V)) := by
    funext z x y
    exact propext (by simp [integerMul, mem_ext_iff, mem_quotientLift₂_iff])
  show ℒₛₑₜ-relation₃[V] (fun z x y ↦ z = integerMul x y)
  exact hEq ▸ hRdef

lemma integerMul_mem_integers {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerMul x y ∈ (integers : V) := by
  exact (integerRel_isEquivalenceOn (V := V)).quotientLift₂_mem_quotientSet
    (integerRel_isEquivalenceOn (V := V))
    (integerRel_isEquivalenceOn (V := V))
    (fun p hp q hq ↦ integerMulRep_mem_integerRep (V := V) hp hq)
    (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
      integerMulRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
    hx hy

lemma integerMul_eq {a b c d : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V))
    (hcω : c ∈ (ω : V)) (hdω : d ∈ (ω : V)) :
    integerMul (integerMk a b) (integerMk c d) =
      integerMk
        (cardAdd (cardMul a c) (cardMul b d))
        (cardAdd (cardMul a d) (cardMul b c)) := by
  have hab : ⟨a, b⟩ₖ ∈ (integerRep : V) := by
    exact (kpair_mem_integerRep_iff (V := V)).2 ⟨haω, hbω⟩
  have hcd : ⟨c, d⟩ₖ ∈ (integerRep : V) := by
    exact (kpair_mem_integerRep_iff (V := V)).2 ⟨hcω, hdω⟩
  simpa [integerMul, integerMk, integerMulRep_kpair] using
    (integerRel_isEquivalenceOn (V := V)).quotientLift₂_eq_eqClass
    (integerRel_isEquivalenceOn (V := V))
    (integerRel_isEquivalenceOn (V := V))
      (fun p hp q hq ↦ integerMulRep_mem_integerRep (V := V) hp hq)
      (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
        integerMulRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
      hab hcd

noncomputable def integerNegRep (p : V) : V :=
  ⟨intNeg p, intPos p⟩ₖ

instance integerNegRep.definable : ℒₛₑₜ-function₁[V] integerNegRep := by
  change ℒₛₑₜ-function₁[V] (fun p ↦ ⟨intNeg p, intPos p⟩ₖ)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma integerNegRep_kpair (a b : V) :
    integerNegRep ⟨a, b⟩ₖ = ⟨b, a⟩ₖ := by
  simp [integerNegRep]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma integerNegRep_mem_integerRep {p : V} (hp : p ∈ (integerRep : V)) :
    integerNegRep p ∈ (integerRep : V) := by
  rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
  simpa [integerNegRep] using (kpair_mem_integerRep_iff (V := V)).2 ⟨hbω, haω⟩

lemma integerNegRep_compat {p q : V}
    (hp : p ∈ (integerRep : V)) (hq : q ∈ (integerRep : V))
    (hpq : ⟨p, q⟩ₖ ∈ (integerRel : V)) :
    ⟨integerNegRep p, integerNegRep q⟩ₖ ∈ (integerRel : V) := by
  rcases mem_integerRep_iff.mp hp with ⟨a, haω, b, hbω, rfl⟩
  rcases mem_integerRep_iff.mp hq with ⟨c, hcω, d, hdω, rfl⟩
  rcases (kpair_mem_integerRel_iff (V := V)).1 hpq with ⟨_, _, _, _, hEq⟩
  have hSwap : cardAdd b c = cardAdd d a := by
    calc
      cardAdd b c = cardAdd c b := by
        rw [cardAdd_comm_of_mem_ω (V := V) hbω hcω]
      _ = cardAdd a d := hEq.symm
      _ = cardAdd d a := by
        rw [cardAdd_comm_of_mem_ω (V := V) haω hdω]
  simpa [integerNegRep] using
    (kpair_mem_integerRel_iff (V := V)).2 ⟨hbω, haω, hdω, hcω, hSwap⟩

noncomputable def integerNeg (x : V) : V :=
  quotientLift integerRel integerRep integerNegRep x

instance integerNeg.definable : ℒₛₑₜ-function₁[V] integerNeg := by
  have hBody : ℒₛₑₜ-relation₃[V] (fun w z x ↦
      w ∈ z ↔ w ∈ (integerRep : V) ∧ ∃ p ∈ x, ⟨integerNegRep p, w⟩ₖ ∈ (integerRel : V)) := by
    definability
  have hRdef : ℒₛₑₜ-relation[V] (fun z x ↦
      ∀ (w : V), w ∈ z ↔ w ∈ (integerRep : V) ∧ ∃ p ∈ x, ⟨integerNegRep p, w⟩ₖ ∈ (integerRel : V)) :=
    Language.Definable.all hBody
  have hEq : (fun z x ↦ z = integerNeg x) =
      (fun z x ↦
        ∀ w : V, w ∈ (z : V) ↔ w ∈ (integerRep : V) ∧ ∃ p ∈ x, ⟨integerNegRep p, w⟩ₖ ∈ (integerRel : V)) := by
    funext z x
    exact propext (by simp [integerNeg, mem_ext_iff, mem_quotientLift_iff])
  show ℒₛₑₜ-relation[V] (fun z x ↦ z = integerNeg x)
  exact hEq ▸ hRdef

lemma integerNeg_mem_integers {x : V} (hx : x ∈ (integers : V)) :
    integerNeg x ∈ (integers : V) := by
  exact (integerRel_isEquivalenceOn (V := V)).quotientLift_mem_quotientSet
    (integerRel_isEquivalenceOn (V := V))
    (fun p hp ↦ integerNegRep_mem_integerRep (V := V) hp)
    (fun p₁ hp₁ p₂ hp₂ hpq ↦ integerNegRep_compat (V := V) hp₁ hp₂ hpq)
    hx

lemma integerNeg_eq {a b : V} (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    integerNeg (integerMk a b) = integerMk b a := by
  have hab : ⟨a, b⟩ₖ ∈ (integerRep : V) := by
    exact (kpair_mem_integerRep_iff (V := V)).2 ⟨haω, hbω⟩
  simpa [integerNeg, integerMk, integerNegRep_kpair] using
    (integerRel_isEquivalenceOn (V := V)).quotientLift_eq_eqClass
      (integerRel_isEquivalenceOn (V := V))
      (fun p hp ↦ integerNegRep_mem_integerRep (V := V) hp)
      (fun p₁ hp₁ p₂ hp₂ hpq ↦ integerNegRep_compat (V := V) hp₁ hp₂ hpq)
      hab

lemma integerAdd_comm {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerAdd x y = integerAdd y x := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rw [integerAdd_eq (V := V) haω hbω hcω hdω]
  rw [integerAdd_eq (V := V) hcω hdω haω hbω]
  apply congrArg₂ integerMk
  · rw [cardAdd_comm_of_mem_ω (V := V) haω hcω]
  · rw [cardAdd_comm_of_mem_ω (V := V) hbω hdω]

lemma integerAdd_assoc {x y z : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) (hz : z ∈ (integers : V)) :
    integerAdd (integerAdd x y) z = integerAdd x (integerAdd y z) := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hz with ⟨e, heω, f, hfω, rfl⟩
  rw [integerAdd_eq (V := V) haω hbω hcω hdω]
  rw [integerAdd_eq (V := V)
    (cardAdd_mem_ω (V := V) haω hcω)
    (cardAdd_mem_ω (V := V) hbω hdω)
    heω hfω]
  rw [integerAdd_eq (V := V) hcω hdω heω hfω]
  rw [integerAdd_eq (V := V)
    haω hbω
    (cardAdd_mem_ω (V := V) hcω heω)
    (cardAdd_mem_ω (V := V) hdω hfω)]
  apply congrArg₂ integerMk
  · rw [cardAdd_assoc_of_mem_ω (V := V) haω hcω heω]
  · rw [cardAdd_assoc_of_mem_ω (V := V) hbω hdω hfω]

lemma integerMul_distrib_left {x y z : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) (hz : z ∈ (integers : V)) :
    integerMul x (integerAdd y z) = integerAdd (integerMul x y) (integerMul x z) := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hz with ⟨e, heω, f, hfω, rfl⟩
  rw [integerAdd_eq (V := V) hcω hdω heω hfω]
  rw [integerMul_eq (V := V)
    haω hbω
    (cardAdd_mem_ω (V := V) hcω heω)
    (cardAdd_mem_ω (V := V) hdω hfω)]
  rw [integerMul_eq (V := V) haω hbω hcω hdω]
  rw [integerMul_eq (V := V) haω hbω heω hfω]
  rw [integerAdd_eq (V := V)
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω hcω)
      (cardMul_mem_ω (V := V) hbω hdω))
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω hdω)
      (cardMul_mem_ω (V := V) hbω hcω))
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω heω)
      (cardMul_mem_ω (V := V) hbω hfω))
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω hfω)
      (cardMul_mem_ω (V := V) hbω heω))]
  apply congrArg₂ integerMk
  · calc
      cardAdd (cardMul a (cardAdd c e)) (cardMul b (cardAdd d f))
          = cardAdd (cardAdd (cardMul a c) (cardMul a e))
              (cardAdd (cardMul b d) (cardMul b f)) := by
                rw [cardMul_distrib_left_of_mem_ω (V := V) haω hcω heω]
                rw [cardMul_distrib_left_of_mem_ω (V := V) hbω hdω hfω]
      _ = cardAdd (cardAdd (cardMul a c) (cardMul b d))
            (cardAdd (cardMul a e) (cardMul b f)) := by
              exact cardAdd_exchange_of_mem_ω (V := V)
                (cardMul_mem_ω (V := V) haω hcω)
                (cardMul_mem_ω (V := V) haω heω)
                (cardMul_mem_ω (V := V) hbω hdω)
                (cardMul_mem_ω (V := V) hbω hfω)
  · calc
      cardAdd (cardMul a (cardAdd d f)) (cardMul b (cardAdd c e))
          = cardAdd (cardAdd (cardMul a d) (cardMul a f))
              (cardAdd (cardMul b c) (cardMul b e)) := by
                rw [cardMul_distrib_left_of_mem_ω (V := V) haω hdω hfω]
                rw [cardMul_distrib_left_of_mem_ω (V := V) hbω hcω heω]
      _ = cardAdd (cardAdd (cardMul a d) (cardMul b c))
            (cardAdd (cardMul a f) (cardMul b e)) := by
              exact cardAdd_exchange_of_mem_ω (V := V)
                (cardMul_mem_ω (V := V) haω hdω)
                (cardMul_mem_ω (V := V) haω hfω)
                (cardMul_mem_ω (V := V) hbω hcω)
                (cardMul_mem_ω (V := V) hbω heω)

lemma integerMul_distrib_right {x y z : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) (hz : z ∈ (integers : V)) :
    integerMul (integerAdd x y) z = integerAdd (integerMul x z) (integerMul y z) := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hz with ⟨e, heω, f, hfω, rfl⟩
  rw [integerAdd_eq (V := V) haω hbω hcω hdω]
  rw [integerMul_eq (V := V)
    (cardAdd_mem_ω (V := V) haω hcω)
    (cardAdd_mem_ω (V := V) hbω hdω)
    heω hfω]
  rw [integerMul_eq (V := V) haω hbω heω hfω]
  rw [integerMul_eq (V := V) hcω hdω heω hfω]
  rw [integerAdd_eq (V := V)
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω heω)
      (cardMul_mem_ω (V := V) hbω hfω))
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) haω hfω)
      (cardMul_mem_ω (V := V) hbω heω))
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) hcω heω)
      (cardMul_mem_ω (V := V) hdω hfω))
    (cardAdd_mem_ω (V := V)
      (cardMul_mem_ω (V := V) hcω hfω)
      (cardMul_mem_ω (V := V) hdω heω))]
  apply congrArg₂ integerMk
  · calc
      cardAdd (cardMul (cardAdd a c) e) (cardMul (cardAdd b d) f)
          = cardAdd (cardAdd (cardMul a e) (cardMul c e))
              (cardAdd (cardMul b f) (cardMul d f)) := by
                rw [cardMul_distrib_right_of_mem_ω (V := V) haω hcω heω]
                rw [cardMul_distrib_right_of_mem_ω (V := V) hbω hdω hfω]
      _ = cardAdd (cardAdd (cardMul a e) (cardMul b f))
            (cardAdd (cardMul c e) (cardMul d f)) := by
              exact cardAdd_exchange_of_mem_ω (V := V)
                (cardMul_mem_ω (V := V) haω heω)
                (cardMul_mem_ω (V := V) hcω heω)
                (cardMul_mem_ω (V := V) hbω hfω)
                (cardMul_mem_ω (V := V) hdω hfω)
  · calc
      cardAdd (cardMul (cardAdd a c) f) (cardMul (cardAdd b d) e)
          = cardAdd (cardAdd (cardMul a f) (cardMul c f))
              (cardAdd (cardMul b e) (cardMul d e)) := by
                rw [cardMul_distrib_right_of_mem_ω (V := V) haω hcω hfω]
                rw [cardMul_distrib_right_of_mem_ω (V := V) hbω hdω heω]
      _ = cardAdd (cardAdd (cardMul a f) (cardMul b e))
            (cardAdd (cardMul c f) (cardMul d e)) := by
              exact cardAdd_exchange_of_mem_ω (V := V)
                (cardMul_mem_ω (V := V) haω hfω)
                (cardMul_mem_ω (V := V) hcω hfω)
                (cardMul_mem_ω (V := V) hbω heω)
                (cardMul_mem_ω (V := V) hdω heω)

lemma integerAdd_right_neg {x : V} (hx : x ∈ (integers : V)) :
    integerAdd x (integerNeg x) = integerOfNat 0 := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rw [integerNeg_eq (V := V) haω hbω]
  rw [integerAdd_eq (V := V) haω hbω hbω haω]
  rw [integerOfNat]
  exact (integerMk_eq_iff (V := V)
    (cardAdd_mem_ω (V := V) haω hbω)
    (cardAdd_mem_ω (V := V) hbω haω)
    zero_mem_ω zero_mem_ω).2 <| by
      calc
        cardAdd (cardAdd a b) 0 = cardAdd a b := by
          rw [cardAdd_zero_right_of_mem_ω (V := V) (cardAdd_mem_ω (V := V) haω hbω)]
        _ = cardAdd b a := by
          rw [cardAdd_comm_of_mem_ω (V := V) haω hbω]
        _ = cardAdd 0 (cardAdd b a) := by
          rw [cardAdd_zero_left_of_mem_ω (V := V) (cardAdd_mem_ω (V := V) hbω haω)]

lemma integerAdd_left_neg {x : V} (hx : x ∈ (integers : V)) :
    integerAdd (integerNeg x) x = integerOfNat 0 := by
  have hneg : integerNeg x ∈ (integers : V) := integerNeg_mem_integers (V := V) hx
  rw [integerAdd_comm (V := V) hneg hx]
  exact integerAdd_right_neg (V := V) hx

lemma exists_integerAdd_inverse {x : V} (hx : x ∈ (integers : V)) :
    ∃ y ∈ (integers : V), integerAdd x y = integerOfNat 0 ∧ integerAdd y x = integerOfNat 0 := by
  refine ⟨integerNeg x, integerNeg_mem_integers (V := V) hx, ?_, ?_⟩
  · exact integerAdd_right_neg (V := V) hx
  · exact integerAdd_left_neg (V := V) hx

lemma exists_cardAdd_eq_of_subset_of_mem_ω {a b : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hab : a ⊆ b) :
    ∃ c ∈ (ω : V), cardAdd a c = b := by
  let P : V → Prop := fun b ↦
    ∀ a ∈ (ω : V), a ⊆ b → ∃ c ∈ (ω : V), cardAdd a c = b
  have hP : ℒₛₑₜ-predicate[V] P := by
    change ℒₛₑₜ-predicate[V] (fun b : V ↦
      ∀ a : V, a ∈ (ω : V) → a ⊆ b → ∃ c : V, c ∈ (ω : V) ∧ cardAdd a c = b)
    definability
  have hAll : ∀ b ∈ (ω : V), P b := by
    refine naturalNumber_induction (P := P) hP ?_ ?_
    · intro a haω ha0
      have ha0' : a = (0 : V) := subset_antisymm ha0 <| by
        simp [zero_def]
      refine ⟨0, zero_mem_ω, ?_⟩
      simpa [ha0'] using cardAdd_zero_right_of_mem_ω (V := V) zero_mem_ω
    · intro b hbω ih a haω has
      letI : IsOrdinal b := IsOrdinal.of_mem hbω
      letI : IsOrdinal a := IsOrdinal.of_mem haω
      rcases (IsOrdinal.subset_iff (α := a) (β := succ b)).1 has with (hEq | haSucc)
      · refine ⟨0, zero_mem_ω, ?_⟩
        simpa [hEq] using cardAdd_zero_right_of_mem_ω (V := V) (ω_succ_closed hbω)
      · have hab' : a ⊆ b := by
          rcases mem_succ_iff.mp haSucc with (haEq | hab)
          · exact haEq ▸ subset_refl b
          · exact (IsOrdinal.of_mem hbω).toIsTransitive.transitive _ hab
        rcases ih a haω hab' with ⟨c, hcω, hEq⟩
        refine ⟨succ c, ω_succ_closed hcω, ?_⟩
        let ao : Ordinal V := ⟨a, IsOrdinal.of_mem haω⟩
        let co : Ordinal V := ⟨c, IsOrdinal.of_mem hcω⟩
        have hsuccEq :
            (⟨succ c, IsOrdinal.of_mem (ω_succ_closed hcω)⟩ : Ordinal V) = co.succ := by
          ext
          rfl
        calc
          cardAdd a (succ c) =
              Ordinal.addValue ao (⟨succ c, IsOrdinal.of_mem (ω_succ_closed hcω)⟩ : Ordinal V) := by
            rw [cardAdd_eq_addValue_of_mem_ω (V := V) haω (ω_succ_closed hcω)]
          _ = Ordinal.addValue ao co.succ := by rw [hsuccEq]
          _ = succ (Ordinal.addValue ao co) := by
            simp
          _ = succ (cardAdd a c) := by
            rw [← cardAdd_eq_addValue_of_mem_ω (V := V) haω hcω]
          _ = succ b := by rw [hEq]
  exact hAll b hbω a haω hab

lemma exists_integerOfNat_or_integerMk_zero_of_mem_integers {z : V}
    (hzInt : z ∈ (integers : V)) :
    ∃ n ∈ (ω : V), z = integerOfNat n ∨ z = integerMk 0 n := by
  rcases exists_integerMk_of_mem_integers (V := V) hzInt with ⟨a, haω, b, hbω, rfl⟩
  letI : IsOrdinal a := IsOrdinal.of_mem haω
  letI : IsOrdinal b := IsOrdinal.of_mem hbω
  rcases IsOrdinal.subset_or_supset (α := a) (β := b) with (hab | hba)
  · rcases exists_cardAdd_eq_of_subset_of_mem_ω (V := V) haω hbω hab with ⟨n, hnω, hEq⟩
    refine ⟨n, hnω, Or.inr ?_⟩
    exact (integerMk_eq_iff (V := V) haω hbω zero_mem_ω hnω).2 <| by
      simpa [cardAdd_zero_left_of_mem_ω (V := V) hbω] using hEq
  · rcases exists_cardAdd_eq_of_subset_of_mem_ω (V := V) hbω haω hba with ⟨n, hnω, hEq⟩
    refine ⟨n, hnω, Or.inl ?_⟩
    exact (integerMk_eq_iff (V := V) haω hbω hnω zero_mem_ω).2 <| by
      calc
        cardAdd a 0 = a := by
          rw [cardAdd_zero_right_of_mem_ω (V := V) haω]
        _ = cardAdd b n := hEq.symm
        _ = cardAdd n b := by
          rw [cardAdd_comm_of_mem_ω (V := V) hbω hnω]

lemma exists_integerOfNat_or_integerMk_zero_of_mem_integers_of_ne_zero {z : V}
    (hzInt : z ∈ (integers : V)) (hz0 : z ≠ integerOfNat 0) :
    ∃ n ∈ (ω : V), n ≠ (0 : V) ∧ (z = integerOfNat n ∨ z = integerMk 0 n) := by
  rcases exists_integerOfNat_or_integerMk_zero_of_mem_integers (V := V) hzInt with ⟨n, hnω, hz⟩
  refine ⟨n, hnω, ?_, hz⟩
  intro hn0
  apply hz0
  rcases hz with (hNat | hNeg)
  · simpa [hn0] using hNat
  · simpa [integerOfNat, hn0] using hNeg

lemma integerMul_integerOfNat_right {a b n : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerMul (integerMk a b) (integerOfNat n) =
      integerMk (cardMul a n) (cardMul b n) := by
  calc
    integerMul (integerMk a b) (integerOfNat n)
        = integerMk
            (cardAdd (cardMul a n) (cardMul b 0))
            (cardAdd (cardMul a 0) (cardMul b n)) := by
              simpa [integerOfNat] using
                (integerMul_eq (V := V) haω hbω hnω zero_mem_ω)
    _ = integerMk (cardMul a n) (cardAdd (cardMul a 0) (cardMul b n)) := by
          rw [cardMul_zero_right_of_mem_ω (V := V) hbω]
          rw [cardAdd_zero_right_of_mem_ω (V := V) (cardMul_mem_ω (V := V) haω hnω)]
    _ = integerMk (cardMul a n) (cardMul b n) := by
          rw [cardMul_zero_right_of_mem_ω (V := V) haω]
          rw [cardAdd_zero_left_of_mem_ω (V := V) (cardMul_mem_ω (V := V) hbω hnω)]

lemma integerMul_integerMk_zero_right {a b n : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerMul (integerMk a b) (integerMk 0 n) =
      integerMk (cardMul b n) (cardMul a n) := by
  calc
    integerMul (integerMk a b) (integerMk 0 n)
        = integerMk
            (cardAdd (cardMul a 0) (cardMul b n))
            (cardAdd (cardMul a n) (cardMul b 0)) := by
              simpa using (integerMul_eq (V := V) haω hbω zero_mem_ω hnω)
    _ = integerMk (cardMul b n) (cardAdd (cardMul a n) (cardMul b 0)) := by
          rw [cardMul_zero_right_of_mem_ω (V := V) haω]
          rw [cardAdd_zero_left_of_mem_ω (V := V) (cardMul_mem_ω (V := V) hbω hnω)]
    _ = integerMk (cardMul b n) (cardMul a n) := by
          rw [cardMul_zero_right_of_mem_ω (V := V) hbω]
          rw [cardAdd_zero_right_of_mem_ω (V := V) (cardMul_mem_ω (V := V) haω hnω)]

lemma integerMul_comm {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerMul x y = integerMul y x := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rw [integerMul_eq (V := V) haω hbω hcω hdω]
  rw [integerMul_eq (V := V) hcω hdω haω hbω]
  apply congrArg₂ integerMk
  · rw [cardMul_comm_of_mem_ω (V := V) haω hcω, cardMul_comm_of_mem_ω (V := V) hbω hdω]
  · calc
      cardAdd (cardMul a d) (cardMul b c)
          = cardAdd (cardMul d a) (cardMul c b) := by
              rw [cardMul_comm_of_mem_ω (V := V) haω hdω, cardMul_comm_of_mem_ω (V := V) hbω hcω]
      _ = cardAdd (cardMul c b) (cardMul d a) := by
            rw [cardAdd_comm_of_mem_ω (V := V)
              (cardMul_mem_ω (V := V) hdω haω)
              (cardMul_mem_ω (V := V) hcω hbω)]

lemma integerMul_assoc {x y z : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) (hz : z ∈ (integers : V)) :
    integerMul (integerMul x y) z = integerMul x (integerMul y z) := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hz with ⟨e, heω, f, hfω, rfl⟩
  have hacω : cardMul a c ∈ (ω : V) := cardMul_mem_ω (V := V) haω hcω
  have hbdω : cardMul b d ∈ (ω : V) := cardMul_mem_ω (V := V) hbω hdω
  have hadω : cardMul a d ∈ (ω : V) := cardMul_mem_ω (V := V) haω hdω
  have hbcω : cardMul b c ∈ (ω : V) := cardMul_mem_ω (V := V) hbω hcω
  have hceω : cardMul c e ∈ (ω : V) := cardMul_mem_ω (V := V) hcω heω
  have hdfω : cardMul d f ∈ (ω : V) := cardMul_mem_ω (V := V) hdω hfω
  have hcfω : cardMul c f ∈ (ω : V) := cardMul_mem_ω (V := V) hcω hfω
  have hdeω : cardMul d e ∈ (ω : V) := cardMul_mem_ω (V := V) hdω heω
  have haceω : cardMul (cardMul a c) e ∈ (ω : V) := cardMul_mem_ω (V := V) hacω heω
  have hbdeω : cardMul (cardMul b d) e ∈ (ω : V) := cardMul_mem_ω (V := V) hbdω heω
  have hadfω : cardMul (cardMul a d) f ∈ (ω : V) := cardMul_mem_ω (V := V) hadω hfω
  have hbcfω : cardMul (cardMul b c) f ∈ (ω : V) := cardMul_mem_ω (V := V) hbcω hfω
  have hacfω : cardMul (cardMul a c) f ∈ (ω : V) := cardMul_mem_ω (V := V) hacω hfω
  have hbdfω : cardMul (cardMul b d) f ∈ (ω : V) := cardMul_mem_ω (V := V) hbdω hfω
  have hadeω : cardMul (cardMul a d) e ∈ (ω : V) := cardMul_mem_ω (V := V) hadω heω
  have hbceω : cardMul (cardMul b c) e ∈ (ω : V) := cardMul_mem_ω (V := V) hbcω heω
  rw [integerMul_eq (V := V) haω hbω hcω hdω]
  rw [integerMul_eq (V := V)
    (cardAdd_mem_ω (V := V) hacω hbdω)
    (cardAdd_mem_ω (V := V) hadω hbcω)
    heω hfω]
  rw [integerMul_eq (V := V) hcω hdω heω hfω]
  rw [integerMul_eq (V := V)
    haω hbω
    (cardAdd_mem_ω (V := V) hceω hdfω)
    (cardAdd_mem_ω (V := V) hcfω hdeω)]
  apply congrArg₂ integerMk
  · calc
      cardAdd
          (cardMul (cardAdd (cardMul a c) (cardMul b d)) e)
          (cardMul (cardAdd (cardMul a d) (cardMul b c)) f)
          =
        cardAdd
          (cardAdd (cardMul (cardMul a c) e) (cardMul (cardMul b d) e))
          (cardAdd (cardMul (cardMul a d) f) (cardMul (cardMul b c) f)) := by
            rw [cardMul_distrib_right_of_mem_ω (V := V)
              hacω hbdω heω]
            rw [cardMul_distrib_right_of_mem_ω (V := V)
              hadω hbcω hfω]
      _ =
        cardAdd
          (cardAdd (cardMul (cardMul a c) e) (cardMul (cardMul a d) f))
          (cardAdd (cardMul (cardMul b c) f) (cardMul (cardMul b d) e)) := by
            calc
              cardAdd
                  (cardAdd (cardMul (cardMul a c) e) (cardMul (cardMul b d) e))
                  (cardAdd (cardMul (cardMul a d) f) (cardMul (cardMul b c) f))
                  =
                cardAdd
                  (cardAdd (cardMul (cardMul a c) e) (cardMul (cardMul a d) f))
                  (cardAdd (cardMul (cardMul b d) e) (cardMul (cardMul b c) f)) := by
                    exact cardAdd_exchange_of_mem_ω (V := V)
                      haceω hbdeω hadfω hbcfω
              _ =
                cardAdd
                  (cardAdd (cardMul (cardMul a c) e) (cardMul (cardMul a d) f))
                  (cardAdd (cardMul (cardMul b c) f) (cardMul (cardMul b d) e)) := by
                    rw [cardAdd_comm_of_mem_ω (V := V) hbdeω hbcfω]
      _ =
        cardAdd
          (cardAdd (cardMul a (cardMul c e)) (cardMul a (cardMul d f)))
          (cardAdd (cardMul b (cardMul c f)) (cardMul b (cardMul d e))) := by
            rw [cardMul_assoc_of_mem_ω (V := V) haω hcω heω]
            rw [cardMul_assoc_of_mem_ω (V := V) haω hdω hfω]
            rw [cardMul_assoc_of_mem_ω (V := V) hbω hcω hfω]
            rw [cardMul_assoc_of_mem_ω (V := V) hbω hdω heω]
      _ =
        cardAdd
          (cardMul a (cardAdd (cardMul c e) (cardMul d f)))
          (cardMul b (cardAdd (cardMul c f) (cardMul d e))) := by
            rw [← cardMul_distrib_left_of_mem_ω (V := V) haω hceω hdfω]
            rw [← cardMul_distrib_left_of_mem_ω (V := V) hbω hcfω hdeω]
  · calc
      cardAdd
          (cardMul (cardAdd (cardMul a c) (cardMul b d)) f)
          (cardMul (cardAdd (cardMul a d) (cardMul b c)) e)
          =
        cardAdd
          (cardAdd (cardMul (cardMul a c) f) (cardMul (cardMul b d) f))
          (cardAdd (cardMul (cardMul a d) e) (cardMul (cardMul b c) e)) := by
            rw [cardMul_distrib_right_of_mem_ω (V := V)
              hacω hbdω hfω]
            rw [cardMul_distrib_right_of_mem_ω (V := V)
              hadω hbcω heω]
      _ =
        cardAdd
          (cardAdd (cardMul (cardMul a c) f) (cardMul (cardMul a d) e))
          (cardAdd (cardMul (cardMul b c) e) (cardMul (cardMul b d) f)) := by
            calc
              cardAdd
                  (cardAdd (cardMul (cardMul a c) f) (cardMul (cardMul b d) f))
                  (cardAdd (cardMul (cardMul a d) e) (cardMul (cardMul b c) e))
                  =
                cardAdd
                  (cardAdd (cardMul (cardMul a c) f) (cardMul (cardMul a d) e))
                  (cardAdd (cardMul (cardMul b d) f) (cardMul (cardMul b c) e)) := by
                    exact cardAdd_exchange_of_mem_ω (V := V)
                      hacfω hbdfω hadeω hbceω
              _ =
                cardAdd
                  (cardAdd (cardMul (cardMul a c) f) (cardMul (cardMul a d) e))
                  (cardAdd (cardMul (cardMul b c) e) (cardMul (cardMul b d) f)) := by
                    rw [cardAdd_comm_of_mem_ω (V := V) hbdfω hbceω]
      _ =
        cardAdd
          (cardAdd (cardMul a (cardMul c f)) (cardMul a (cardMul d e)))
          (cardAdd (cardMul b (cardMul c e)) (cardMul b (cardMul d f))) := by
            rw [cardMul_assoc_of_mem_ω (V := V) haω hcω hfω]
            rw [cardMul_assoc_of_mem_ω (V := V) haω hdω heω]
            rw [cardMul_assoc_of_mem_ω (V := V) hbω hcω heω]
            rw [cardMul_assoc_of_mem_ω (V := V) hbω hdω hfω]
      _ =
        cardAdd
          (cardMul a (cardAdd (cardMul c f) (cardMul d e)))
          (cardMul b (cardAdd (cardMul c e) (cardMul d f))) := by
            rw [← cardMul_distrib_left_of_mem_ω (V := V) haω hcfω hdeω]
            rw [← cardMul_distrib_left_of_mem_ω (V := V) hbω hceω hdfω]

private lemma integerMul_cancel_right_of_integerOfNat {x y n : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hnω : n ∈ (ω : V)) (hn0 : n ≠ (0 : V))
    (hEq : integerMul x (integerOfNat n) = integerMul y (integerOfNat n)) :
    x = y := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rw [integerMul_integerOfNat_right (V := V) haω hbω hnω] at hEq
  rw [integerMul_integerOfNat_right (V := V) hcω hdω hnω] at hEq
  have hMul := (integerMk_eq_iff (V := V)
    (cardMul_mem_ω (V := V) haω hnω)
    (cardMul_mem_ω (V := V) hbω hnω)
    (cardMul_mem_ω (V := V) hcω hnω)
    (cardMul_mem_ω (V := V) hdω hnω)).1 hEq
  have hAdd :
      cardMul (cardAdd a d) n = cardMul (cardAdd c b) n := by
    rw [cardMul_distrib_right_of_mem_ω (V := V) haω hdω hnω]
    rw [cardMul_distrib_right_of_mem_ω (V := V) hcω hbω hnω]
    exact hMul
  have hBase :
      cardAdd a d = cardAdd c b := by
    exact cardMul_cancel_right_of_mem_ω_of_ne_zero (V := V) hnω
      (cardAdd_mem_ω (V := V) haω hdω)
      (cardAdd_mem_ω (V := V) hcω hbω)
      hn0 hAdd
  exact (integerMk_eq_iff (V := V) haω hbω hcω hdω).2 hBase

private lemma integerMul_cancel_right_of_integerMk_zero {x y n : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hnω : n ∈ (ω : V)) (hn0 : n ≠ (0 : V))
    (hEq : integerMul x (integerMk 0 n) = integerMul y (integerMk 0 n)) :
    x = y := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  rw [integerMul_integerMk_zero_right (V := V) haω hbω hnω] at hEq
  rw [integerMul_integerMk_zero_right (V := V) hcω hdω hnω] at hEq
  have hMul := (integerMk_eq_iff (V := V)
    (cardMul_mem_ω (V := V) hbω hnω)
    (cardMul_mem_ω (V := V) haω hnω)
    (cardMul_mem_ω (V := V) hdω hnω)
    (cardMul_mem_ω (V := V) hcω hnω)).1 hEq
  have hAdd :
      cardMul (cardAdd b c) n = cardMul (cardAdd d a) n := by
    rw [cardMul_distrib_right_of_mem_ω (V := V) hbω hcω hnω]
    rw [cardMul_distrib_right_of_mem_ω (V := V) hdω haω hnω]
    exact hMul
  have hBase :
      cardAdd b c = cardAdd d a := by
    exact cardMul_cancel_right_of_mem_ω_of_ne_zero (V := V) hnω
      (cardAdd_mem_ω (V := V) hbω hcω)
      (cardAdd_mem_ω (V := V) hdω haω)
      hn0 hAdd
  exact (integerMk_eq_iff (V := V) haω hbω hcω hdω).2 <| by
    calc
      cardAdd a d = cardAdd d a := by
        rw [cardAdd_comm_of_mem_ω (V := V) haω hdω]
      _ = cardAdd b c := hBase.symm
      _ = cardAdd c b := by
        rw [cardAdd_comm_of_mem_ω (V := V) hbω hcω]

lemma integerMul_cancel_right_of_ne_zero {x y z : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hz : z ∈ (integers : V)) (hz0 : z ≠ integerOfNat 0)
    (hEq : integerMul x z = integerMul y z) :
    x = y := by
  rcases exists_integerOfNat_or_integerMk_zero_of_mem_integers_of_ne_zero
      (V := V) hz hz0 with ⟨n, hnω, hn0, hzRep⟩
  rcases hzRep with (rfl | rfl)
  · exact integerMul_cancel_right_of_integerOfNat (V := V) hx hy hnω hn0 hEq
  · exact integerMul_cancel_right_of_integerMk_zero (V := V) hx hy hnω hn0 hEq

lemma integerMul_cancel_left_of_ne_zero {x y z : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hz : z ∈ (integers : V)) (hz0 : z ≠ integerOfNat 0)
    (hEq : integerMul z x = integerMul z y) :
    x = y := by
  apply integerMul_cancel_right_of_ne_zero (V := V) hx hy hz hz0
  simpa [integerMul_comm (V := V) hz hx, integerMul_comm (V := V) hz hy] using hEq

lemma subset_cardAdd_left_of_mem_ω {a b : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    a ⊆ cardAdd a b := by
  let ao : Ordinal V := ⟨a, IsOrdinal.of_mem haω⟩
  let bo : Ordinal V := ⟨b, IsOrdinal.of_mem hbω⟩
  letI : IsOrdinal a := ao.ordinal
  letI : IsOrdinal (cardAdd a b) := IsOrdinal.of_mem (cardAdd_mem_ω (V := V) haω hbω)
  by_cases hb0 : b = (0 : V)
  · rw [hb0, cardAdd_zero_right_of_mem_ω (V := V) haω]
  · have hmem : a ∈ cardAdd a b := by
      rw [cardAdd_eq_addValue_of_mem_ω (V := V) haω hbω]
      have h0b : (0 : V) ∈ b := zero_mem_of_ne_zero_mem_ω (V := V) hbω hb0
      have hlt : Ordinal.addValue ao (⊥ : Ordinal V) ∈ Ordinal.addValue ao bo := by
        exact Ordinal.addValue_strictIncreasing_right (α := ao) (β := (⊥ : Ordinal V)) (γ := bo) <| by
          simpa [Ordinal.lt_def] using h0b
      simpa using hlt
    exact (IsOrdinal.subset_iff (α := a) (β := cardAdd a b)).2 (Or.inr hmem)

lemma subset_cardAdd_right_of_mem_ω {a b : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) :
    b ⊆ cardAdd a b := by
  rw [cardAdd_comm_of_mem_ω (V := V) haω hbω]
  exact subset_cardAdd_left_of_mem_ω (V := V) hbω haω

lemma integerAdd_integerOfNat_right {a b n : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerAdd (integerMk a b) (integerOfNat n) = integerMk (cardAdd a n) b := by
  calc
    integerAdd (integerMk a b) (integerOfNat n)
        = integerMk (cardAdd a n) (cardAdd b 0) := by
            simpa [integerOfNat] using
              (integerAdd_eq (V := V) haω hbω hnω zero_mem_ω)
    _ = integerMk (cardAdd a n) b := by
          rw [cardAdd_zero_right_of_mem_ω (V := V) hbω]

lemma integerAdd_integerOfNat_left {a b n : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerAdd (integerOfNat n) (integerMk a b) = integerMk (cardAdd n a) b := by
  calc
    integerAdd (integerOfNat n) (integerMk a b)
        = integerAdd (integerMk a b) (integerOfNat n) := by
            rw [integerAdd_comm (V := V)
              (integerOfNat_mem_integers (V := V) hnω)
              (integerMk_mem_integers (V := V) haω hbω)]
    _ = integerMk (cardAdd a n) b := integerAdd_integerOfNat_right (V := V) haω hbω hnω
    _ = integerMk (cardAdd n a) b := by
          rw [cardAdd_comm_of_mem_ω (V := V) haω hnω]

lemma integerAdd_integerOfNat {m n : V}
    (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerAdd (integerOfNat m) (integerOfNat n) = integerOfNat (cardAdd m n) := by
  simpa [integerOfNat] using
    (integerAdd_integerOfNat_right (V := V) (a := m) (b := 0) (n := n) hmω zero_mem_ω hnω)

lemma integerAdd_zero_right {x : V} (hx : x ∈ (integers : V)) :
    integerAdd x (integerOfNat 0) = x := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  simpa [integerOfNat, cardAdd_zero_right_of_mem_ω (V := V) haω,
    cardAdd_zero_right_of_mem_ω (V := V) hbω] using
      (integerAdd_eq (V := V) haω hbω zero_mem_ω zero_mem_ω)

lemma integerAdd_zero_left {x : V} (hx : x ∈ (integers : V)) :
    integerAdd (integerOfNat 0) x = x := by
  rw [integerAdd_comm (V := V) (integerOfNat_mem_integers (V := V) zero_mem_ω) hx]
  exact integerAdd_zero_right (V := V) hx

lemma integerMul_integerOfNat_left {a b n : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerMul (integerOfNat n) (integerMk a b) = integerMk (cardMul n a) (cardMul n b) := by
  calc
    integerMul (integerOfNat n) (integerMk a b)
        = integerMul (integerMk a b) (integerOfNat n) := by
            rw [integerMul_comm (V := V)
              (integerOfNat_mem_integers (V := V) hnω)
              (integerMk_mem_integers (V := V) haω hbω)]
    _ = integerMk (cardMul a n) (cardMul b n) := integerMul_integerOfNat_right (V := V) haω hbω hnω
    _ = integerMk (cardMul n a) (cardMul n b) := by
          rw [cardMul_comm_of_mem_ω (V := V) haω hnω, cardMul_comm_of_mem_ω (V := V) hbω hnω]

lemma integerMul_integerOfNat {m n : V}
    (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerMul (integerOfNat m) (integerOfNat n) = integerOfNat (cardMul m n) := by
  calc
    integerMul (integerOfNat m) (integerOfNat n)
        = integerMk (cardMul m n) (cardMul 0 n) := by
            simpa [integerOfNat] using
              (integerMul_integerOfNat_right (V := V) (a := m) (b := 0) (n := n) hmω zero_mem_ω hnω)
    _ = integerMk (cardMul m n) 0 := by
          rw [cardMul_zero_left_of_mem_ω (V := V) hnω]
    _ = integerOfNat (cardMul m n) := by
          rfl

lemma integerMul_zero_right {x : V} (hx : x ∈ (integers : V)) :
    integerMul x (integerOfNat 0) = integerOfNat 0 := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rw [integerMul_integerOfNat_right (V := V) haω hbω zero_mem_ω]
  simp [integerOfNat, cardMul_zero_right_of_mem_ω (V := V) haω,
    cardMul_zero_right_of_mem_ω (V := V) hbω]

lemma integerMul_zero_left {x : V} (hx : x ∈ (integers : V)) :
    integerMul (integerOfNat 0) x = integerOfNat 0 := by
  rw [integerMul_comm (V := V) (integerOfNat_mem_integers (V := V) zero_mem_ω) hx]
  exact integerMul_zero_right (V := V) hx

lemma integerMul_one_right {x : V} (hx : x ∈ (integers : V)) :
    integerMul x (integerOfNat 1) = x := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rw [integerMul_integerOfNat_right (V := V) haω hbω one_mem_ω]
  simp [cardMul_one_right_of_mem_ω (V := V) haω,
    cardMul_one_right_of_mem_ω (V := V) hbω]

lemma integerMul_one_left {x : V} (hx : x ∈ (integers : V)) :
    integerMul (integerOfNat 1) x = x := by
  rw [integerMul_comm (V := V) (integerOfNat_mem_integers (V := V) one_mem_ω) hx]
  exact integerMul_one_right (V := V) hx

lemma integerMul_ne_zero_of_ne_zero {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hx0 : x ≠ integerOfNat 0) (hy0 : y ≠ integerOfNat 0) :
    integerMul x y ≠ integerOfNat 0 := by
  intro hxy0
  have hxEq0 : x = integerOfNat 0 := by
    apply integerMul_cancel_right_of_ne_zero (V := V) hx
      (integerOfNat_mem_integers (V := V) zero_mem_ω) hy hy0
    calc
      integerMul x y = integerOfNat 0 := hxy0
      _ = integerMul (integerOfNat 0) y := by
            symm
            exact integerMul_zero_left (V := V) hy
  exact hx0 hxEq0

lemma integerNeg_zero : integerNeg (integerOfNat 0) = integerOfNat (0 : V) := by
  simpa [integerOfNat] using (integerNeg_eq (V := V) zero_mem_ω zero_mem_ω)

lemma integerNeg_neg {x : V} (hx : x ∈ (integers : V)) :
    integerNeg (integerNeg x) = x := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rw [integerNeg_eq (V := V) haω hbω, integerNeg_eq (V := V) hbω haω]

lemma integerNeg_ne_zero {x : V} (hx : x ∈ (integers : V)) (hx0 : x ≠ integerOfNat 0) :
    integerNeg x ≠ integerOfNat 0 := by
  intro hneg0
  apply hx0
  calc
    x = integerNeg (integerNeg x) := by
      symm
      exact integerNeg_neg (V := V) hx
    _ = integerNeg (integerOfNat 0) := by rw [hneg0]
    _ = integerOfNat 0 := integerNeg_zero

lemma integerNeg_one : integerNeg (integerOfNat (1 : V)) = integerMk 0 1 := by
  simpa [integerOfNat] using (integerNeg_eq (V := V) one_mem_ω zero_mem_ω)

lemma integerMul_neg_one_right {x : V} (hx : x ∈ (integers : V)) :
    integerMul x (integerNeg (integerOfNat 1)) = integerNeg x := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rw [integerNeg_one (V := V)]
  rw [integerMul_integerMk_zero_right (V := V) haω hbω one_mem_ω]
  rw [integerNeg_eq (V := V) haω hbω]
  simp [cardMul_one_right_of_mem_ω (V := V) haω,
    cardMul_one_right_of_mem_ω (V := V) hbω]

lemma integerMul_neg_one_left {x : V} (hx : x ∈ (integers : V)) :
    integerMul (integerNeg (integerOfNat 1)) x = integerNeg x := by
  rw [integerMul_comm (V := V)
    (integerNeg_mem_integers (V := V)
      (integerOfNat_mem_integers (V := V) one_mem_ω)) hx]
  exact integerMul_neg_one_right (V := V) hx

lemma integerNeg_eq_integerMul_neg_one_right {x : V} (hx : x ∈ (integers : V)) :
    integerNeg x = integerMul x (integerNeg (integerOfNat 1)) := by
  symm
  exact integerMul_neg_one_right (V := V) hx

lemma integerNeg_eq_integerMul_neg_one_left {x : V} (hx : x ∈ (integers : V)) :
    integerNeg x = integerMul (integerNeg (integerOfNat 1)) x := by
  symm
  exact integerMul_neg_one_left (V := V) hx

lemma integerMul_neg_right {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerMul x (integerNeg y) = integerNeg (integerMul x y) := by
  have hxy : integerMul x y ∈ (integers : V) := integerMul_mem_integers (V := V) hx hy
  have hnegOne : integerNeg (integerOfNat 1) ∈ (integers : V) :=
    integerNeg_mem_integers (V := V) (integerOfNat_mem_integers (V := V) one_mem_ω)
  calc
    integerMul x (integerNeg y)
        = integerMul x (integerMul y (integerNeg (integerOfNat 1))) := by
            rw [← integerNeg_eq_integerMul_neg_one_right (V := V) hy]
    _ = integerMul (integerMul x y) (integerNeg (integerOfNat 1)) := by
          rw [← integerMul_assoc (V := V) hx hy hnegOne]
    _ = integerNeg (integerMul x y) := by
          exact integerMul_neg_one_right (V := V) hxy

lemma integerMul_neg_left {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerMul (integerNeg x) y = integerNeg (integerMul x y) := by
  have hnegx : integerNeg x ∈ (integers : V) := integerNeg_mem_integers (V := V) hx
  calc
    integerMul (integerNeg x) y = integerMul y (integerNeg x) := by
      rw [integerMul_comm (V := V) hnegx hy]
    _ = integerNeg (integerMul y x) := by
      exact integerMul_neg_right (V := V) hy hx
    _ = integerNeg (integerMul x y) := by
      rw [integerMul_comm (V := V) hy hx]

lemma integerMul_neg_neg {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerMul (integerNeg x) (integerNeg y) = integerMul x y := by
  have hnegy : integerNeg y ∈ (integers : V) := integerNeg_mem_integers (V := V) hy
  calc
    integerMul (integerNeg x) (integerNeg y)
        = integerNeg (integerMul x (integerNeg y)) := by
            exact integerMul_neg_left (V := V) hx hnegy
    _ = integerNeg (integerNeg (integerMul x y)) := by
          rw [integerMul_neg_right (V := V) hx hy]
    _ = integerMul x y := by
          exact integerNeg_neg (V := V) (integerMul_mem_integers (V := V) hx hy)

lemma integerNeg_add {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerNeg (integerAdd x y) = integerAdd (integerNeg x) (integerNeg y) := by
  have hxy : integerAdd x y ∈ (integers : V) := integerAdd_mem_integers (V := V) hx hy
  have hnegOne : integerNeg (integerOfNat 1) ∈ (integers : V) :=
    integerNeg_mem_integers (V := V) (integerOfNat_mem_integers (V := V) one_mem_ω)
  calc
    integerNeg (integerAdd x y)
        = integerMul (integerNeg (integerOfNat 1)) (integerAdd x y) := by
            rw [integerNeg_eq_integerMul_neg_one_left (V := V) hxy]
    _ = integerAdd
          (integerMul (integerNeg (integerOfNat 1)) x)
          (integerMul (integerNeg (integerOfNat 1)) y) := by
            exact integerMul_distrib_left (V := V) hnegOne hx hy
    _ = integerAdd (integerNeg x) (integerMul (integerNeg (integerOfNat 1)) y) := by
          rw [integerMul_neg_one_left (V := V) hx]
    _ = integerAdd (integerNeg x) (integerNeg y) := by
          rw [integerMul_neg_one_left (V := V) hy]

def integerLE (x y : V) : Prop :=
  ∃ n ∈ (ω : V), integerAdd x (integerOfNat n) = y

instance integerLE.definable : ℒₛₑₜ-relation[V] integerLE := by
  change ℒₛₑₜ-relation[V] (fun x y ↦ ∃ n : V, n ∈ (ω : V) ∧ integerAdd x (integerOfNat n) = y)
  definability

lemma integerMk_le_iff {a b c d : V}
    (haω : a ∈ (ω : V)) (hbω : b ∈ (ω : V))
    (hcω : c ∈ (ω : V)) (hdω : d ∈ (ω : V)) :
    integerLE (integerMk a b) (integerMk c d) ↔ cardAdd a d ⊆ cardAdd c b := by
  constructor
  · rintro ⟨n, hnω, hEq⟩
    have hEq' : integerMk (cardAdd a n) b = integerMk c d := by
      calc
        integerMk (cardAdd a n) b = integerAdd (integerMk a b) (integerOfNat n) := by
          symm
          exact integerAdd_integerOfNat_right (V := V) haω hbω hnω
        _ = integerMk c d := hEq
    have hBase :
        cardAdd (cardAdd a d) n = cardAdd c b := by
      have hRel := (integerMk_eq_iff (V := V)
        (cardAdd_mem_ω (V := V) haω hnω) hbω hcω hdω).1 hEq'
      calc
        cardAdd (cardAdd a d) n = cardAdd a (cardAdd d n) := by
          rw [cardAdd_assoc_of_mem_ω (V := V) haω hdω hnω]
        _ = cardAdd a (cardAdd n d) := by
          rw [cardAdd_comm_of_mem_ω (V := V) hdω hnω]
        _ = cardAdd (cardAdd a n) d := by
          rw [← cardAdd_assoc_of_mem_ω (V := V) haω hnω hdω]
        _ = cardAdd c b := hRel
    exact hBase ▸ subset_cardAdd_left_of_mem_ω (V := V)
      (cardAdd_mem_ω (V := V) haω hdω) hnω
  · intro hSub
    rcases exists_cardAdd_eq_of_subset_of_mem_ω (V := V)
        (cardAdd_mem_ω (V := V) haω hdω)
        (cardAdd_mem_ω (V := V) hcω hbω) hSub with ⟨n, hnω, hEq⟩
    refine ⟨n, hnω, ?_⟩
    calc
      integerAdd (integerMk a b) (integerOfNat n) = integerMk (cardAdd a n) b := by
        exact integerAdd_integerOfNat_right (V := V) haω hbω hnω
      _ = integerMk c d := by
        apply (integerMk_eq_iff (V := V)
          (cardAdd_mem_ω (V := V) haω hnω) hbω hcω hdω).2
        calc
          cardAdd (cardAdd a n) d = cardAdd a (cardAdd n d) := by
            rw [cardAdd_assoc_of_mem_ω (V := V) haω hnω hdω]
          _ = cardAdd a (cardAdd d n) := by
            rw [cardAdd_comm_of_mem_ω (V := V) hnω hdω]
          _ = cardAdd (cardAdd a d) n := by
            rw [← cardAdd_assoc_of_mem_ω (V := V) haω hdω hnω]
          _ = cardAdd c b := hEq

lemma integerOfNat_le_iff {m n : V}
    (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    integerLE (integerOfNat m) (integerOfNat n) ↔ m ⊆ n := by
  simpa [integerOfNat, cardAdd_zero_right_of_mem_ω (V := V) hmω,
    cardAdd_zero_right_of_mem_ω (V := V) hnω] using
      (integerMk_le_iff (V := V) hmω zero_mem_ω hnω zero_mem_ω)

lemma integerLE_mem_integers_right {x y : V}
    (hx : x ∈ (integers : V)) (hxy : integerLE x y) :
    y ∈ (integers : V) := by
  rcases hxy with ⟨n, hnω, hEq⟩
  rw [← hEq]
  exact integerAdd_mem_integers (V := V) hx (integerOfNat_mem_integers (V := V) hnω)

lemma integerLE_refl {x : V} (hx : x ∈ (integers : V)) : integerLE x x := by
  exact ⟨0, zero_mem_ω, integerAdd_zero_right (V := V) hx⟩

lemma integerLE_trans {x y z : V}
    (hx : x ∈ (integers : V)) (hxy : integerLE x y) (hyz : integerLE y z) :
    integerLE x z := by
  rcases hxy with ⟨m, hmω, hxyEq⟩
  rcases hyz with ⟨n, hnω, hyzEq⟩
  have hmInt : integerOfNat m ∈ (integers : V) := integerOfNat_mem_integers (V := V) hmω
  have hnInt : integerOfNat n ∈ (integers : V) := integerOfNat_mem_integers (V := V) hnω
  refine ⟨cardAdd m n, cardAdd_mem_ω (V := V) hmω hnω, ?_⟩
  calc
    integerAdd x (integerOfNat (cardAdd m n))
        = integerAdd x (integerAdd (integerOfNat m) (integerOfNat n)) := by
            rw [integerAdd_integerOfNat (V := V) hmω hnω]
    _ = integerAdd (integerAdd x (integerOfNat m)) (integerOfNat n) := by
          rw [← integerAdd_assoc (V := V) hx hmInt hnInt]
    _ = integerAdd y (integerOfNat n) := by
          rw [hxyEq]
    _ = z := hyzEq

lemma integerLE_antisymm {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hxy : integerLE x y) (hyx : integerLE y x) :
    x = y := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  apply (integerMk_eq_iff (V := V) haω hbω hcω hdω).2
  exact subset_antisymm
    ((integerMk_le_iff (V := V) haω hbω hcω hdω).1 hxy)
    ((integerMk_le_iff (V := V) hcω hdω haω hbω).1 hyx)

lemma integerLE_total {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerLE x y ∨ integerLE y x := by
  rcases exists_integerMk_of_mem_integers (V := V) hx with ⟨a, haω, b, hbω, rfl⟩
  rcases exists_integerMk_of_mem_integers (V := V) hy with ⟨c, hcω, d, hdω, rfl⟩
  letI : IsOrdinal (cardAdd a d) := IsOrdinal.of_mem (cardAdd_mem_ω (V := V) haω hdω)
  letI : IsOrdinal (cardAdd c b) := IsOrdinal.of_mem (cardAdd_mem_ω (V := V) hcω hbω)
  rcases IsOrdinal.subset_or_supset (α := cardAdd a d) (β := cardAdd c b) with (hSub | hSub)
  · exact Or.inl ((integerMk_le_iff (V := V) haω hbω hcω hdω).2 hSub)
  · exact Or.inr ((integerMk_le_iff (V := V) hcω hdω haω hbω).2 hSub)

lemma integerLE_add_right {x y z : V}
    (hx : x ∈ (integers : V)) (hz : z ∈ (integers : V)) (hxy : integerLE x y) :
    integerLE (integerAdd x z) (integerAdd y z) := by
  rcases hxy with ⟨n, hnω, hEq⟩
  have hnInt : integerOfNat n ∈ (integers : V) := integerOfNat_mem_integers (V := V) hnω
  refine ⟨n, hnω, ?_⟩
  calc
    integerAdd (integerAdd x z) (integerOfNat n)
        = integerAdd x (integerAdd z (integerOfNat n)) := by
            rw [integerAdd_assoc (V := V) hx hz hnInt]
    _ = integerAdd x (integerAdd (integerOfNat n) z) := by
          rw [integerAdd_comm (V := V) hz hnInt]
    _ = integerAdd (integerAdd x (integerOfNat n)) z := by
          rw [← integerAdd_assoc (V := V) hx hnInt hz]
    _ = integerAdd y z := by
          rw [hEq]

lemma integerLE_add_left {x y z : V}
    (hx : x ∈ (integers : V)) (hz : z ∈ (integers : V)) (hxy : integerLE x y) :
    integerLE (integerAdd z x) (integerAdd z y) := by
  have hy : y ∈ (integers : V) := integerLE_mem_integers_right (V := V) hx hxy
  simpa [integerAdd_comm (V := V) hz hx, integerAdd_comm (V := V) hz hy] using
    (integerLE_add_right (V := V) hx hz hxy)

lemma integerLE_zero_iff_exists_integerOfNat {z : V} :
    integerLE (integerOfNat 0) z ↔ ∃ n ∈ (ω : V), z = integerOfNat n := by
  constructor
  · rintro ⟨n, hnω, hEq⟩
    refine ⟨n, hnω, ?_⟩
    calc
      z = integerAdd (integerOfNat 0) (integerOfNat n) := hEq.symm
      _ = integerOfNat n := integerAdd_zero_left (V := V)
            (integerOfNat_mem_integers (V := V) hnω)
  · rintro ⟨n, hnω, rfl⟩
    exact ⟨n, hnω, integerAdd_zero_left (V := V)
      (integerOfNat_mem_integers (V := V) hnω)⟩

lemma integerLE_mul_right_of_nonneg {x y z : V}
    (hx : x ∈ (integers : V)) (hz : z ∈ (integers : V))
    (hxy : integerLE x y) (hzNonneg : integerLE (integerOfNat 0) z) :
    integerLE (integerMul x z) (integerMul y z) := by
  rcases hxy with ⟨n, hnω, hxyEq⟩
  rcases (integerLE_zero_iff_exists_integerOfNat (V := V) (z := z)).1 hzNonneg with ⟨m, hmω, rfl⟩
  have hnInt : integerOfNat n ∈ (integers : V) := integerOfNat_mem_integers (V := V) hnω
  have hmInt : integerOfNat m ∈ (integers : V) := integerOfNat_mem_integers (V := V) hmω
  refine ⟨cardMul n m, cardMul_mem_ω (V := V) hnω hmω, ?_⟩
  calc
    integerAdd (integerMul x (integerOfNat m)) (integerOfNat (cardMul n m))
        = integerAdd (integerMul x (integerOfNat m))
            (integerMul (integerOfNat n) (integerOfNat m)) := by
              rw [← integerMul_integerOfNat (V := V) hnω hmω]
    _ = integerMul (integerAdd x (integerOfNat n)) (integerOfNat m) := by
          rw [← integerMul_distrib_right (V := V) hx hnInt hmInt]
    _ = integerMul y (integerOfNat m) := by
          rw [hxyEq]

lemma integerLE_mul_left_of_nonneg {x y z : V}
    (hx : x ∈ (integers : V)) (hz : z ∈ (integers : V))
    (hxy : integerLE x y) (hzNonneg : integerLE (integerOfNat 0) z) :
    integerLE (integerMul z x) (integerMul z y) := by
  have hy : y ∈ (integers : V) := integerLE_mem_integers_right (V := V) hx hxy
  simpa [integerMul_comm (V := V) hz hx, integerMul_comm (V := V) hz hy] using
    (integerLE_mul_right_of_nonneg (V := V) hx hz hxy hzNonneg)

lemma integerLE_one_of_nonneg_ne_zero {x : V}
    (hxNonneg : integerLE (integerOfNat 0) x) (hx0 : x ≠ integerOfNat 0) :
    integerLE (integerOfNat 1) x := by
  rcases (integerLE_zero_iff_exists_integerOfNat (V := V) (z := x)).1 hxNonneg with ⟨n, hnω, rfl⟩
  have hn0 : n ≠ (0 : V) := by
    intro hn0
    apply hx0
    simp [hn0]
  exact (integerOfNat_le_iff (V := V) one_mem_ω hnω).2 <|
    one_subset_of_ne_zero_mem_ω (V := V) hnω hn0

lemma integerLE_zero_one : integerLE (integerOfNat (0 : V)) (integerOfNat 1) := by
  refine ⟨1, one_mem_ω, ?_⟩
  exact integerAdd_zero_left (V := V)
    (integerOfNat_mem_integers (V := V) one_mem_ω)

lemma integerLE_zero_of_one_le {x : V}
    (h1x : integerLE (integerOfNat 1) x) :
    integerLE (integerOfNat 0) x := by
  exact integerLE_trans (V := V)
    (integerOfNat_mem_integers (V := V) zero_mem_ω)
    (integerLE_zero_one (V := V))
    h1x

lemma integer_ne_zero_of_one_le {x : V}
    (h1x : integerLE (integerOfNat 1) x) :
    x ≠ integerOfNat 0 := by
  intro hx0
  have h10 : integerLE (integerOfNat (1 : V)) (integerOfNat 0) := by
    simpa [hx0] using h1x
  have hsub : (1 : V) ⊆ (0 : V) :=
    (integerOfNat_le_iff (V := V) one_mem_ω zero_mem_ω).1 h10
  have : (0 : V) ∈ (0 : V) := hsub 0 zero_mem_one
  simp [zero_def] at this

lemma integerAdd_pos_of_pos {x y : V}
    (hy : y ∈ (integers : V))
    (h1x : integerLE (integerOfNat 1) x) (h1y : integerLE (integerOfNat 1) y) :
    integerLE (integerOfNat 1) (integerAdd x y) := by
  have h0y : integerLE (integerOfNat 0) y :=
    integerLE_zero_of_one_le (V := V) h1y
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have hOneLeOnePlusY : integerLE (integerOfNat 1) (integerAdd (integerOfNat 1) y) := by
    have h := integerLE_add_left (V := V)
      (integerOfNat_mem_integers (V := V) zero_mem_ω)
      h1Int
      h0y
    simpa [integerAdd_zero_right (V := V) h1Int] using h
  have hOnePlusYLeXPlusY : integerLE (integerAdd (integerOfNat 1) y) (integerAdd x y) := by
    exact integerLE_add_right (V := V) h1Int hy h1x
  exact integerLE_trans (V := V) h1Int hOneLeOnePlusY hOnePlusYLeXPlusY

lemma integerNeg_nonpos_of_nonneg {x : V}
    (hxNonneg : integerLE (integerOfNat 0) x) :
    integerLE (integerNeg x) (integerOfNat 0) := by
  rcases (integerLE_zero_iff_exists_integerOfNat (V := V) (z := x)).1 hxNonneg with ⟨n, hnω, rfl⟩
  rw [show integerNeg (integerOfNat n) = integerMk 0 n by
    simpa [integerOfNat] using (integerNeg_eq (V := V) hnω zero_mem_ω)]
  exact (integerMk_le_iff (V := V) zero_mem_ω hnω zero_mem_ω zero_mem_ω).2 <| by
    rw [cardAdd_zero_left_of_mem_ω (V := V) zero_mem_ω,
      cardAdd_zero_left_of_mem_ω (V := V) hnω]
    simp [zero_def]

lemma integerNeg_le_neg_one_of_nonneg_ne_zero {x : V}
    (hxNonneg : integerLE (integerOfNat 0) x) (hx0 : x ≠ integerOfNat 0) :
    integerLE (integerNeg x) (integerNeg (integerOfNat 1)) := by
  rcases (integerLE_zero_iff_exists_integerOfNat (V := V) (z := x)).1 hxNonneg with ⟨n, hnω, rfl⟩
  have hn0 : n ≠ (0 : V) := by
    intro hn0
    apply hx0
    simp [hn0]
  rw [show integerNeg (integerOfNat n) = integerMk 0 n by
    simpa [integerOfNat] using (integerNeg_eq (V := V) hnω zero_mem_ω)]
  rw [integerNeg_one (V := V)]
  exact (integerMk_le_iff (V := V) zero_mem_ω hnω zero_mem_ω one_mem_ω).2 <| by
    simpa [cardAdd_zero_left_of_mem_ω (V := V) hnω,
      cardAdd_zero_left_of_mem_ω (V := V) one_mem_ω] using
        one_subset_of_ne_zero_mem_ω (V := V) hnω hn0

lemma integerMul_nonneg_of_nonneg {x y : V}
    (hy : y ∈ (integers : V))
    (hxNonneg : integerLE (integerOfNat 0) x) (hyNonneg : integerLE (integerOfNat 0) y) :
    integerLE (integerOfNat 0) (integerMul x y) := by
  have h0Int : integerOfNat 0 ∈ (integers : V) := integerOfNat_mem_integers (V := V) zero_mem_ω
  have hMul :
      integerLE (integerMul (integerOfNat 0) y) (integerMul x y) :=
    integerLE_mul_right_of_nonneg (V := V) h0Int hy hxNonneg hyNonneg
  simpa [integerMul_zero_left (V := V) hy] using hMul

lemma integerMul_pos_of_pos {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hxNonneg : integerLE (integerOfNat 0) x) (hyNonneg : integerLE (integerOfNat 0) y)
    (hx0 : x ≠ integerOfNat 0) (hy0 : y ≠ integerOfNat 0) :
    integerLE (integerOfNat 1) (integerMul x y) := by
  apply integerLE_one_of_nonneg_ne_zero (V := V)
  · exact integerMul_nonneg_of_nonneg (V := V) hy hxNonneg hyNonneg
  · exact integerMul_ne_zero_of_ne_zero (V := V) hx hy hx0 hy0

lemma integerMul_pos_of_one_le {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (h1x : integerLE (integerOfNat 1) x) (h1y : integerLE (integerOfNat 1) y) :
    integerLE (integerOfNat 1) (integerMul x y) := by
  exact integerMul_pos_of_pos (V := V) hx hy
    (integerLE_zero_of_one_le (V := V) h1x)
    (integerLE_zero_of_one_le (V := V) h1y)
    (integer_ne_zero_of_one_le (V := V) h1x)
    (integer_ne_zero_of_one_le (V := V) h1y)

lemma integerMul_pos_neg {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hxNonneg : integerLE (integerOfNat 0) x) (hyNonneg : integerLE (integerOfNat 0) y)
    (hx0 : x ≠ integerOfNat 0) (hy0 : y ≠ integerOfNat 0) :
    integerLE (integerMul x (integerNeg y)) (integerNeg (integerOfNat 1)) := by
  rw [integerMul_neg_right (V := V) hx hy]
  apply integerNeg_le_neg_one_of_nonneg_ne_zero (V := V)
  · exact integerMul_nonneg_of_nonneg (V := V) hy hxNonneg hyNonneg
  · exact integerMul_ne_zero_of_ne_zero (V := V) hx hy hx0 hy0

lemma integerMul_neg_neg_of_pos {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (hxNonneg : integerLE (integerOfNat 0) x) (hyNonneg : integerLE (integerOfNat 0) y)
    (hx0 : x ≠ integerOfNat 0) (hy0 : y ≠ integerOfNat 0) :
    integerLE (integerOfNat 1) (integerMul (integerNeg x) (integerNeg y)) := by
  rw [integerMul_neg_neg (V := V) hx hy]
  exact integerMul_pos_of_pos (V := V) hx hy hxNonneg hyNonneg hx0 hy0

lemma integerPos_zero_neg_trichotomy {x : V} (hx : x ∈ (integers : V)) :
    x = integerOfNat (0 : V) ∨
      integerLE (integerOfNat 1) x ∨
      integerLE (integerOfNat 1) (integerNeg x) := by
  rcases exists_integerOfNat_or_integerMk_zero_of_mem_integers (V := V) hx with
    ⟨n, hnω, hNat | hNeg⟩
  · by_cases hn0 : n = (0 : V)
    · left
      simpa [hn0] using hNat
    · right
      left
      simpa [hNat] using
        ((integerOfNat_le_iff (V := V) one_mem_ω hnω).2
          (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0))
  · by_cases hn0 : n = (0 : V)
    · left
      simpa [integerOfNat, hn0] using hNeg
    · right
      right
      rw [hNeg]
      rw [show integerNeg (integerMk 0 n) = integerOfNat n by
        simpa [integerOfNat] using (integerNeg_eq (V := V) zero_mem_ω hnω)]
      exact (integerOfNat_le_iff (V := V) one_mem_ω hnω).2
        (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0)

lemma integerMul_self_pos_of_ne_zero {x : V}
    (hx : x ∈ (integers : V)) (hx0 : x ≠ integerOfNat 0) :
    integerLE (integerOfNat 1) (integerMul x x) := by
  rcases exists_integerOfNat_or_integerMk_zero_of_mem_integers_of_ne_zero
      (V := V) hx hx0 with ⟨n, hnω, hn0, hNat | hNeg⟩
  · rw [hNat]
    exact integerMul_pos_of_one_le (V := V)
      (integerOfNat_mem_integers (V := V) hnω)
      (integerOfNat_mem_integers (V := V) hnω)
      ((integerOfNat_le_iff (V := V) one_mem_ω hnω).2
        (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0))
      ((integerOfNat_le_iff (V := V) one_mem_ω hnω).2
        (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0))
  · rw [hNeg]
    rw [show integerMk 0 n = integerNeg (integerOfNat n) by
      simpa [integerOfNat] using (integerNeg_eq (V := V) hnω zero_mem_ω).symm]
    rw [integerMul_neg_neg (V := V)
      (integerOfNat_mem_integers (V := V) hnω)
      (integerOfNat_mem_integers (V := V) hnω)]
    exact integerMul_pos_of_one_le (V := V)
      (integerOfNat_mem_integers (V := V) hnω)
      (integerOfNat_mem_integers (V := V) hnω)
      ((integerOfNat_le_iff (V := V) one_mem_ω hnω).2
        (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0))
      ((integerOfNat_le_iff (V := V) one_mem_ω hnω).2
        (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0))

lemma integerOrder_trichotomy {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    x = y ∨
      integerLE (integerOfNat 1) (integerAdd y (integerNeg x)) ∨
      integerLE (integerOfNat 1) (integerAdd x (integerNeg y)) := by
  have hnegx : integerNeg x ∈ (integers : V) := integerNeg_mem_integers (V := V) hx
  have hnegy : integerNeg y ∈ (integers : V) := integerNeg_mem_integers (V := V) hy
  have hdiffInt : integerAdd y (integerNeg x) ∈ (integers : V) :=
    integerAdd_mem_integers (V := V) hy hnegx
  rcases integerPos_zero_neg_trichotomy (V := V) hdiffInt with hdiff0 | hdiffPos | hdiffNeg
  · left
    apply Eq.symm
    calc
      y = integerAdd y (integerOfNat (0 : V)) := by
            symm
            exact integerAdd_zero_right (V := V) hy
      _ = integerAdd y (integerAdd (integerNeg x) x) := by
            rw [integerAdd_left_neg (V := V) hx]
      _ = integerAdd (integerAdd y (integerNeg x)) x := by
            symm
            exact integerAdd_assoc (V := V) hy hnegx hx
      _ = integerAdd (integerOfNat (0 : V)) x := by
            rw [hdiff0]
      _ = x := by
            exact integerAdd_zero_left (V := V) hx
  · exact Or.inr <| Or.inl hdiffPos
  · exact Or.inr <| Or.inr <| by
      simpa [integerNeg_add (V := V) hy hnegx, integerNeg_neg (V := V) hx,
        integerAdd_comm (V := V) (integerNeg_mem_integers (V := V) hy) hx] using hdiffNeg

end LO.FirstOrder.SetTheory
