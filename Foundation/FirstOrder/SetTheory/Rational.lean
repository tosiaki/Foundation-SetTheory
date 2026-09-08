module

public import Foundation.FirstOrder.SetTheory.Integer

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def ratNum (p : V) : V := kpair.π₁ p

noncomputable def ratDen (p : V) : V := kpair.π₂ p

instance ratNum.definable : ℒₛₑₜ-function₁[V] ratNum := by
  simpa [ratNum] using (show ℒₛₑₜ-function₁[V] kpair.π₁ from inferInstance)

instance ratDen.definable : ℒₛₑₜ-function₁[V] ratDen := by
  simpa [ratDen] using (show ℒₛₑₜ-function₁[V] kpair.π₂ from inferInstance)

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma ratNum_kpair (z n : V) : ratNum ⟨z, n⟩ₖ = z := by
  simp [ratNum]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma ratDen_kpair (z n : V) : ratDen ⟨z, n⟩ₖ = n := by
  simp [ratDen]

/-- Representatives for rationals: an integer paired with a nonzero integer denominator. -/
noncomputable def rationalRep : V := (integers : V) ×ˢ ((integers : V) \ {integerOfNat (0 : V)})

@[definability] instance rationalRep.definable :
    ℒₛₑₜ-predicate[V] (· = rationalRep) := by
  change ℒₛₑₜ-predicate[V] (· = ((integers : V) ×ˢ ((integers : V) \ {integerOfNat (0 : V)})))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_rationalRep_iff {p : V} :
    p ∈ (rationalRep : V) ↔
      ∃ z ∈ (integers : V), ∃ n ∈ (integers : V), n ≠ integerOfNat (0 : V) ∧ p = ⟨z, n⟩ₖ := by
  constructor
  · intro hp
    rcases mem_prod_iff.mp hp with ⟨z, hzInt, n, hn, rfl⟩
    exact ⟨z, hzInt, n, (mem_sdiff_iff.mp hn).1, by
      simpa [mem_singleton_iff] using (mem_sdiff_iff.mp hn).2, rfl⟩
  · rintro ⟨z, hzInt, n, hnInt, hn0, rfl⟩
    refine mem_prod_iff.mpr ⟨z, hzInt, n, ?_, rfl⟩
    exact mem_sdiff_iff.mpr ⟨hnInt, by simpa [mem_singleton_iff] using hn0⟩

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma kpair_mem_rationalRep_iff {z n : V} :
    ⟨z, n⟩ₖ ∈ (rationalRep : V) ↔
      z ∈ (integers : V) ∧ n ∈ (integers : V) ∧ n ≠ integerOfNat (0 : V) := by
  constructor
  · intro hp
    rcases mem_prod_iff.mp hp with ⟨z', hz'Int, n', hn', hEq⟩
    rcases kpair_inj hEq with ⟨rfl, rfl⟩
    exact ⟨hz'Int, (mem_sdiff_iff.mp hn').1, by
      simpa [mem_singleton_iff] using (mem_sdiff_iff.mp hn').2⟩
  · rintro ⟨hzInt, hnInt, hn0⟩
    exact (mem_rationalRep_iff (V := V)).2 ⟨z, hzInt, n, hnInt, hn0, rfl⟩

noncomputable def rationalRel : V :=
  {r ∈ rationalRep ×ˢ rationalRep ;
    integerMul (ratNum (kpair.π₁ r) : V) (ratDen (kpair.π₂ r) : V) =
      integerMul (ratNum (kpair.π₂ r) : V) (ratDen (kpair.π₁ r) : V)}

instance rationalRel.definable :
    ℒₛₑₜ-predicate[V] (· = rationalRel) := by
  change ℒₛₑₜ-predicate[V] (· = {r ∈ (rationalRep : V) ×ˢ rationalRep ;
    integerMul (ratNum (kpair.π₁ r) : V) (ratDen (kpair.π₂ r) : V) =
      integerMul (ratNum (kpair.π₂ r) : V) (ratDen (kpair.π₁ r) : V)})
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalRel_subset_prod : (rationalRel : V) ⊆ rationalRep ×ˢ rationalRep := sep_subset

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma kpair_mem_rationalRel_iff {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hm0 : m ≠ integerOfNat (0 : V)) (hn0 : n ≠ integerOfNat (0 : V)) :
    ⟨⟨z, m⟩ₖ, ⟨w, n⟩ₖ⟩ₖ ∈ (rationalRel : V) ↔
      integerMul z n = integerMul w m := by
  constructor
  · intro h
    rcases mem_sep_iff.mp h with ⟨_, hEq⟩
    simpa [ratNum, ratDen] using hEq
  · intro hCross
    refine mem_sep_iff.mpr ⟨?_, ?_⟩
    · have hLeft : ⟨z, m⟩ₖ ∈ (rationalRep : V) := by
        exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hzInt, hmInt, hm0⟩
      have hRight : ⟨w, n⟩ₖ ∈ (rationalRep : V) := by
        exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hwInt, hnInt, hn0⟩
      simpa [mem_prod_iff] using And.intro hLeft hRight
    · simpa [ratNum, ratDen] using hCross

lemma rationalRel_isEquivalenceOn : IsEquivalenceOn (rationalRel : V) rationalRep := by
  refine ⟨rationalRel_subset_prod, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_rationalRep_iff.mp hp with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
    exact (kpair_mem_rationalRel_iff (V := V) hzInt hzInt hnInt hnInt hn0 hn0).2 rfl
  · intro p hp q hq hpq
    rcases mem_rationalRep_iff.mp hp with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
    rcases mem_rationalRep_iff.mp hq with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
    have hCross := (kpair_mem_rationalRel_iff (V := V) hzInt hwInt hmInt hnInt hm0 hn0).1 hpq
    exact (kpair_mem_rationalRel_iff (V := V) hwInt hzInt hnInt hmInt hn0 hm0).2 hCross.symm
  · intro p hp q hq r hr hpq hqr
    rcases mem_rationalRep_iff.mp hp with ⟨x, hxInt, m, hmInt, hm0, rfl⟩
    rcases mem_rationalRep_iff.mp hq with ⟨y, hyInt, n, hnInt, hn0, rfl⟩
    rcases mem_rationalRep_iff.mp hr with ⟨z, hzInt, l, hlInt, hl0, rfl⟩
    have hxy := (kpair_mem_rationalRel_iff (V := V) hxInt hyInt hmInt hnInt hm0 hn0).1 hpq
    have hyz := (kpair_mem_rationalRel_iff (V := V) hyInt hzInt hnInt hlInt hn0 hl0).1 hqr
    have hxyMul : integerMul (integerMul x n) l = integerMul (integerMul y m) l := by
      exact congrArg (fun t => integerMul t l) hxy
    have hyzMul : integerMul (integerMul y l) m = integerMul (integerMul z n) m := by
      exact congrArg (fun t => integerMul t m) hyz
    have hxl_eq_yml : integerMul (integerMul x l) n = integerMul y (integerMul m l) := by
      calc
        integerMul (integerMul x l) n
            = integerMul x (integerMul l n) := integerMul_assoc (V := V) hxInt hlInt hnInt
        _ = integerMul x (integerMul n l) := by
              rw [integerMul_comm (V := V) hlInt hnInt]
        _ = integerMul (integerMul x n) l := by
              rw [← integerMul_assoc (V := V) hxInt hnInt hlInt]
        _ = integerMul (integerMul y m) l := hxyMul
        _ = integerMul y (integerMul m l) := by
              rw [integerMul_assoc (V := V) hyInt hmInt hlInt]
    have hyml_eq_zmn : integerMul y (integerMul m l) = integerMul (integerMul z m) n := by
      calc
        integerMul y (integerMul m l)
            = integerMul y (integerMul l m) := by
              rw [integerMul_comm (V := V) hmInt hlInt]
        _ = integerMul (integerMul y l) m := by
              rw [← integerMul_assoc (V := V) hyInt hlInt hmInt]
        _ = integerMul (integerMul z n) m := hyzMul
        _ = integerMul z (integerMul n m) := by
              rw [integerMul_assoc (V := V) hzInt hnInt hmInt]
        _ = integerMul z (integerMul m n) := by
              rw [integerMul_comm (V := V) hnInt hmInt]
        _ = integerMul (integerMul z m) n := by
              rw [← integerMul_assoc (V := V) hzInt hmInt hnInt]
    have hScaled : integerMul (integerMul x l) n = integerMul (integerMul z m) n := by
      exact hxl_eq_yml.trans hyml_eq_zmn
    have hCross : integerMul x l = integerMul z m := by
      apply integerMul_cancel_right_of_ne_zero (V := V)
      · exact integerMul_mem_integers (V := V) hxInt hlInt
      · exact integerMul_mem_integers (V := V) hzInt hmInt
      · exact hnInt
      · exact hn0
      · exact hScaled
    exact (kpair_mem_rationalRel_iff (V := V) hxInt hzInt hmInt hlInt hm0 hl0).2 hCross

noncomputable def rationalAddRep (p q : V) : V :=
  ⟨integerAdd
      (integerMul (ratNum p : V) (ratDen q : V))
      (integerMul (ratNum q : V) (ratDen p : V)),
    integerMul (ratDen p : V) (ratDen q : V)⟩ₖ

instance rationalAddRep.definable : ℒₛₑₜ-function₂[V] rationalAddRep := by
  change ℒₛₑₜ-function₂[V] (fun p q ↦
    ⟨integerAdd
        (integerMul (ratNum p : V) (ratDen q : V))
        (integerMul (ratNum q : V) (ratDen p : V)),
      integerMul (ratDen p : V) (ratDen q : V)⟩ₖ)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma rationalAddRep_kpair (z m w n : V) :
    rationalAddRep ⟨z, m⟩ₖ ⟨w, n⟩ₖ =
      ⟨integerAdd (integerMul z n) (integerMul w m), integerMul m n⟩ₖ := by
  simp [rationalAddRep]

lemma rationalAddRep_mem_rationalRep {p q : V}
    (hp : p ∈ (rationalRep : V)) (hq : q ∈ (rationalRep : V)) :
    rationalAddRep p q ∈ (rationalRep : V) := by
  rcases mem_rationalRep_iff.mp hp with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
  rcases mem_rationalRep_iff.mp hq with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
  simpa [rationalAddRep] using (kpair_mem_rationalRep_iff (V := V)).2
    ⟨integerAdd_mem_integers (V := V)
        (integerMul_mem_integers (V := V) hzInt hnInt)
        (integerMul_mem_integers (V := V) hwInt hmInt),
      integerMul_mem_integers (V := V) hmInt hnInt,
      integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0⟩

lemma rationalAddRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (rationalRep : V)) (hp₂ : p₂ ∈ (rationalRep : V))
    (hq₁ : q₁ ∈ (rationalRep : V)) (hq₂ : q₂ ∈ (rationalRep : V))
    (hpp : ⟨p₁, p₂⟩ₖ ∈ (rationalRel : V)) (hqq : ⟨q₁, q₂⟩ₖ ∈ (rationalRel : V)) :
    ⟨rationalAddRep p₁ q₁, rationalAddRep p₂ q₂⟩ₖ ∈ (rationalRel : V) := by
  rcases mem_rationalRep_iff.mp hp₁ with ⟨a, haInt, b, hbInt, hb0, rfl⟩
  rcases mem_rationalRep_iff.mp hp₂ with ⟨c, hcInt, d, hdInt, hd0, rfl⟩
  rcases mem_rationalRep_iff.mp hq₁ with ⟨e, heInt, f, hfInt, hf0, rfl⟩
  rcases mem_rationalRep_iff.mp hq₂ with ⟨g, hgInt, h, hhInt, hh0, rfl⟩
  have hppCross :=
    (kpair_mem_rationalRel_iff (V := V) haInt hcInt hbInt hdInt hb0 hd0).1 hpp
  have hqqCross :=
    (kpair_mem_rationalRel_iff (V := V) heInt hgInt hfInt hhInt hf0 hh0).1 hqq
  have hafInt : integerMul a f ∈ (integers : V) := integerMul_mem_integers (V := V) haInt hfInt
  have hebInt : integerMul e b ∈ (integers : V) := integerMul_mem_integers (V := V) heInt hbInt
  have hchInt : integerMul c h ∈ (integers : V) := integerMul_mem_integers (V := V) hcInt hhInt
  have hgdInt : integerMul g d ∈ (integers : V) := integerMul_mem_integers (V := V) hgInt hdInt
  have hbfInt : integerMul b f ∈ (integers : V) := integerMul_mem_integers (V := V) hbInt hfInt
  have hdhInt : integerMul d h ∈ (integers : V) := integerMul_mem_integers (V := V) hdInt hhInt
  have hadInt : integerMul a d ∈ (integers : V) := integerMul_mem_integers (V := V) haInt hdInt
  have hcbInt : integerMul c b ∈ (integers : V) := integerMul_mem_integers (V := V) hcInt hbInt
  have hehInt : integerMul e h ∈ (integers : V) := integerMul_mem_integers (V := V) heInt hhInt
  have hgfInt : integerMul g f ∈ (integers : V) := integerMul_mem_integers (V := V) hgInt hfInt
  have hfhInt : integerMul f h ∈ (integers : V) := integerMul_mem_integers (V := V) hfInt hhInt
  have hbdInt : integerMul b d ∈ (integers : V) := integerMul_mem_integers (V := V) hbInt hdInt
  have hTerm₁ :
      integerMul (integerMul a f) (integerMul d h) =
        integerMul (integerMul c h) (integerMul b f) := by
    have hScaled :
        integerMul (integerMul a d) (integerMul f h) =
          integerMul (integerMul c b) (integerMul f h) := by
      exact congrArg (fun t ↦ integerMul t (integerMul f h)) hppCross
    calc
      integerMul (integerMul a f) (integerMul d h)
          = integerMul (integerMul (integerMul a f) d) h := by
              rw [integerMul_assoc (V := V) hafInt hdInt hhInt]
      _ = integerMul (integerMul (integerMul a d) f) h := by
            congr 1
            calc
              integerMul (integerMul a f) d
                  = integerMul a (integerMul f d) := by
                      rw [integerMul_assoc (V := V) haInt hfInt hdInt]
              _ = integerMul a (integerMul d f) := by
                    rw [integerMul_comm (V := V) hfInt hdInt]
              _ = integerMul (integerMul a d) f := by
                    rw [← integerMul_assoc (V := V) haInt hdInt hfInt]
      _ = integerMul (integerMul a d) (integerMul f h) := by
            rw [integerMul_assoc (V := V) hadInt hfInt hhInt]
      _ = integerMul (integerMul c b) (integerMul f h) := hScaled
      _ = integerMul c (integerMul b (integerMul f h)) := by
            rw [integerMul_assoc (V := V) hcInt hbInt hfhInt]
      _ = integerMul c (integerMul (integerMul b f) h) := by
            rw [← integerMul_assoc (V := V) hbInt hfInt hhInt]
      _ = integerMul c (integerMul h (integerMul b f)) := by
            rw [integerMul_comm (V := V) hbfInt hhInt]
      _ = integerMul (integerMul c h) (integerMul b f) := by
            rw [← integerMul_assoc (V := V) hcInt hhInt hbfInt]
  have hTerm₂ :
      integerMul (integerMul e b) (integerMul d h) =
        integerMul (integerMul g d) (integerMul b f) := by
    have hScaled :
        integerMul (integerMul e h) (integerMul b d) =
          integerMul (integerMul g f) (integerMul b d) := by
      exact congrArg (fun t ↦ integerMul t (integerMul b d)) hqqCross
    calc
      integerMul (integerMul e b) (integerMul d h)
          = integerMul e (integerMul b (integerMul d h)) := by
              rw [integerMul_assoc (V := V) heInt hbInt hdhInt]
      _ = integerMul e (integerMul (integerMul b d) h) := by
            rw [← integerMul_assoc (V := V) hbInt hdInt hhInt]
      _ = integerMul e (integerMul h (integerMul b d)) := by
            rw [integerMul_comm (V := V) hbdInt hhInt]
      _ = integerMul (integerMul e h) (integerMul b d) := by
            rw [← integerMul_assoc (V := V) heInt hhInt hbdInt]
      _ = integerMul (integerMul g f) (integerMul b d) := hScaled
      _ = integerMul g (integerMul f (integerMul b d)) := by
            rw [integerMul_assoc (V := V) hgInt hfInt hbdInt]
      _ = integerMul g (integerMul (integerMul f b) d) := by
            rw [← integerMul_assoc (V := V) hfInt hbInt hdInt]
      _ = integerMul g (integerMul (integerMul b f) d) := by
            rw [integerMul_comm (V := V) hfInt hbInt]
      _ = integerMul g (integerMul d (integerMul b f)) := by
            rw [integerMul_comm (V := V) hbfInt hdInt]
      _ = integerMul (integerMul g d) (integerMul b f) := by
            rw [← integerMul_assoc (V := V) hgInt hdInt hbfInt]
  have hCross :
      integerMul
          (integerAdd (integerMul a f) (integerMul e b))
          (integerMul d h) =
        integerMul
          (integerAdd (integerMul c h) (integerMul g d))
          (integerMul b f) := by
    calc
      integerMul
          (integerAdd (integerMul a f) (integerMul e b))
          (integerMul d h)
          =
        integerAdd
          (integerMul (integerMul a f) (integerMul d h))
          (integerMul (integerMul e b) (integerMul d h)) := by
            exact integerMul_distrib_right (V := V) hafInt hebInt hdhInt
      _ =
        integerAdd
          (integerMul (integerMul c h) (integerMul b f))
          (integerMul (integerMul g d) (integerMul b f)) := by
            rw [hTerm₁, hTerm₂]
      _ =
        integerMul
          (integerAdd (integerMul c h) (integerMul g d))
          (integerMul b f) := by
            symm
            exact integerMul_distrib_right (V := V) hchInt hgdInt hbfInt
  simpa [rationalAddRep] using (kpair_mem_rationalRel_iff (V := V)
    (integerAdd_mem_integers (V := V) hafInt hebInt)
    (integerAdd_mem_integers (V := V) hchInt hgdInt)
    hbfInt
    hdhInt
    (integerMul_ne_zero_of_ne_zero (V := V) hbInt hfInt hb0 hf0)
    (integerMul_ne_zero_of_ne_zero (V := V) hdInt hhInt hd0 hh0)).2 hCross

noncomputable def rationalMulRep (p q : V) : V :=
  ⟨integerMul (ratNum p : V) (ratNum q : V),
    integerMul (ratDen p : V) (ratDen q : V)⟩ₖ

instance rationalMulRep.definable : ℒₛₑₜ-function₂[V] rationalMulRep := by
  change ℒₛₑₜ-function₂[V] (fun p q ↦
    ⟨integerMul (ratNum p : V) (ratNum q : V),
      integerMul (ratDen p : V) (ratDen q : V)⟩ₖ)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma rationalMulRep_kpair (z m w n : V) :
    rationalMulRep ⟨z, m⟩ₖ ⟨w, n⟩ₖ =
      ⟨integerMul z w, integerMul m n⟩ₖ := by
  simp [rationalMulRep]

lemma rationalMulRep_mem_rationalRep {p q : V}
    (hp : p ∈ (rationalRep : V)) (hq : q ∈ (rationalRep : V)) :
    rationalMulRep p q ∈ (rationalRep : V) := by
  rcases mem_rationalRep_iff.mp hp with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
  rcases mem_rationalRep_iff.mp hq with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
  simpa [rationalMulRep] using (kpair_mem_rationalRep_iff (V := V)).2
    ⟨integerMul_mem_integers (V := V) hzInt hwInt,
      integerMul_mem_integers (V := V) hmInt hnInt,
      integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0⟩

lemma rationalMulRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (rationalRep : V)) (hp₂ : p₂ ∈ (rationalRep : V))
    (hq₁ : q₁ ∈ (rationalRep : V)) (hq₂ : q₂ ∈ (rationalRep : V))
    (hpp : ⟨p₁, p₂⟩ₖ ∈ (rationalRel : V)) (hqq : ⟨q₁, q₂⟩ₖ ∈ (rationalRel : V)) :
    ⟨rationalMulRep p₁ q₁, rationalMulRep p₂ q₂⟩ₖ ∈ (rationalRel : V) := by
  rcases mem_rationalRep_iff.mp hp₁ with ⟨a, haInt, b, hbInt, hb0, rfl⟩
  rcases mem_rationalRep_iff.mp hp₂ with ⟨c, hcInt, d, hdInt, hd0, rfl⟩
  rcases mem_rationalRep_iff.mp hq₁ with ⟨e, heInt, f, hfInt, hf0, rfl⟩
  rcases mem_rationalRep_iff.mp hq₂ with ⟨g, hgInt, h, hhInt, hh0, rfl⟩
  have hppCross :=
    (kpair_mem_rationalRel_iff (V := V) haInt hcInt hbInt hdInt hb0 hd0).1 hpp
  have hqqCross :=
    (kpair_mem_rationalRel_iff (V := V) heInt hgInt hfInt hhInt hf0 hh0).1 hqq
  have haeInt : integerMul a e ∈ (integers : V) := integerMul_mem_integers (V := V) haInt heInt
  have hcgInt : integerMul c g ∈ (integers : V) := integerMul_mem_integers (V := V) hcInt hgInt
  have hbfInt : integerMul b f ∈ (integers : V) := integerMul_mem_integers (V := V) hbInt hfInt
  have hdhInt : integerMul d h ∈ (integers : V) := integerMul_mem_integers (V := V) hdInt hhInt
  have hadInt : integerMul a d ∈ (integers : V) := integerMul_mem_integers (V := V) haInt hdInt
  have hcbInt : integerMul c b ∈ (integers : V) := integerMul_mem_integers (V := V) hcInt hbInt
  have hehInt : integerMul e h ∈ (integers : V) := integerMul_mem_integers (V := V) heInt hhInt
  have hgfInt : integerMul g f ∈ (integers : V) := integerMul_mem_integers (V := V) hgInt hfInt
  have hLeftCommon :
      integerMul (integerMul a e) (integerMul d h) =
        integerMul (integerMul a d) (integerMul e h) := by
    calc
      integerMul (integerMul a e) (integerMul d h)
          = integerMul (integerMul (integerMul a e) d) h := by
              rw [integerMul_assoc (V := V) haeInt hdInt hhInt]
      _ = integerMul (integerMul (integerMul a d) e) h := by
            congr 1
            calc
              integerMul (integerMul a e) d
                  = integerMul a (integerMul e d) := by
                      rw [integerMul_assoc (V := V) haInt heInt hdInt]
              _ = integerMul a (integerMul d e) := by
                    rw [integerMul_comm (V := V) heInt hdInt]
              _ = integerMul (integerMul a d) e := by
                    rw [← integerMul_assoc (V := V) haInt hdInt heInt]
      _ = integerMul (integerMul a d) (integerMul e h) := by
            rw [integerMul_assoc (V := V) hadInt heInt hhInt]
  have hRightCommon :
      integerMul (integerMul c g) (integerMul b f) =
        integerMul (integerMul c b) (integerMul g f) := by
    calc
      integerMul (integerMul c g) (integerMul b f)
          = integerMul (integerMul (integerMul c g) b) f := by
              rw [integerMul_assoc (V := V) hcgInt hbInt hfInt]
      _ = integerMul (integerMul (integerMul c b) g) f := by
            congr 1
            calc
              integerMul (integerMul c g) b
                  = integerMul c (integerMul g b) := by
                      rw [integerMul_assoc (V := V) hcInt hgInt hbInt]
              _ = integerMul c (integerMul b g) := by
                    rw [integerMul_comm (V := V) hgInt hbInt]
              _ = integerMul (integerMul c b) g := by
                    rw [← integerMul_assoc (V := V) hcInt hbInt hgInt]
      _ = integerMul (integerMul c b) (integerMul g f) := by
            rw [integerMul_assoc (V := V) hcbInt hgInt hfInt]
  have hScaled₁ :
      integerMul (integerMul a d) (integerMul e h) =
        integerMul (integerMul c b) (integerMul e h) := by
    exact congrArg (fun t ↦ integerMul t (integerMul e h)) hppCross
  have hScaled₂ :
      integerMul (integerMul c b) (integerMul e h) =
        integerMul (integerMul c b) (integerMul g f) := by
    exact congrArg (fun t ↦ integerMul (integerMul c b) t) hqqCross
  have hCross :
      integerMul (integerMul a e) (integerMul d h) =
        integerMul (integerMul c g) (integerMul b f) := by
    exact hLeftCommon.trans (hScaled₁.trans (hScaled₂.trans hRightCommon.symm))
  simpa [rationalMulRep] using (kpair_mem_rationalRel_iff (V := V)
    (integerMul_mem_integers (V := V) haInt heInt)
    (integerMul_mem_integers (V := V) hcInt hgInt)
    hbfInt
    hdhInt
    (integerMul_ne_zero_of_ne_zero (V := V) hbInt hfInt hb0 hf0)
    (integerMul_ne_zero_of_ne_zero (V := V) hdInt hhInt hd0 hh0)).2 hCross

noncomputable def rationals : V :=
  quotientSet rationalRel rationalRep

noncomputable def rationalMkInt (z n : V) : V :=
  eqClass rationalRel rationalRep ⟨z, n⟩ₖ

instance rationalMkInt.definable : ℒₛₑₜ-function₂[V] rationalMkInt := by
  change ℒₛₑₜ-function₂[V] (fun z n ↦ eqClass (rationalRel : V) (rationalRep : V) ⟨z, n⟩ₖ)
  definability

noncomputable def rationalMk (z n : V) : V :=
  rationalMkInt z n

instance rationalMk.definable : ℒₛₑₜ-function₂[V] rationalMk := by
  simpa [rationalMk] using (show ℒₛₑₜ-function₂[V] rationalMkInt from inferInstance)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalMkInt_mem_rationals {z n : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalMkInt z n ∈ (rationals : V) := by
  apply eqClass_mem_quotientSet
  exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hzInt, hnInt, hn0⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalMk_mem_rationals {z n : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalMk z n ∈ (rationals : V) := by
  simpa [rationalMk] using rationalMkInt_mem_rationals (V := V) hzInt hnInt hn0

lemma rationalMkInt_eq_iff {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hm0 : m ≠ integerOfNat (0 : V)) (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalMkInt z m = rationalMkInt w n ↔
      integerMul z n = integerMul w m := by
  have hEqv := rationalRel_isEquivalenceOn (V := V)
  have hzm : ⟨z, m⟩ₖ ∈ (rationalRep : V) := by
    exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hzInt, hmInt, hm0⟩
  have hwn : ⟨w, n⟩ₖ ∈ (rationalRep : V) := by
    exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hwInt, hnInt, hn0⟩
  constructor
  · intro hEq
    have hRel :=
      (IsEquivalenceOn.eqClass_eq_iff (R := rationalRel) (X := rationalRep) hEqv hzm hwn).1 hEq
    simpa [ratNum, ratDen] using (mem_sep_iff.mp hRel).2
  · intro hCross
    exact (IsEquivalenceOn.eqClass_eq_iff (R := rationalRel) (X := rationalRep) hEqv hzm hwn).2 <|
      mem_sep_iff.mpr ⟨by
        simpa [mem_prod_iff] using And.intro hzm hwn, by
        simpa [ratNum, ratDen] using hCross⟩

lemma rationalMk_eq_iff {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hm0 : m ≠ integerOfNat (0 : V)) (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalMk z m = rationalMk w n ↔
      integerMul z n = integerMul w m := by
  simpa [rationalMk] using rationalMkInt_eq_iff (V := V) hzInt hwInt hmInt hnInt hm0 hn0

noncomputable def rationalOfNat (n : V) : V :=
  rationalMk (integerOfNat n) (integerOfNat (1 : V))

lemma rationalOfNat_mem_rationals {n : V} (hnω : n ∈ (ω : V)) :
    rationalOfNat n ∈ (rationals : V) := by
  apply rationalMk_mem_rationals (V := V)
  · exact integerOfNat_mem_integers (V := V) hnω
  · exact integerOfNat_mem_integers (V := V) one_mem_ω
  · exact integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero

lemma rationalOfNat_eq_iff {m n : V} (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    rationalOfNat m = rationalOfNat n ↔ m = n := by
  constructor
  · intro hEq
    have hmInt : integerOfNat m ∈ (integers : V) :=
      integerOfNat_mem_integers (V := V) hmω
    have hnInt : integerOfNat n ∈ (integers : V) :=
      integerOfNat_mem_integers (V := V) hnω
    have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
      integerOfNat_mem_integers (V := V) one_mem_ω
    have h10 : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
      integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
    have hCross :
        integerMul (integerOfNat m) (integerOfNat (1 : V)) =
          integerMul (integerOfNat n) (integerOfNat (1 : V)) := by
      exact (rationalMk_eq_iff (V := V) hmInt hnInt h1Int h1Int h10 h10).1 hEq
    have hIntEq : integerOfNat m = integerOfNat n := by
      simpa [integerMul_one_right (V := V) hmInt,
        integerMul_one_right (V := V) hnInt] using hCross
    exact (integerOfNat_eq_iff (V := V) hmω hnω).1 hIntEq
  · intro hmn
    simp [rationalOfNat, hmn]

lemma rationals_cardEQ_omega :
    (rationals : V) ≋ (ω : V) := by
  let Q : V → V := fun p ↦ eqClass rationalRel rationalRep p
  have hQdef : ℒₛₑₜ-function₁[V] Q := by
    change ℒₛₑₜ-function₁[V] (fun p ↦ eqClass (rationalRel : V) (rationalRep : V) p)
    definability
  have hQmem : ∀ p ∈ (rationalRep : V), Q p ∈ (rationals : V) := by
    intro p hp
    exact eqClass_mem_quotientSet hp
  rcases graph_exists_mem_function_of_definableFunction
      (rationalRep : V) (rationals : V) Q hQdef hQmem with
    ⟨q, hqFun, hqGraph⟩
  have hqRange : range q = (rationals : V) := by
    apply subset_antisymm
    · intro A hA
      rcases mem_range_iff.mp hA with ⟨p, hpA⟩
      have hpRep : p ∈ (rationalRep : V) := (mem_of_mem_functions hqFun hpA).1
      have hAeq : A = Q p := (hqGraph p hpRep A).1 hpA
      rw [hAeq]
      exact hQmem p hpRep
    · intro A hA
      rcases exists_eqClass_of_mem_quotientSet hA with ⟨p, hpRep, hAeq⟩
      refine mem_range_iff.mpr ⟨p, ?_⟩
      exact (hqGraph p hpRep A).2 (by simpa [Q] using hAeq)
  have hRepSub : (rationalRep : V) ⊆ (integers : V) ×ˢ (integers : V) := by
    intro p hp
    rcases mem_rationalRep_iff.mp hp with ⟨z, hzInt, n, hnInt, _hn0, rfl⟩
    exact mem_prod_iff.mpr ⟨z, hzInt, n, hnInt, rfl⟩
  have hIntProd :
      ((integers : V) ×ˢ (integers : V)) ≋ ((ω : V) ×ˢ (ω : V)) :=
    CardEQ.prod (V := V) (integers_cardEQ_omega (V := V)) (integers_cardEQ_omega (V := V))
  have hωprod : ((ω : V) ×ˢ (ω : V)) ≋ (ω : V) :=
    prod_cardEQ_self_of_isCardinal_of_ω_subset (V := V)
      (isCardinal_ω (V := V)) (fun x hx ↦ hx)
  have hRepLeω : (rationalRep : V) ≤# (ω : V) :=
    (cardLE_of_subset hRepSub).trans (hIntProd.le.trans hωprod.le)
  have hUpper : (rationals : V) ≤# (ω : V) := by
    have hRangeLeω : range q ≤# (ω : V) :=
      range_cardLE_omega_of_mem_function_of_cardLE_omega (V := V) hRepLeω hqFun
    simpa [hqRange] using hRangeLeω
  let N : V → V := fun n ↦ rationalOfNat n
  have hNdef : ℒₛₑₜ-function₁[V] N := by
    change ℒₛₑₜ-function₁[V]
      (fun n ↦ rationalMk (integerOfNat n) (integerOfNat (1 : V)))
    definability
  have hNmem : ∀ n ∈ (ω : V), N n ∈ (rationals : V) := by
    intro n hnω
    exact rationalOfNat_mem_rationals (V := V) hnω
  rcases graph_exists_mem_function_of_definableFunction
      (ω : V) (rationals : V) N hNdef hNmem with
    ⟨n, hnFun, hnGraph⟩
  have hnInj : Injective n := by
    intro m₁ m₂ z hm₁ hm₂
    have hm₁ω : m₁ ∈ (ω : V) := (mem_of_mem_functions hnFun hm₁).1
    have hm₂ω : m₂ ∈ (ω : V) := (mem_of_mem_functions hnFun hm₂).1
    have hz₁ : z = N m₁ := (hnGraph m₁ hm₁ω z).1 hm₁
    have hz₂ : z = N m₂ := (hnGraph m₂ hm₂ω z).1 hm₂
    have hRatEq : rationalOfNat m₁ = rationalOfNat m₂ := by
      simpa [N] using hz₁.symm.trans hz₂
    exact (rationalOfNat_eq_iff (V := V) hm₁ω hm₂ω).1 hRatEq
  exact ⟨hUpper, ⟨n, hnFun, hnInj⟩⟩

noncomputable def rationalAdd (x y : V) : V :=
  quotientLift₂ rationalRel rationalRep rationalAddRep x y

instance rationalAdd.definable : ℒₛₑₜ-function₂[V] rationalAdd := by
  have hBody : ℒₛₑₜ-relation₄[V] (fun w z x y ↦
      w ∈ z ↔ w ∈ (rationalRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨rationalAddRep p q, w⟩ₖ ∈ (rationalRel : V)) := by
    definability
  have hRdef : ℒₛₑₜ-relation₃[V] (fun z x y ↦
      ∀ w : V, w ∈ z ↔ w ∈ rationalRep ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨rationalAddRep p q, w⟩ₖ ∈ rationalRel) :=
    Language.Definable.all hBody
  have hEq : (fun z x y ↦ z = rationalAdd x y) =
      (fun z x y ↦
        ∀ w : V, w ∈ (z : V) ↔ w ∈ (rationalRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨rationalAddRep p q, w⟩ₖ ∈ (rationalRel : V)) := by
    funext z x y
    exact propext (by simp [rationalAdd, mem_ext_iff, mem_quotientLift₂_iff])
  show ℒₛₑₜ-relation₃[V] (fun z x y ↦ z = rationalAdd x y)
  exact hEq ▸ hRdef

lemma rationalAdd_mem_rationals {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalAdd x y ∈ (rationals : V) := by
  exact (rationalRel_isEquivalenceOn (V := V)).quotientLift₂_mem_quotientSet
    (rationalRel_isEquivalenceOn (V := V))
    (rationalRel_isEquivalenceOn (V := V))
    (fun p hp q hq ↦ rationalAddRep_mem_rationalRep (V := V) hp hq)
    (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
      rationalAddRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
    hx hy

lemma rationalAdd_eq {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hm0 : m ≠ integerOfNat (0 : V)) (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalAdd (rationalMk z m) (rationalMk w n) =
      rationalMk (integerAdd (integerMul z n) (integerMul w m)) (integerMul m n) := by
  have hzm : ⟨z, m⟩ₖ ∈ (rationalRep : V) := by
    exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hzInt, hmInt, hm0⟩
  have hwn : ⟨w, n⟩ₖ ∈ (rationalRep : V) := by
    exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hwInt, hnInt, hn0⟩
  simpa [rationalAdd, rationalMk, rationalMkInt, rationalAddRep_kpair] using
    (rationalRel_isEquivalenceOn (V := V)).quotientLift₂_eq_eqClass
      (rationalRel_isEquivalenceOn (V := V))
      (rationalRel_isEquivalenceOn (V := V))
      (fun p hp q hq ↦ rationalAddRep_mem_rationalRep (V := V) hp hq)
      (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
        rationalAddRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
      hzm hwn

noncomputable def rationalMul (x y : V) : V :=
  quotientLift₂ rationalRel rationalRep rationalMulRep x y

instance rationalMul.definable : ℒₛₑₜ-function₂[V] rationalMul := by
  have hBody : ℒₛₑₜ-relation₄[V] (fun w z x y ↦
      w ∈ z ↔ w ∈ (rationalRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨rationalMulRep p q, w⟩ₖ ∈ (rationalRel : V)) := by
    definability
  have hRdef : ℒₛₑₜ-relation₃[V] (fun z x y ↦
      ∀ w : V, w ∈ z ↔ w ∈ rationalRep ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨rationalMulRep p q, w⟩ₖ ∈ rationalRel) :=
    Language.Definable.all hBody
  have hEq : (fun z x y ↦ z = rationalMul x y) =
      (fun z x y ↦
        ∀ w : V, w ∈ (z : V) ↔ w ∈ (rationalRep : V) ∧ ∃ p ∈ x, ∃ q ∈ y, ⟨rationalMulRep p q, w⟩ₖ ∈ (rationalRel : V)) := by
    funext z x y
    exact propext (by simp [rationalMul, mem_ext_iff, mem_quotientLift₂_iff])
  show ℒₛₑₜ-relation₃[V] (fun z x y ↦ z = rationalMul x y)
  exact hEq ▸ hRdef

lemma rationalMul_mem_rationals {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMul x y ∈ (rationals : V) := by
  exact (rationalRel_isEquivalenceOn (V := V)).quotientLift₂_mem_quotientSet
    (rationalRel_isEquivalenceOn (V := V))
    (rationalRel_isEquivalenceOn (V := V))
    (fun p hp q hq ↦ rationalMulRep_mem_rationalRep (V := V) hp hq)
    (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
      rationalMulRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
    hx hy

lemma rationalMul_eq {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hm0 : m ≠ integerOfNat (0 : V)) (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalMul (rationalMk z m) (rationalMk w n) =
      rationalMk (integerMul z w) (integerMul m n) := by
  have hzm : ⟨z, m⟩ₖ ∈ (rationalRep : V) := by
    exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hzInt, hmInt, hm0⟩
  have hwn : ⟨w, n⟩ₖ ∈ (rationalRep : V) := by
    exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hwInt, hnInt, hn0⟩
  simpa [rationalMul, rationalMk, rationalMkInt, rationalMulRep_kpair] using
    (rationalRel_isEquivalenceOn (V := V)).quotientLift₂_eq_eqClass
      (rationalRel_isEquivalenceOn (V := V))
      (rationalRel_isEquivalenceOn (V := V))
      (fun p hp q hq ↦ rationalMulRep_mem_rationalRep (V := V) hp hq)
      (fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hpp hqq ↦
        rationalMulRep_compat (V := V) hp₁ hp₂ hq₁ hq₂ hpp hqq)
      hzm hwn

omit [V ⊧ₘ* 𝗭𝗙] in
lemma exists_rationalMk_of_mem_rationals {x : V} (hx : x ∈ (rationals : V)) :
    ∃ z ∈ (integers : V), ∃ n ∈ (integers : V), n ≠ integerOfNat (0 : V) ∧ x = rationalMk z n := by
  rcases exists_eqClass_of_mem_quotientSet hx with ⟨p, hp, rfl⟩
  rcases mem_rationalRep_iff.mp hp with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  exact ⟨z, hzInt, n, hnInt, hn0, rfl⟩

lemma rationalMk_neg_den_eq {z n : V}
    (hzInt : z ∈ (integers : V)) (hnω : n ∈ (ω : V)) (hn0 : n ≠ (0 : V)) :
    rationalMk z (integerMk 0 n) = rationalMk (integerNeg z) (integerOfNat n) := by
  have hnInt : integerOfNat n ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) hnω
  have hnegzInt : integerNeg z ∈ (integers : V) :=
    integerNeg_mem_integers (V := V) hzInt
  have hnegDenInt : integerMk 0 n ∈ (integers : V) :=
    integerMk_mem_integers (V := V) zero_mem_ω hnω
  have hnInt0 : integerOfNat n ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) hnω hn0
  have hnegDen0 : integerMk 0 n ≠ integerOfNat (0 : V) := by
    intro hZero
    apply hnInt0
    calc
      integerOfNat n = integerNeg (integerMk 0 n) := by
            symm
            simpa [integerOfNat] using (integerNeg_eq (V := V) zero_mem_ω hnω)
      _ = integerNeg (integerOfNat (0 : V)) := by rw [hZero]
      _ = integerOfNat (0 : V) := integerNeg_zero (V := V)
  apply (rationalMk_eq_iff (V := V) hzInt hnegzInt hnegDenInt hnInt hnegDen0 hnInt0).2
  calc
    integerMul z (integerOfNat n)
        = integerMul z (integerNeg (integerNeg (integerOfNat n))) := by
            rw [integerNeg_neg (V := V) hnInt]
    _ = integerMul (integerNeg z) (integerNeg (integerOfNat n)) := by
          symm
          rw [integerNeg_neg (V := V) hnInt]
          exact integerMul_neg_neg (V := V) hzInt hnInt
    _ = integerMul (integerNeg z) (integerMk 0 n) := by
          rw [show integerNeg (integerOfNat n) = integerMk 0 n by
            simpa [integerOfNat] using (integerNeg_eq (V := V) hnω zero_mem_ω)]

lemma exists_rationalMk_of_mem_rationals_pos_den {x : V} (hx : x ∈ (rationals : V)) :
    ∃ z ∈ (integers : V), ∃ n ∈ (integers : V),
      integerLE (integerOfNat 1) n ∧ x = rationalMk z n := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, d, hdInt, hd0, rfl⟩
  rcases exists_integerOfNat_or_integerMk_zero_of_mem_integers_of_ne_zero
      (V := V) hdInt hd0 with ⟨n, hnω, hn0, hdEq | hdEq⟩
  · refine ⟨z, hzInt, integerOfNat n, integerOfNat_mem_integers (V := V) hnω, ?_, ?_⟩
    · exact (integerOfNat_le_iff (V := V) one_mem_ω hnω).2 <|
        one_subset_of_ne_zero_mem_ω (V := V) hnω hn0
    · simp [hdEq]
  · refine ⟨integerNeg z, integerNeg_mem_integers (V := V) hzInt,
      integerOfNat n, integerOfNat_mem_integers (V := V) hnω, ?_, ?_⟩
    · exact (integerOfNat_le_iff (V := V) one_mem_ω hnω).2 <|
        one_subset_of_ne_zero_mem_ω (V := V) hnω hn0
    · rw [hdEq]
      exact rationalMk_neg_den_eq (V := V) hzInt hnω hn0

instance mem_rationals.definable : ℒₛₑₜ-predicate[V] (fun x ↦ x ∈ (rationals : V)) := by
  let P : V → Prop := fun x ↦
    ∃ z ∈ (integers : V), ∃ n ∈ (integers : V), n ≠ integerOfNat (0 : V) ∧ x = rationalMk z n
  have hEq : (fun x ↦ x ∈ (rationals : V)) = P := by
    funext x
    apply propext
    constructor
    · intro hx
      rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, hEqx⟩
      exact ⟨z, hzInt, n, hnInt, hn0, hEqx⟩
    · rintro ⟨z, hzInt, n, hnInt, hn0, hEqx⟩
      rw [hEqx]
      exact rationalMk_mem_rationals (V := V) hzInt hnInt hn0
  rw [hEq]
  change ℒₛₑₜ-predicate[V] P
  definability

lemma rationalMk_eq_zero_iff {z n : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalMk z n = rationalOfNat (0 : V) ↔ z = integerOfNat (0 : V) := by
  have h0Int : integerOfNat (0 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) zero_mem_ω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  constructor
  · intro h
    have hCross :=
      (rationalMk_eq_iff (V := V) hzInt h0Int hnInt h1Int hn0 h1ne).1 <| by
        simpa [rationalOfNat] using h
    calc
      z = integerMul z (integerOfNat (1 : V)) := by
            symm
            exact integerMul_one_right (V := V) hzInt
      _ = integerMul (integerOfNat (0 : V)) n := hCross
      _ = integerOfNat (0 : V) := integerMul_zero_left (V := V) hnInt
  · intro hz0
    apply (rationalMk_eq_iff (V := V) hzInt h0Int hnInt h1Int hn0 h1ne).2
    rw [hz0, integerMul_zero_left (V := V) h1Int, integerMul_zero_left (V := V) hnInt]

noncomputable def rationalNegRep (p : V) : V :=
  ⟨integerNeg (ratNum p : V), ratDen (p : V)⟩ₖ

instance rationalNegRep.definable : ℒₛₑₜ-function₁[V] rationalNegRep := by
  change ℒₛₑₜ-function₁[V] (fun p ↦ ⟨integerNeg (ratNum p : V), ratDen (p : V)⟩ₖ)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma rationalNegRep_kpair (z n : V) :
    rationalNegRep ⟨z, n⟩ₖ = ⟨integerNeg z, n⟩ₖ := by
  simp [rationalNegRep]

lemma rationalNegRep_mem_rationalRep {p : V} (hp : p ∈ (rationalRep : V)) :
    rationalNegRep p ∈ (rationalRep : V) := by
  rcases mem_rationalRep_iff.mp hp with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  simpa [rationalNegRep] using (kpair_mem_rationalRep_iff (V := V)).2
    ⟨integerNeg_mem_integers (V := V) hzInt, hnInt, hn0⟩

lemma rationalNegRep_compat {p q : V}
    (hp : p ∈ (rationalRep : V)) (hq : q ∈ (rationalRep : V))
    (hpq : ⟨p, q⟩ₖ ∈ (rationalRel : V)) :
    ⟨rationalNegRep p, rationalNegRep q⟩ₖ ∈ (rationalRel : V) := by
  rcases mem_rationalRep_iff.mp hp with ⟨a, haInt, b, hbInt, hb0, rfl⟩
  rcases mem_rationalRep_iff.mp hq with ⟨c, hcInt, d, hdInt, hd0, rfl⟩
  have hCross :=
    (kpair_mem_rationalRel_iff (V := V) haInt hcInt hbInt hdInt hb0 hd0).1 hpq
  have hNegCross : integerMul (integerNeg a) d = integerMul (integerNeg c) b := by
    calc
      integerMul (integerNeg a) d = integerNeg (integerMul a d) := by
        rw [integerMul_neg_left (V := V) haInt hdInt]
      _ = integerNeg (integerMul c b) := by rw [hCross]
      _ = integerMul (integerNeg c) b := by
        rw [integerMul_neg_left (V := V) hcInt hbInt]
  simpa [rationalNegRep] using (kpair_mem_rationalRel_iff (V := V)
    (integerNeg_mem_integers (V := V) haInt)
    (integerNeg_mem_integers (V := V) hcInt)
    hbInt
    hdInt
    hb0
    hd0).2 hNegCross

noncomputable def rationalNeg (x : V) : V :=
  quotientLift rationalRel rationalRep rationalNegRep x

instance rationalNeg.definable : ℒₛₑₜ-function₁[V] rationalNeg := by
  have hBody : ℒₛₑₜ-relation₃[V] (fun w z x ↦
      w ∈ z ↔ w ∈ (rationalRep : V) ∧ ∃ p ∈ x, ⟨rationalNegRep p, w⟩ₖ ∈ (rationalRel : V)) := by
    definability
  have hRdef : ℒₛₑₜ-relation[V] (fun z x ↦
      ∀ w : V, w ∈ z ↔ w ∈ rationalRep ∧ ∃ p ∈ x, ⟨rationalNegRep p, w⟩ₖ ∈ rationalRel) :=
    Language.Definable.all hBody
  have hEq : (fun z x ↦ z = rationalNeg x) =
      (fun z x ↦
        ∀ w : V, w ∈ (z : V) ↔ w ∈ (rationalRep : V) ∧ ∃ p ∈ x, ⟨rationalNegRep p, w⟩ₖ ∈ (rationalRel : V)) := by
    funext z x
    exact propext (by simp [rationalNeg, mem_ext_iff, mem_quotientLift_iff])
  show ℒₛₑₜ-relation[V] (fun z x ↦ z = rationalNeg x)
  exact hEq ▸ hRdef

lemma rationalNeg_mem_rationals {x : V} (hx : x ∈ (rationals : V)) :
    rationalNeg x ∈ (rationals : V) := by
  exact (rationalRel_isEquivalenceOn (V := V)).quotientLift_mem_quotientSet
    (rationalRel_isEquivalenceOn (V := V))
    (fun p hp ↦ rationalNegRep_mem_rationalRep (V := V) hp)
    (fun p₁ hp₁ p₂ hp₂ hpq ↦ rationalNegRep_compat (V := V) hp₁ hp₂ hpq)
    hx

lemma rationalNeg_eq {z n : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalNeg (rationalMk z n) = rationalMk (integerNeg z) n := by
  have hzn : ⟨z, n⟩ₖ ∈ (rationalRep : V) := by
    exact (kpair_mem_rationalRep_iff (V := V)).2 ⟨hzInt, hnInt, hn0⟩
  simpa [rationalNeg, rationalMk, rationalMkInt, rationalNegRep_kpair] using
    (rationalRel_isEquivalenceOn (V := V)).quotientLift_eq_eqClass
      (rationalRel_isEquivalenceOn (V := V))
      (fun p hp ↦ rationalNegRep_mem_rationalRep (V := V) hp)
      (fun p₁ hp₁ p₂ hp₂ hpq ↦ rationalNegRep_compat (V := V) hp₁ hp₂ hpq)
      hzn

lemma rationalNeg_neg {x : V} (hx : x ∈ (rationals : V)) :
    rationalNeg (rationalNeg x) = x := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  rw [rationalNeg_eq (V := V) hzInt hnInt hn0]
  rw [rationalNeg_eq (V := V) (integerNeg_mem_integers (V := V) hzInt) hnInt hn0]
  rw [integerNeg_neg (V := V) hzInt]

lemma rationalNeg_add {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalNeg (rationalAdd x y) = rationalAdd (rationalNeg x) (rationalNeg y) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
  rw [rationalAdd_eq (V := V) hzInt hwInt hmInt hnInt hm0 hn0]
  rw [rationalNeg_eq (V := V)
    (integerAdd_mem_integers (V := V)
      (integerMul_mem_integers (V := V) hzInt hnInt)
      (integerMul_mem_integers (V := V) hwInt hmInt))
    (integerMul_mem_integers (V := V) hmInt hnInt)
    (integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0)]
  rw [rationalNeg_eq (V := V) hzInt hmInt hm0]
  rw [rationalNeg_eq (V := V) hwInt hnInt hn0]
  rw [rationalAdd_eq (V := V)
    (integerNeg_mem_integers (V := V) hzInt)
    (integerNeg_mem_integers (V := V) hwInt)
    hmInt hnInt hm0 hn0]
  congr 1
  calc
    integerNeg (integerAdd (integerMul z n) (integerMul w m))
        = integerAdd (integerNeg (integerMul z n)) (integerNeg (integerMul w m)) := by
            exact integerNeg_add (V := V)
              (integerMul_mem_integers (V := V) hzInt hnInt)
              (integerMul_mem_integers (V := V) hwInt hmInt)
    _ = integerAdd (integerMul (integerNeg z) n) (integerNeg (integerMul w m)) := by
          rw [← integerMul_neg_left (V := V) hzInt hnInt]
    _ = integerAdd (integerMul (integerNeg z) n) (integerMul (integerNeg w) m) := by
          rw [← integerMul_neg_left (V := V) hwInt hmInt]

lemma rationalAdd_comm {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalAdd x y = rationalAdd y x := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
  rw [rationalAdd_eq (V := V) hzInt hwInt hmInt hnInt hm0 hn0]
  rw [rationalAdd_eq (V := V) hwInt hzInt hnInt hmInt hn0 hm0]
  rw [integerAdd_comm (V := V)
    (integerMul_mem_integers (V := V) hwInt hmInt)
    (integerMul_mem_integers (V := V) hzInt hnInt)]
  rw [integerMul_comm (V := V) hnInt hmInt]

lemma rationalMul_comm {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMul x y = rationalMul y x := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
  rw [rationalMul_eq (V := V) hzInt hwInt hmInt hnInt hm0 hn0]
  rw [rationalMul_eq (V := V) hwInt hzInt hnInt hmInt hn0 hm0]
  rw [integerMul_comm (V := V) hzInt hwInt]
  rw [integerMul_comm (V := V) hmInt hnInt]

lemma rationalAdd_zero_right {x : V} (hx : x ∈ (rationals : V)) :
    rationalAdd x (rationalOfNat (0 : V)) = x := by
  have h0Int : integerOfNat (0 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) zero_mem_ω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  simpa [rationalOfNat,
    integerMul_one_right (V := V) hzInt,
    integerMul_zero_left (V := V) hnInt,
    integerAdd_zero_right (V := V) hzInt,
    integerMul_one_right (V := V) hnInt] using
      (rationalAdd_eq (V := V) hzInt h0Int hnInt h1Int hn0 h1ne)

lemma rationalAdd_zero_left {x : V} (hx : x ∈ (rationals : V)) :
    rationalAdd (rationalOfNat (0 : V)) x = x := by
  rw [rationalAdd_comm (V := V) (rationalOfNat_mem_rationals (V := V) zero_mem_ω) hx]
  exact rationalAdd_zero_right (V := V) hx

lemma rationalMul_zero_right {x : V} (hx : x ∈ (rationals : V)) :
    rationalMul x (rationalOfNat (0 : V)) = rationalOfNat (0 : V) := by
  have h0Int : integerOfNat (0 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) zero_mem_ω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  change rationalMul (rationalMk z n) (rationalMk (integerOfNat (0 : V)) (integerOfNat (1 : V))) =
    rationalOfNat (0 : V)
  rw [rationalMul_eq (V := V) hzInt h0Int hnInt h1Int hn0 h1ne]
  rw [integerMul_zero_right (V := V) hzInt, integerMul_one_right (V := V) hnInt]
  exact (rationalMk_eq_zero_iff (V := V) h0Int hnInt hn0).2 rfl

lemma rationalMul_zero_left {x : V} (hx : x ∈ (rationals : V)) :
    rationalMul (rationalOfNat (0 : V)) x = rationalOfNat (0 : V) := by
  rw [rationalMul_comm (V := V) (rationalOfNat_mem_rationals (V := V) zero_mem_ω) hx]
  exact rationalMul_zero_right (V := V) hx

lemma rationalMul_one_right {x : V} (hx : x ∈ (rationals : V)) :
    rationalMul x (rationalOfNat (1 : V)) = x := by
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  simpa [rationalOfNat,
    integerMul_one_right (V := V) hzInt,
    integerMul_one_right (V := V) hnInt] using
      (rationalMul_eq (V := V) hzInt h1Int hnInt h1Int hn0 h1ne)

lemma rationalMul_one_left {x : V} (hx : x ∈ (rationals : V)) :
    rationalMul (rationalOfNat (1 : V)) x = x := by
  rw [rationalMul_comm (V := V) (rationalOfNat_mem_rationals (V := V) one_mem_ω) hx]
  exact rationalMul_one_right (V := V) hx

lemma rationalAdd_right_neg {x : V} (hx : x ∈ (rationals : V)) :
    rationalAdd x (rationalNeg x) = rationalOfNat (0 : V) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  rw [rationalNeg_eq (V := V) hzInt hnInt hn0]
  rw [rationalAdd_eq (V := V)
    hzInt
    (integerNeg_mem_integers (V := V) hzInt)
    hnInt hnInt hn0 hn0]
  have hznInt : integerMul z n ∈ (integers : V) := integerMul_mem_integers (V := V) hzInt hnInt
  rw [integerMul_neg_left (V := V) hzInt hnInt]
  rw [integerAdd_right_neg (V := V) hznInt]
  exact (rationalMk_eq_zero_iff (V := V)
    (integerOfNat_mem_integers (V := V) zero_mem_ω)
    (integerMul_mem_integers (V := V) hnInt hnInt)
    (integerMul_ne_zero_of_ne_zero (V := V) hnInt hnInt hn0 hn0)).2 rfl

lemma rationalAdd_left_neg {x : V} (hx : x ∈ (rationals : V)) :
    rationalAdd (rationalNeg x) x = rationalOfNat (0 : V) := by
  rw [rationalAdd_comm (V := V) (rationalNeg_mem_rationals (V := V) hx) hx]
  exact rationalAdd_right_neg (V := V) hx

lemma exists_rationalAdd_inverse {x : V} (hx : x ∈ (rationals : V)) :
    ∃ y ∈ (rationals : V), rationalAdd x y = rationalOfNat (0 : V) := by
  exact ⟨rationalNeg x, rationalNeg_mem_rationals (V := V) hx, rationalAdd_right_neg (V := V) hx⟩

lemma rationalMk_scale {z n k : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V)) (hkInt : k ∈ (integers : V))
    (hn0 : n ≠ integerOfNat (0 : V)) (hk0 : k ≠ integerOfNat (0 : V)) :
    rationalMk z n = rationalMk (integerMul z k) (integerMul n k) := by
  apply (rationalMk_eq_iff (V := V)
    hzInt
    (integerMul_mem_integers (V := V) hzInt hkInt)
    hnInt
    (integerMul_mem_integers (V := V) hnInt hkInt)
    hn0
    (integerMul_ne_zero_of_ne_zero (V := V) hnInt hkInt hn0 hk0)).2
  calc
    integerMul z (integerMul n k)
        = integerMul (integerMul z n) k := by
            rw [← integerMul_assoc (V := V) hzInt hnInt hkInt]
    _ = integerMul z (integerMul n k) := by
          rw [integerMul_assoc (V := V) hzInt hnInt hkInt]
    _ = integerMul z (integerMul k n) := by
          rw [integerMul_comm (V := V) hnInt hkInt]
    _ = integerMul (integerMul z k) n := by
          rw [← integerMul_assoc (V := V) hzInt hkInt hnInt]

lemma rationalAdd_eq_same_den {u v d : V}
    (huInt : u ∈ (integers : V)) (hvInt : v ∈ (integers : V))
    (hdInt : d ∈ (integers : V)) (hd0 : d ≠ integerOfNat (0 : V)) :
    rationalAdd (rationalMk u d) (rationalMk v d) = rationalMk (integerAdd u v) d := by
  rw [rationalAdd_eq (V := V) huInt hvInt hdInt hdInt hd0 hd0]
  symm
  apply (rationalMk_eq_iff (V := V)
    (integerAdd_mem_integers (V := V) huInt hvInt)
    (integerAdd_mem_integers (V := V)
      (integerMul_mem_integers (V := V) huInt hdInt)
      (integerMul_mem_integers (V := V) hvInt hdInt))
    hdInt
    (integerMul_mem_integers (V := V) hdInt hdInt)
    hd0
    (integerMul_ne_zero_of_ne_zero (V := V) hdInt hdInt hd0 hd0)).2
  calc
    integerMul (integerAdd u v) (integerMul d d)
        =
      integerAdd
        (integerMul u (integerMul d d))
        (integerMul v (integerMul d d)) := by
          exact integerMul_distrib_right (V := V) huInt hvInt
            (integerMul_mem_integers (V := V) hdInt hdInt)
    _ =
      integerAdd
        (integerMul (integerMul u d) d)
        (integerMul (integerMul v d) d) := by
          rw [← integerMul_assoc (V := V) huInt hdInt hdInt]
          rw [← integerMul_assoc (V := V) hvInt hdInt hdInt]
    _ = integerMul
          (integerAdd (integerMul u d) (integerMul v d))
          d := by
            symm
            exact integerMul_distrib_right (V := V)
              (integerMul_mem_integers (V := V) huInt hdInt)
              (integerMul_mem_integers (V := V) hvInt hdInt)
              hdInt

lemma rationalMul_distrib_right {x y z : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) (hz : z ∈ (rationals : V)) :
    rationalMul (rationalAdd x y) z = rationalAdd (rationalMul x z) (rationalMul y z) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨a, haInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨b, hbInt, n, hnInt, hn0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hz with ⟨c, hcInt, l, hlInt, hl0, rfl⟩
  have hAddNumInt : integerAdd (integerMul a n) (integerMul b m) ∈ (integers : V) :=
    integerAdd_mem_integers (V := V)
      (integerMul_mem_integers (V := V) haInt hnInt)
      (integerMul_mem_integers (V := V) hbInt hmInt)
  have hmnInt : integerMul m n ∈ (integers : V) := integerMul_mem_integers (V := V) hmInt hnInt
  have hmn0 : integerMul m n ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0
  have hacInt : integerMul a c ∈ (integers : V) := integerMul_mem_integers (V := V) haInt hcInt
  have hbcInt : integerMul b c ∈ (integers : V) := integerMul_mem_integers (V := V) hbInt hcInt
  have hmlInt : integerMul m l ∈ (integers : V) := integerMul_mem_integers (V := V) hmInt hlInt
  have hnlInt : integerMul n l ∈ (integers : V) := integerMul_mem_integers (V := V) hnInt hlInt
  have hml0 : integerMul m l ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hmInt hlInt hm0 hl0
  have hnl0 : integerMul n l ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hnInt hlInt hn0 hl0
  have hCommonDenInt : integerMul m (integerMul n l) ∈ (integers : V) :=
    integerMul_mem_integers (V := V) hmInt hnlInt
  have hCommonDen0 : integerMul m (integerMul n l) ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hmInt hnlInt hm0 hnl0
  rw [rationalAdd_eq (V := V) haInt hbInt hmInt hnInt hm0 hn0]
  rw [rationalMul_eq (V := V) hAddNumInt hcInt hmnInt hlInt hmn0 hl0]
  rw [rationalMul_eq (V := V) haInt hcInt hmInt hlInt hm0 hl0]
  rw [rationalMul_eq (V := V) hbInt hcInt hnInt hlInt hn0 hl0]
  rw [rationalMk_scale (V := V) hacInt hmlInt hnInt hml0 hn0]
  rw [rationalMk_scale (V := V) hbcInt hnlInt hmInt hnl0 hm0]
  have hDen₁ : integerMul (integerMul m l) n = integerMul m (integerMul n l) := by
    calc
      integerMul (integerMul m l) n = integerMul m (integerMul l n) := by
        rw [integerMul_assoc (V := V) hmInt hlInt hnInt]
      _ = integerMul m (integerMul n l) := by
        rw [integerMul_comm (V := V) hlInt hnInt]
  have hDen₂ : integerMul (integerMul n l) m = integerMul m (integerMul n l) := by
    rw [integerMul_comm (V := V) hnlInt hmInt]
  rw [hDen₁, hDen₂]
  rw [rationalAdd_eq_same_den (V := V)
    (integerMul_mem_integers (V := V) hacInt hnInt)
    (integerMul_mem_integers (V := V) hbcInt hmInt)
    hCommonDenInt
    hCommonDen0]
  rw [integerMul_assoc (V := V) hmInt hnInt hlInt]
  rw [integerMul_distrib_right (V := V)
    (integerMul_mem_integers (V := V) haInt hnInt)
    (integerMul_mem_integers (V := V) hbInt hmInt)
    hcInt]
  rw [integerMul_assoc (V := V) haInt hnInt hcInt]
  rw [integerMul_comm (V := V) hnInt hcInt]
  rw [← integerMul_assoc (V := V) haInt hcInt hnInt]
  rw [integerMul_assoc (V := V) hbInt hmInt hcInt]
  rw [integerMul_comm (V := V) hmInt hcInt]
  rw [← integerMul_assoc (V := V) hbInt hcInt hmInt]

lemma rationalMul_distrib_left {x y z : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) (hz : z ∈ (rationals : V)) :
    rationalMul x (rationalAdd y z) = rationalAdd (rationalMul x y) (rationalMul x z) := by
  rw [rationalMul_comm (V := V) hx (rationalAdd_mem_rationals (V := V) hy hz)]
  rw [rationalMul_distrib_right (V := V) hy hz hx]
  rw [rationalMul_comm (V := V) hy hx]
  rw [rationalMul_comm (V := V) hz hx]

lemma rationalMul_assoc {x y z : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) (hz : z ∈ (rationals : V)) :
    rationalMul (rationalMul x y) z = rationalMul x (rationalMul y z) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨a, haInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨b, hbInt, n, hnInt, hn0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hz with ⟨c, hcInt, l, hlInt, hl0, rfl⟩
  have habInt : integerMul a b ∈ (integers : V) := integerMul_mem_integers (V := V) haInt hbInt
  have hbcInt : integerMul b c ∈ (integers : V) := integerMul_mem_integers (V := V) hbInt hcInt
  have hmnInt : integerMul m n ∈ (integers : V) := integerMul_mem_integers (V := V) hmInt hnInt
  have hnlInt : integerMul n l ∈ (integers : V) := integerMul_mem_integers (V := V) hnInt hlInt
  have hmn0 : integerMul m n ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0
  have hnl0 : integerMul n l ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hnInt hlInt hn0 hl0
  rw [rationalMul_eq (V := V) haInt hbInt hmInt hnInt hm0 hn0]
  rw [rationalMul_eq (V := V) habInt hcInt hmnInt hlInt hmn0 hl0]
  rw [rationalMul_eq (V := V) hbInt hcInt hnInt hlInt hn0 hl0]
  rw [rationalMul_eq (V := V) haInt hbcInt hmInt hnlInt hm0 hnl0]
  rw [integerMul_assoc (V := V) haInt hbInt hcInt]
  rw [integerMul_assoc (V := V) hmInt hnInt hlInt]

lemma rationalAdd_assoc {x y z : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) (hz : z ∈ (rationals : V)) :
    rationalAdd (rationalAdd x y) z = rationalAdd x (rationalAdd y z) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨a, haInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨b, hbInt, n, hnInt, hn0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hz with ⟨c, hcInt, l, hlInt, hl0, rfl⟩
  have hanInt : integerMul a n ∈ (integers : V) := integerMul_mem_integers (V := V) haInt hnInt
  have hbmInt : integerMul b m ∈ (integers : V) := integerMul_mem_integers (V := V) hbInt hmInt
  have hblInt : integerMul b l ∈ (integers : V) := integerMul_mem_integers (V := V) hbInt hlInt
  have hcnInt : integerMul c n ∈ (integers : V) := integerMul_mem_integers (V := V) hcInt hnInt
  have hxyNumInt : integerAdd (integerMul a n) (integerMul b m) ∈ (integers : V) :=
    integerAdd_mem_integers (V := V) hanInt hbmInt
  have hyzNumInt : integerAdd (integerMul b l) (integerMul c n) ∈ (integers : V) :=
    integerAdd_mem_integers (V := V) hblInt hcnInt
  have hmnInt : integerMul m n ∈ (integers : V) := integerMul_mem_integers (V := V) hmInt hnInt
  have hnlInt : integerMul n l ∈ (integers : V) := integerMul_mem_integers (V := V) hnInt hlInt
  have hmn0 : integerMul m n ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0
  have hnl0 : integerMul n l ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hnInt hlInt hn0 hl0
  have hAnlInt : integerMul a (integerMul n l) ∈ (integers : V) :=
    integerMul_mem_integers (V := V) haInt hnlInt
  have hBlmInt : integerMul (integerMul b l) m ∈ (integers : V) :=
    integerMul_mem_integers (V := V) hblInt hmInt
  have hCnmInt : integerMul (integerMul c n) m ∈ (integers : V) :=
    integerMul_mem_integers (V := V) hcnInt hmInt
  rw [rationalAdd_eq (V := V) haInt hbInt hmInt hnInt hm0 hn0]
  rw [rationalAdd_eq (V := V) hxyNumInt hcInt hmnInt hlInt hmn0 hl0]
  rw [rationalAdd_eq (V := V) hbInt hcInt hnInt hlInt hn0 hl0]
  rw [rationalAdd_eq (V := V) haInt hyzNumInt hmInt hnlInt hm0 hnl0]
  rw [integerMul_assoc (V := V) hmInt hnInt hlInt]
  rw [integerMul_distrib_right (V := V) hanInt hbmInt hlInt]
  rw [integerMul_assoc (V := V) haInt hnInt hlInt]
  rw [integerMul_assoc (V := V) hbInt hmInt hlInt]
  rw [integerMul_distrib_right (V := V) hblInt hcnInt hmInt]
  rw [← integerAdd_assoc (V := V) hAnlInt hBlmInt hCnmInt]
  rw [integerMul_assoc (V := V) hbInt hlInt hmInt]
  rw [integerMul_assoc (V := V) hcInt hnInt hmInt]
  rw [integerMul_comm (V := V) hlInt hmInt]
  rw [integerMul_comm (V := V) hnInt hmInt]

lemma exists_rationalMul_inverse {x : V}
    (hx : x ∈ (rationals : V)) (hx0 : x ≠ rationalOfNat (0 : V)) :
    ∃ y ∈ (rationals : V), rationalMul x y = rationalOfNat (1 : V) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  have hz0 : z ≠ integerOfNat (0 : V) := by
    intro hz0
    apply hx0
    exact (rationalMk_eq_zero_iff (V := V) hzInt hnInt hn0).2 hz0
  refine ⟨rationalMk n z, rationalMk_mem_rationals (V := V) hnInt hzInt hz0, ?_⟩
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  rw [rationalMul_eq (V := V) hzInt hnInt hnInt hzInt hn0 hz0]
  apply (rationalMk_eq_iff (V := V)
    (integerMul_mem_integers (V := V) hzInt hnInt)
    h1Int
    (integerMul_mem_integers (V := V) hnInt hzInt)
    h1Int
    (integerMul_ne_zero_of_ne_zero (V := V) hnInt hzInt hn0 hz0)
    h1ne).2
  rw [integerMul_one_right (V := V) (integerMul_mem_integers (V := V) hzInt hnInt)]
  rw [integerMul_one_left (V := V) (integerMul_mem_integers (V := V) hnInt hzInt)]
  rw [integerMul_comm (V := V) hzInt hnInt]

lemma rationalMul_ne_zero_of_ne_zero {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V))
    (hx0 : x ≠ rationalOfNat (0 : V)) (hy0 : y ≠ rationalOfNat (0 : V)) :
    rationalMul x y ≠ rationalOfNat (0 : V) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
  have hz0 : z ≠ integerOfNat (0 : V) := by
    intro hzEq
    apply hx0
    exact (rationalMk_eq_zero_iff (V := V) hzInt hmInt hm0).2 hzEq
  have hw0 : w ≠ integerOfNat (0 : V) := by
    intro hwEq
    apply hy0
    exact (rationalMk_eq_zero_iff (V := V) hwInt hnInt hn0).2 hwEq
  intro hMul0
  rw [rationalMul_eq (V := V) hzInt hwInt hmInt hnInt hm0 hn0] at hMul0
  have hzw0 : integerMul z w = integerOfNat (0 : V) :=
    (rationalMk_eq_zero_iff (V := V)
      (integerMul_mem_integers (V := V) hzInt hwInt)
      (integerMul_mem_integers (V := V) hmInt hnInt)
      (integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0)).1 hMul0
  exact (integerMul_ne_zero_of_ne_zero (V := V) hzInt hwInt hz0 hw0) hzw0

def rationalPosRep (p : V) : Prop :=
  ∃ z ∈ (integers : V), ∃ n ∈ (integers : V),
    integerLE (integerOfNat 1) z ∧ integerLE (integerOfNat 1) n ∧ p = ⟨z, n⟩ₖ

instance rationalPosRep.definable : ℒₛₑₜ-predicate[V] rationalPosRep := by
  change ℒₛₑₜ-predicate[V] (fun p ↦
    ∃ z : V, z ∈ (integers : V) ∧
      ∃ n : V, n ∈ (integers : V) ∧
        integerLE (integerOfNat 1) z ∧ integerLE (integerOfNat 1) n ∧ p = ⟨z, n⟩ₖ)
  definability

lemma rationalPosRep_mem_rationalRep {p : V} (hp : rationalPosRep p) :
    p ∈ (rationalRep : V) := by
  rcases hp with ⟨z, hzInt, n, hnInt, _h1z, h1n, rfl⟩
  exact (kpair_mem_rationalRep_iff (V := V)).2
    ⟨hzInt, hnInt, integer_ne_zero_of_one_le (V := V) h1n⟩

def rationalPos (x : V) : Prop :=
  ∃ z ∈ (integers : V), ∃ n ∈ (integers : V),
    integerLE (integerOfNat 1) z ∧ integerLE (integerOfNat 1) n ∧ x = rationalMk z n

instance rationalPos.definable : ℒₛₑₜ-predicate[V] rationalPos := by
  change ℒₛₑₜ-predicate[V] (fun x ↦
    ∃ z : V, z ∈ (integers : V) ∧
      ∃ n : V, n ∈ (integers : V) ∧
        integerLE (integerOfNat 1) z ∧ integerLE (integerOfNat 1) n ∧ x = rationalMk z n)
  definability

lemma rationalPos_mem_rationals {x : V} (hxPos : rationalPos x) :
    x ∈ (rationals : V) := by
  rcases hxPos with ⟨z, hzInt, n, hnInt, _h1z, h1n, hEqx⟩
  have hn0 : n ≠ integerOfNat (0 : V) :=
    integer_ne_zero_of_one_le (V := V) h1n
  rw [hEqx]
  exact rationalMk_mem_rationals (V := V) hzInt hnInt hn0

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalPos_of_pos_rep {z n : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (h1z : integerLE (integerOfNat 1) z) (h1n : integerLE (integerOfNat 1) n) :
    rationalPos (rationalMk z n) := by
  exact ⟨z, hzInt, n, hnInt, h1z, h1n, rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma exists_rationalMk_of_rationalPos {x : V} (hxPos : rationalPos x) :
    ∃ z ∈ (integers : V), ∃ n ∈ (integers : V),
      integerLE (integerOfNat 1) z ∧ integerLE (integerOfNat 1) n ∧ x = rationalMk z n := by
  exact hxPos

lemma rationalAdd_pos {x y : V} (hxPos : rationalPos x) (hyPos : rationalPos y) :
    rationalPos (rationalAdd x y) := by
  rcases exists_rationalMk_of_rationalPos (V := V) hxPos with ⟨a, haInt, m, hmInt, h1a, h1m, rfl⟩
  rcases exists_rationalMk_of_rationalPos (V := V) hyPos with ⟨b, hbInt, n, hnInt, h1b, h1n, rfl⟩
  have hm0 : m ≠ integerOfNat (0 : V) :=
    integer_ne_zero_of_one_le (V := V) h1m
  have hn0 : n ≠ integerOfNat (0 : V) :=
    integer_ne_zero_of_one_le (V := V) h1n
  rw [rationalAdd_eq (V := V) haInt hbInt hmInt hnInt hm0 hn0]
  apply rationalPos_of_pos_rep (V := V)
  · exact integerAdd_mem_integers (V := V)
      (integerMul_mem_integers (V := V) haInt hnInt)
      (integerMul_mem_integers (V := V) hbInt hmInt)
  · exact integerMul_mem_integers (V := V) hmInt hnInt
  · exact integerAdd_pos_of_pos (V := V)
      (integerMul_mem_integers (V := V) hbInt hmInt)
      (integerMul_pos_of_one_le (V := V) haInt hnInt h1a h1n)
      (integerMul_pos_of_one_le (V := V) hbInt hmInt h1b h1m)
  · exact integerMul_pos_of_one_le (V := V) hmInt hnInt h1m h1n

lemma rationalMul_pos {x y : V} (hxPos : rationalPos x) (hyPos : rationalPos y) :
    rationalPos (rationalMul x y) := by
  rcases exists_rationalMk_of_rationalPos (V := V) hxPos with ⟨a, haInt, m, hmInt, h1a, h1m, rfl⟩
  rcases exists_rationalMk_of_rationalPos (V := V) hyPos with ⟨b, hbInt, n, hnInt, h1b, h1n, rfl⟩
  have hm0 : m ≠ integerOfNat (0 : V) :=
    integer_ne_zero_of_one_le (V := V) h1m
  have hn0 : n ≠ integerOfNat (0 : V) :=
    integer_ne_zero_of_one_le (V := V) h1n
  rw [rationalMul_eq (V := V) haInt hbInt hmInt hnInt hm0 hn0]
  apply rationalPos_of_pos_rep (V := V)
  · exact integerMul_mem_integers (V := V) haInt hbInt
  · exact integerMul_mem_integers (V := V) hmInt hnInt
  · exact integerMul_pos_of_one_le (V := V) haInt hbInt h1a h1b
  · exact integerMul_pos_of_one_le (V := V) hmInt hnInt h1m h1n

lemma rationalAdd_right_cancel {x y z : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) (hz : z ∈ (rationals : V))
    (hEq : rationalAdd x z = rationalAdd y z) :
    x = y := by
  have hnegz : rationalNeg z ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hz
  calc
    x = rationalAdd x (rationalOfNat (0 : V)) := by
          symm
          exact rationalAdd_zero_right (V := V) hx
    _ = rationalAdd x (rationalAdd z (rationalNeg z)) := by
          rw [rationalAdd_right_neg (V := V) hz]
    _ = rationalAdd (rationalAdd x z) (rationalNeg z) := by
          symm
          exact rationalAdd_assoc (V := V) hx hz hnegz
    _ = rationalAdd (rationalAdd y z) (rationalNeg z) := by
          rw [hEq]
    _ = rationalAdd y (rationalAdd z (rationalNeg z)) := by
          exact rationalAdd_assoc (V := V) hy hz hnegz
    _ = rationalAdd y (rationalOfNat (0 : V)) := by
          rw [rationalAdd_right_neg (V := V) hz]
    _ = y := by
          exact rationalAdd_zero_right (V := V) hy

lemma rationalAdd_left_cancel {x y z : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) (hz : z ∈ (rationals : V))
    (hEq : rationalAdd z x = rationalAdd z y) :
    x = y := by
  have hzx : rationalAdd z x = rationalAdd x z := by
    exact rationalAdd_comm (V := V) hz hx
  have hzy : rationalAdd z y = rationalAdd y z := by
    exact rationalAdd_comm (V := V) hz hy
  apply rationalAdd_right_cancel (V := V) hx hy hz
  calc
    rationalAdd x z = rationalAdd z x := hzx.symm
    _ = rationalAdd z y := hEq
    _ = rationalAdd y z := hzy

lemma rationalPos_ne_zero {x : V} (hxPos : rationalPos x) :
    x ≠ rationalOfNat (0 : V) := by
  rcases exists_rationalMk_of_rationalPos (V := V) hxPos with ⟨z, hzInt, n, hnInt, h1z, h1n, rfl⟩
  have hn0 : n ≠ integerOfNat (0 : V) :=
    integer_ne_zero_of_one_le (V := V) h1n
  have hz0 : z ≠ integerOfNat (0 : V) :=
    integer_ne_zero_of_one_le (V := V) h1z
  intro hzero
  exact hz0 ((rationalMk_eq_zero_iff (V := V) hzInt hnInt hn0).1 hzero)

lemma rationalNeg_not_pos_of_pos {x : V} (hxPos : rationalPos x) :
    ¬ rationalPos (rationalNeg x) := by
  intro hnegPos
  have hxRat : x ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hxPos
  have hsumPos : rationalPos (rationalAdd x (rationalNeg x)) :=
    rationalAdd_pos (V := V) hxPos hnegPos
  exact rationalPos_ne_zero (V := V) hsumPos <|
    rationalAdd_right_neg (V := V) hxRat

lemma rationalPos_iff_num_pos_of_pos_den {z n : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (h1n : integerLE (integerOfNat 1) n) :
    rationalPos (rationalMk z n) ↔ integerLE (integerOfNat 1) z := by
  have hn0 : n ≠ integerOfNat (0 : V) := integer_ne_zero_of_one_le (V := V) h1n
  constructor
  · intro hzPos
    rcases exists_integerOfNat_or_integerMk_zero_of_mem_integers (V := V) hzInt with
      ⟨k, hkω, hkNat | hkNeg⟩
    · by_cases hk0 : k = (0 : V)
      · exfalso
        apply rationalPos_ne_zero (V := V) hzPos
        rw [hkNat, hk0]
        exact (rationalMk_eq_zero_iff (V := V)
          (integerOfNat_mem_integers (V := V) zero_mem_ω) hnInt hn0).2 rfl
      · simpa [hkNat] using
          ((integerOfNat_le_iff (V := V) one_mem_ω hkω).2
            (one_subset_of_ne_zero_mem_ω (V := V) hkω hk0))
    · by_cases hk0 : k = (0 : V)
      · exfalso
        apply rationalPos_ne_zero (V := V) hzPos
        rw [hkNeg, hk0]
        simpa [integerOfNat] using
          (rationalMk_eq_zero_iff (V := V)
            (integerOfNat_mem_integers (V := V) zero_mem_ω) hnInt hn0).2 rfl
      · have hkInt : integerOfNat k ∈ (integers : V) :=
          integerOfNat_mem_integers (V := V) hkω
        have h1k : integerLE (integerOfNat 1) (integerOfNat k) :=
          (integerOfNat_le_iff (V := V) one_mem_ω hkω).2
            (one_subset_of_ne_zero_mem_ω (V := V) hkω hk0)
        have hkPos : rationalPos (rationalMk (integerOfNat k) n) :=
          rationalPos_of_pos_rep (V := V) hkInt hnInt h1k h1n
        have hnegEq : rationalNeg (rationalMk (integerOfNat k) n) = rationalMk z n := by
          rw [rationalNeg_eq (V := V) hkInt hnInt hn0, hkNeg]
          have hnegNat : integerNeg (integerOfNat k) = integerMk 0 k := by
            simpa [integerOfNat] using (integerNeg_eq (V := V) hkω zero_mem_ω)
          rw [hnegNat]
        exact False.elim <|
          rationalNeg_not_pos_of_pos (V := V) hkPos (by simpa [hnegEq] using hzPos)
  · intro h1z
    exact rationalPos_of_pos_rep (V := V) hzInt hnInt h1z h1n

lemma rationalPos_iff_num_mul_den_pos {z n : V}
    (hzInt : z ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (hn0 : n ≠ integerOfNat (0 : V)) :
    rationalPos (rationalMk z n) ↔ integerLE (integerOfNat 1) (integerMul z n) := by
  have hznInt : integerMul z n ∈ (integers : V) :=
    integerMul_mem_integers (V := V) hzInt hnInt
  have hnnInt : integerMul n n ∈ (integers : V) :=
    integerMul_mem_integers (V := V) hnInt hnInt
  have hnn0 : integerMul n n ≠ integerOfNat (0 : V) :=
    integerMul_ne_zero_of_ne_zero (V := V) hnInt hnInt hn0 hn0
  have h1nn : integerLE (integerOfNat 1) (integerMul n n) :=
    integerMul_self_pos_of_ne_zero (V := V) hnInt hn0
  have hScale :
      rationalMk z n = rationalMk (integerMul z n) (integerMul n n) :=
    rationalMk_scale (V := V) hzInt hnInt hnInt hn0 hn0
  constructor
  · intro hxPos
    rw [hScale] at hxPos
    exact (rationalPos_iff_num_pos_of_pos_den (V := V) hznInt hnnInt h1nn).1 hxPos
  · intro hMulPos
    have hScaledPos : rationalPos (rationalMk (integerMul z n) (integerMul n n)) :=
      (rationalPos_iff_num_pos_of_pos_den (V := V) hznInt hnnInt h1nn).2 hMulPos
    simpa [hScale] using hScaledPos

lemma rationalPos_zero_neg_trichotomy {x : V} (hx : x ∈ (rationals : V)) :
    rationalPos x ∨ x = rationalOfNat (0 : V) ∨ rationalPos (rationalNeg x) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, n, hnInt, hn0, rfl⟩
  have hznInt : integerMul z n ∈ (integers : V) :=
    integerMul_mem_integers (V := V) hzInt hnInt
  rcases integerPos_zero_neg_trichotomy (V := V) hznInt with hZero | hPos | hNeg
  · right
    left
    have hz0 : z = integerOfNat (0 : V) := by
      apply integerMul_cancel_right_of_ne_zero (V := V)
        hzInt
        (integerOfNat_mem_integers (V := V) zero_mem_ω)
        hnInt
        hn0
      calc
        integerMul z n = integerOfNat (0 : V) := hZero
        _ = integerMul (integerOfNat (0 : V)) n := by
              symm
              exact integerMul_zero_left (V := V) hnInt
    exact (rationalMk_eq_zero_iff (V := V) hzInt hnInt hn0).2 hz0
  · left
    exact (rationalPos_iff_num_mul_den_pos (V := V) hzInt hnInt hn0).2 hPos
  · right
    right
    rw [rationalNeg_eq (V := V) hzInt hnInt hn0]
    exact (rationalPos_iff_num_mul_den_pos (V := V)
      (integerNeg_mem_integers (V := V) hzInt) hnInt hn0).2 <| by
        simpa [integerMul_neg_left (V := V) hzInt hnInt] using hNeg

def rationalGT (x y : V) : Prop :=
  x ∈ (rationals : V) ∧ y ∈ (rationals : V) ∧ ∃ z : V, rationalPos z ∧ x = rationalAdd y z

instance rationalGT.definable : ℒₛₑₜ-relation[V] rationalGT := by
  change ℒₛₑₜ-relation[V] (fun x y ↦
    x ∈ (rationals : V) ∧ y ∈ (rationals : V) ∧ ∃ z : V, rationalPos z ∧ x = rationalAdd y z)
  definability

def rationalLT (x y : V) : Prop :=
  rationalGT y x

instance rationalLT.definable : ℒₛₑₜ-relation[V] rationalLT := by
  change ℒₛₑₜ-relation[V] (fun x y ↦ rationalGT y x)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalGT_mem_left {x y : V} (hxy : rationalGT x y) :
    x ∈ (rationals : V) := hxy.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalGT_mem_right {x y : V} (hxy : rationalGT x y) :
    y ∈ (rationals : V) := hxy.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalLT_mem_left {x y : V} (hxy : rationalLT x y) :
    x ∈ (rationals : V) := by
  exact (rationalGT_mem_right (V := V) hxy)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalLT_mem_right {x y : V} (hxy : rationalLT x y) :
    y ∈ (rationals : V) := by
  exact (rationalGT_mem_left (V := V) hxy)

lemma rationalGT_iff_pos_add_neg {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalGT x y ↔ rationalPos (rationalAdd x (rationalNeg y)) := by
  constructor
  · intro hxy
    rcases hxy with ⟨_, _, p, hpPos, hxp⟩
    have hpRat : p ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hpPos
    have hnegy : rationalNeg y ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hy
    have hEq : rationalAdd x (rationalNeg y) = p := by
      calc
        rationalAdd x (rationalNeg y) = rationalAdd (rationalAdd y p) (rationalNeg y) := by
              rw [hxp]
        _ = rationalAdd y (rationalAdd p (rationalNeg y)) := by
              rw [rationalAdd_assoc (V := V) hy hpRat hnegy]
        _ = rationalAdd y (rationalAdd (rationalNeg y) p) := by
              rw [rationalAdd_comm (V := V) hpRat hnegy]
        _ = rationalAdd (rationalAdd y (rationalNeg y)) p := by
              symm
              rw [rationalAdd_assoc (V := V) hy hnegy hpRat]
        _ = rationalAdd (rationalOfNat (0 : V)) p := by
              rw [rationalAdd_right_neg (V := V) hy]
        _ = p := by
              rw [rationalAdd_zero_left (V := V) hpRat]
    rw [hEq]
    exact hpPos
  · intro hPos
    refine ⟨hx, hy, rationalAdd x (rationalNeg y), hPos, ?_⟩
    have hnegy : rationalNeg y ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hy
    have hEq : rationalAdd y (rationalAdd x (rationalNeg y)) = x := by
      calc
        rationalAdd y (rationalAdd x (rationalNeg y))
            = rationalAdd y (rationalAdd (rationalNeg y) x) := by
                rw [rationalAdd_comm (V := V) hx hnegy]
        _ = rationalAdd (rationalAdd y (rationalNeg y)) x := by
              symm
              rw [rationalAdd_assoc (V := V) hy hnegy hx]
        _ = rationalAdd (rationalOfNat (0 : V)) x := by
              rw [rationalAdd_right_neg (V := V) hy]
        _ = x := by
              rw [rationalAdd_zero_left (V := V) hx]
    exact hEq.symm

lemma rationalGT_iff_cross_of_pos_den {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (h1m : integerLE (integerOfNat 1) m) (h1n : integerLE (integerOfNat 1) n) :
    rationalGT (rationalMk z m) (rationalMk w n) ↔
      integerLE (integerOfNat 1)
        (integerAdd (integerMul z n) (integerMul (integerNeg w) m)) := by
  have hm0 : m ≠ integerOfNat (0 : V) := integer_ne_zero_of_one_le (V := V) h1m
  have hn0 : n ≠ integerOfNat (0 : V) := integer_ne_zero_of_one_le (V := V) h1n
  have hxRat : rationalMk z m ∈ (rationals : V) := rationalMk_mem_rationals (V := V) hzInt hmInt hm0
  have hyRat : rationalMk w n ∈ (rationals : V) := rationalMk_mem_rationals (V := V) hwInt hnInt hn0
  have hNumInt :
      integerAdd (integerMul z n) (integerMul (integerNeg w) m) ∈ (integers : V) := by
    exact integerAdd_mem_integers (V := V)
      (integerMul_mem_integers (V := V) hzInt hnInt)
      (integerMul_mem_integers (V := V) (integerNeg_mem_integers (V := V) hwInt) hmInt)
  have h1mn : integerLE (integerOfNat 1) (integerMul m n) :=
    integerMul_pos_of_one_le (V := V) hmInt hnInt h1m h1n
  rw [(rationalGT_iff_pos_add_neg (V := V) hxRat hyRat)]
  rw [rationalNeg_eq (V := V) hwInt hnInt hn0]
  rw [rationalAdd_eq (V := V) hzInt (integerNeg_mem_integers (V := V) hwInt) hmInt hnInt hm0 hn0]
  exact rationalPos_iff_num_pos_of_pos_den (V := V)
    hNumInt
    (integerMul_mem_integers (V := V) hmInt hnInt)
    h1mn

lemma rationalLT_iff_cross_of_pos_den {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (h1m : integerLE (integerOfNat 1) m) (h1n : integerLE (integerOfNat 1) n) :
    rationalLT (rationalMk z m) (rationalMk w n) ↔
      integerLE (integerOfNat 1)
        (integerAdd (integerMul w m) (integerMul (integerNeg z) n)) := by
  simpa [rationalLT] using
    (rationalGT_iff_cross_of_pos_den (V := V) hwInt hzInt hnInt hmInt h1n h1m)

lemma integerLE_of_pos_add_neg {x y : V}
    (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V))
    (h1 : integerLE (integerOfNat 1) (integerAdd y (integerNeg x))) :
    integerLE x y := by
  have hnegx : integerNeg x ∈ (integers : V) := integerNeg_mem_integers (V := V) hx
  rcases (integerLE_zero_iff_exists_integerOfNat (V := V)
      (z := integerAdd y (integerNeg x))).1
      (integerLE_zero_of_one_le (V := V) h1) with ⟨k, hkω, hkEq⟩
  refine ⟨k, hkω, ?_⟩
  calc
    integerAdd x (integerOfNat k) = integerAdd x (integerAdd y (integerNeg x)) := by
          rw [← hkEq]
    _ = integerAdd (integerAdd x y) (integerNeg x) := by
          rw [← integerAdd_assoc (V := V) hx hy hnegx]
    _ = integerAdd (integerAdd y x) (integerNeg x) := by
          rw [integerAdd_comm (V := V) hx hy]
    _ = integerAdd y (integerAdd x (integerNeg x)) := by
          rw [integerAdd_assoc (V := V) hy hx hnegx]
    _ = integerAdd y (integerOfNat (0 : V)) := by
          rw [integerAdd_right_neg (V := V) hx]
    _ = y := by
          rw [integerAdd_zero_right (V := V) hy]

lemma integerPos_add_neg_of_LE_of_ne {x y : V}
    (hx : x ∈ (integers : V)) (hxy : integerLE x y) (hxyNe : x ≠ y) :
    integerLE (integerOfNat 1) (integerAdd y (integerNeg x)) := by
  have hy : y ∈ (integers : V) := integerLE_mem_integers_right (V := V) hx hxy
  have hnegx : integerNeg x ∈ (integers : V) := integerNeg_mem_integers (V := V) hx
  rcases hxy with ⟨k, hkω, hEq⟩
  have hk0 : k ≠ (0 : V) := by
    intro hk0
    apply hxyNe.symm
    calc
      y = integerAdd x (integerOfNat k) := hEq.symm
      _ = integerAdd x (integerOfNat (0 : V)) := by rw [hk0]
      _ = x := integerAdd_zero_right (V := V) hx
  have h1k : integerLE (integerOfNat 1) (integerOfNat k) :=
    (integerOfNat_le_iff (V := V) one_mem_ω hkω).2
      (one_subset_of_ne_zero_mem_ω (V := V) hkω hk0)
  have hDiffEq : integerAdd y (integerNeg x) = integerOfNat k := by
    calc
      integerAdd y (integerNeg x) = integerAdd (integerAdd x (integerOfNat k)) (integerNeg x) := by
            rw [← hEq]
      _ = integerAdd x (integerAdd (integerOfNat k) (integerNeg x)) := by
            rw [integerAdd_assoc (V := V) hx
              (integerOfNat_mem_integers (V := V) hkω) hnegx]
      _ = integerAdd x (integerAdd (integerNeg x) (integerOfNat k)) := by
            rw [integerAdd_comm (V := V)
              (integerOfNat_mem_integers (V := V) hkω) hnegx]
      _ = integerAdd (integerAdd x (integerNeg x)) (integerOfNat k) := by
            rw [← integerAdd_assoc (V := V) hx hnegx
              (integerOfNat_mem_integers (V := V) hkω)]
      _ = integerAdd (integerOfNat (0 : V)) (integerOfNat k) := by
            rw [integerAdd_right_neg (V := V) hx]
      _ = integerOfNat k := by
            rw [integerAdd_zero_left (V := V)
              (integerOfNat_mem_integers (V := V) hkω)]
  simpa [hDiffEq] using h1k

lemma rationalGT_add_right {x y z : V}
    (hxy : rationalGT x y) (hz : z ∈ (rationals : V)) :
    rationalGT (rationalAdd x z) (rationalAdd y z) := by
  rcases hxy with ⟨hx, hy, p, hpPos, hxp⟩
  refine ⟨rationalAdd_mem_rationals (V := V) hx hz, rationalAdd_mem_rationals (V := V) hy hz, p, hpPos, ?_⟩
  calc
    rationalAdd x z = rationalAdd (rationalAdd y p) z := by rw [hxp]
    _ = rationalAdd y (rationalAdd p z) := by
          rw [rationalAdd_assoc (V := V) hy (rationalPos_mem_rationals (V := V) hpPos) hz]
    _ = rationalAdd y (rationalAdd z p) := by
          rw [rationalAdd_comm (V := V) (rationalPos_mem_rationals (V := V) hpPos) hz]
    _ = rationalAdd (rationalAdd y z) p := by
          symm
          rw [rationalAdd_assoc (V := V) hy hz (rationalPos_mem_rationals (V := V) hpPos)]

lemma rationalGT_add_left {x y z : V}
    (hz : z ∈ (rationals : V)) (hxy : rationalGT x y) :
    rationalGT (rationalAdd z x) (rationalAdd z y) := by
  rcases hxy with ⟨hx, hy, p, hpPos, hxp⟩
  simpa [rationalAdd_comm (V := V) hz hx, rationalAdd_comm (V := V) hz hy] using
    (rationalGT_add_right (V := V) ⟨hx, hy, p, hpPos, hxp⟩ hz)

lemma rationalGT_mul_right_of_pos {x y z : V}
    (hxy : rationalGT x y) (hzPos : rationalPos z) :
    rationalGT (rationalMul x z) (rationalMul y z) := by
  rcases hxy with ⟨hx, hy, p, hpPos, hxp⟩
  have hz : z ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hzPos
  refine ⟨rationalMul_mem_rationals (V := V) hx hz, rationalMul_mem_rationals (V := V) hy hz,
    rationalMul p z, rationalMul_pos (V := V) hpPos hzPos, ?_⟩
  calc
    rationalMul x z = rationalMul (rationalAdd y p) z := by rw [hxp]
    _ = rationalAdd (rationalMul y z) (rationalMul p z) := by
          exact rationalMul_distrib_right (V := V) hy (rationalPos_mem_rationals (V := V) hpPos) hz

lemma rationalGT_mul_left_of_pos {x y z : V}
    (hzPos : rationalPos z) (hxy : rationalGT x y) :
    rationalGT (rationalMul z x) (rationalMul z y) := by
  have hz : z ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hzPos
  rcases hxy with ⟨hx, hy, p, hpPos, hxp⟩
  simpa [rationalMul_comm (V := V) hz hx, rationalMul_comm (V := V) hz hy] using
    (rationalGT_mul_right_of_pos (V := V) ⟨hx, hy, p, hpPos, hxp⟩ hzPos)

lemma rationalGT_trans {x y z : V}
    (hxy : rationalGT x y) (hyz : rationalGT y z) :
    rationalGT x z := by
  rcases hxy with ⟨hx, hy, p, hpPos, hxp⟩
  rcases hyz with ⟨_, hz, q, hqPos, hyq⟩
  refine ⟨hx, hz, rationalAdd q p, rationalAdd_pos (V := V) hqPos hpPos, ?_⟩
  calc
    x = rationalAdd y p := hxp
    _ = rationalAdd (rationalAdd z q) p := by rw [hyq]
    _ = rationalAdd z (rationalAdd q p) := by
          exact rationalAdd_assoc (V := V) hz (rationalPos_mem_rationals (V := V) hqPos)
            (rationalPos_mem_rationals (V := V) hpPos)

lemma rationalGT_irrefl {x : V} (hx : x ∈ (rationals : V)) :
    ¬ rationalGT x x := by
  intro hxx
  rcases hxx with ⟨_, _, p, hpPos, hxp⟩
  have hpRat : p ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hpPos
  have hAdd : rationalAdd x (rationalOfNat (0 : V)) = rationalAdd x p := by
    rw [rationalAdd_zero_right (V := V) hx]
    exact hxp
  have h0p : rationalOfNat (0 : V) = p := by
    exact rationalAdd_left_cancel (V := V)
      (rationalOfNat_mem_rationals (V := V) zero_mem_ω) hpRat hx hAdd
  exact rationalPos_ne_zero (V := V) hpPos h0p.symm

lemma rationalGT_asymm {x y : V} (hxy : rationalGT x y) :
    ¬ rationalGT y x := by
  intro hyx
  exact rationalGT_irrefl (V := V) (rationalGT_mem_left (V := V) hxy) <|
    rationalGT_trans (V := V) hxy hyx

lemma rationalLT_trans {x y z : V}
    (hxy : rationalLT x y) (hyz : rationalLT y z) :
    rationalLT x z := by
  simpa [rationalLT] using rationalGT_trans (V := V) hyz hxy

lemma rationalLT_asymm {x y : V} (hxy : rationalLT x y) :
    ¬ rationalLT y x := by
  simpa [rationalLT] using rationalGT_asymm (V := V) hxy

lemma rationalLT_add_right {x y z : V}
    (hxy : rationalLT x y) (hz : z ∈ (rationals : V)) :
    rationalLT (rationalAdd x z) (rationalAdd y z) := by
  exact rationalGT_add_right (V := V) hxy hz

lemma rationalLT_add_left {x y z : V}
    (hz : z ∈ (rationals : V)) (hxy : rationalLT x y) :
    rationalLT (rationalAdd z x) (rationalAdd z y) := by
  exact rationalGT_add_left (V := V) hz hxy

lemma rationalLT_mul_right_of_pos {x y z : V}
    (hxy : rationalLT x y) (hzPos : rationalPos z) :
    rationalLT (rationalMul x z) (rationalMul y z) := by
  exact rationalGT_mul_right_of_pos (V := V) hxy hzPos

lemma rationalLT_mul_left_of_pos {x y z : V}
    (hzPos : rationalPos z) (hxy : rationalLT x y) :
    rationalLT (rationalMul z x) (rationalMul z y) := by
  exact rationalGT_mul_left_of_pos (V := V) hzPos hxy

def rationalLE (x y : V) : Prop :=
  x ∈ (rationals : V) ∧ y ∈ (rationals : V) ∧ (x = y ∨ rationalLT x y)

instance rationalLE.definable : ℒₛₑₜ-relation[V] rationalLE := by
  change ℒₛₑₜ-relation[V] (fun x y ↦
    x ∈ (rationals : V) ∧ y ∈ (rationals : V) ∧ (x = y ∨ rationalLT x y))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalLE_refl {x : V} (hx : x ∈ (rationals : V)) :
    rationalLE x x := by
  exact ⟨hx, hx, Or.inl rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalLE_of_rationalLT {x y : V} (hxy : rationalLT x y) :
    rationalLE x y := by
  exact ⟨rationalLT_mem_left (V := V) hxy, rationalLT_mem_right (V := V) hxy, Or.inr hxy⟩

lemma rationalLE_iff_cross_of_pos_den {z w m n : V}
    (hzInt : z ∈ (integers : V)) (hwInt : w ∈ (integers : V))
    (hmInt : m ∈ (integers : V)) (hnInt : n ∈ (integers : V))
    (h1m : integerLE (integerOfNat 1) m) (h1n : integerLE (integerOfNat 1) n) :
    rationalLE (rationalMk z m) (rationalMk w n) ↔
      integerLE (integerMul z n) (integerMul w m) := by
  have hm0 : m ≠ integerOfNat (0 : V) := integer_ne_zero_of_one_le (V := V) h1m
  have hn0 : n ≠ integerOfNat (0 : V) := integer_ne_zero_of_one_le (V := V) h1n
  have hxRat : rationalMk z m ∈ (rationals : V) := rationalMk_mem_rationals (V := V) hzInt hmInt hm0
  have hyRat : rationalMk w n ∈ (rationals : V) := rationalMk_mem_rationals (V := V) hwInt hnInt hn0
  have hznInt : integerMul z n ∈ (integers : V) := integerMul_mem_integers (V := V) hzInt hnInt
  have hwmInt : integerMul w m ∈ (integers : V) := integerMul_mem_integers (V := V) hwInt hmInt
  constructor
  · intro hxy
    rcases hxy with ⟨_, _, hEq | hLt⟩
    · have hEqCross := (rationalMk_eq_iff (V := V) hzInt hwInt hmInt hnInt hm0 hn0).1 hEq
      exact hEqCross ▸ integerLE_refl (V := V) hznInt
    · have hCrossPos :=
        (rationalLT_iff_cross_of_pos_den (V := V) hzInt hwInt hmInt hnInt h1m h1n).1 hLt
      exact integerLE_of_pos_add_neg (V := V) hznInt hwmInt <|
        by simpa [integerMul_neg_left (V := V) hzInt hnInt] using hCrossPos
  · intro hCross
    by_cases hEqCross : integerMul z n = integerMul w m
    · refine ⟨hxRat, hyRat, Or.inl ?_⟩
      exact (rationalMk_eq_iff (V := V) hzInt hwInt hmInt hnInt hm0 hn0).2 hEqCross
    · refine rationalLE_of_rationalLT (V := V) ?_
      apply (rationalLT_iff_cross_of_pos_den (V := V) hzInt hwInt hmInt hnInt h1m h1n).2
      simpa [integerMul_neg_left (V := V) hzInt hnInt] using
        (integerPos_add_neg_of_LE_of_ne (V := V) hznInt hCross hEqCross)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma rationalLT_of_rationalLE_of_ne {x y : V}
    (hxy : rationalLE x y) (hxyNe : x ≠ y) :
    rationalLT x y := by
  rcases hxy with ⟨_hx, _hy, hEq | hLt⟩
  · exact False.elim (hxyNe hEq)
  · exact hLt

lemma rationalLE_trans {x y z : V}
    (hxy : rationalLE x y) (hyz : rationalLE y z) :
    rationalLE x z := by
  rcases hxy with ⟨hx, hy, hEqxy | hLtxy⟩
  · simpa [hEqxy] using hyz
  · rcases hyz with ⟨_, hz, hEqyz | hLtyz⟩
    · refine ⟨hx, hz, ?_⟩
      right
      simpa [hEqyz] using hLtxy
    · exact ⟨hx, hz, Or.inr (rationalLT_trans (V := V) hLtxy hLtyz)⟩

lemma rationalLE_antisymm {x y : V}
    (hxy : rationalLE x y) (hyx : rationalLE y x) :
    x = y := by
  rcases hxy with ⟨_hx, _hy, hEqxy | hLtxy⟩
  · exact hEqxy
  · rcases hyx with ⟨_hy, _hx, hEqyx | hLtyx⟩
    · exact hEqyx.symm
    · exact False.elim ((rationalLT_asymm (V := V) hLtxy) hLtyx)

lemma rationalLE_add_right {x y z : V}
    (hxy : rationalLE x y) (hz : z ∈ (rationals : V)) :
    rationalLE (rationalAdd x z) (rationalAdd y z) := by
  rcases hxy with ⟨hx, hy, hEq | hLt⟩
  · refine ⟨rationalAdd_mem_rationals (V := V) hx hz, rationalAdd_mem_rationals (V := V) hy hz, ?_⟩
    left
    rw [hEq]
  · exact rationalLE_of_rationalLT (V := V) (rationalLT_add_right (V := V) hLt hz)

lemma rationalLE_add_left {x y z : V}
    (hz : z ∈ (rationals : V)) (hxy : rationalLE x y) :
    rationalLE (rationalAdd z x) (rationalAdd z y) := by
  rcases hxy with ⟨hx, hy, hEq | hLt⟩
  · refine ⟨rationalAdd_mem_rationals (V := V) hz hx, rationalAdd_mem_rationals (V := V) hz hy, ?_⟩
    left
    rw [hEq]
  · exact rationalLE_of_rationalLT (V := V) (rationalLT_add_left (V := V) hz hLt)

lemma rationalLE_mul_right_of_pos {x y z : V}
    (hxy : rationalLE x y) (hzPos : rationalPos z) :
    rationalLE (rationalMul x z) (rationalMul y z) := by
  rcases hxy with ⟨hx, hy, hEq | hLt⟩
  · have hz : z ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hzPos
    refine ⟨rationalMul_mem_rationals (V := V) hx hz, rationalMul_mem_rationals (V := V) hy hz, ?_⟩
    left
    rw [hEq]
  · exact rationalLE_of_rationalLT (V := V) (rationalLT_mul_right_of_pos (V := V) hLt hzPos)

lemma rationalLE_mul_left_of_pos {x y z : V}
    (hzPos : rationalPos z) (hxy : rationalLE x y) :
    rationalLE (rationalMul z x) (rationalMul z y) := by
  rcases hxy with ⟨hx, hy, hEq | hLt⟩
  · have hz : z ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hzPos
    refine ⟨rationalMul_mem_rationals (V := V) hz hx, rationalMul_mem_rationals (V := V) hz hy, ?_⟩
    left
    rw [hEq]
  · exact rationalLE_of_rationalLT (V := V) (rationalLT_mul_left_of_pos (V := V) hzPos hLt)

lemma rationalLT_trichotomy {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    x = y ∨ rationalLT x y ∨ rationalLT y x := by
  let d : V := rationalAdd y (rationalNeg x)
  have hnegx : rationalNeg x ∈ (rationals : V) :=
    rationalNeg_mem_rationals (V := V) hx
  have hd : d ∈ (rationals : V) := by
    dsimp [d]
    exact rationalAdd_mem_rationals (V := V) hy hnegx
  have hltxy : rationalLT x y ↔ rationalPos d := by
    dsimp [d]
    simpa [rationalLT] using (rationalGT_iff_pos_add_neg (V := V) hy hx)
  rcases rationalPos_zero_neg_trichotomy (V := V) hd with hdPos | hdZero | hdNeg
  · exact Or.inr <| Or.inl <| hltxy.2 hdPos
  · left
    have hEqAdd : d = rationalAdd x (rationalNeg x) := by
      rw [hdZero, rationalAdd_right_neg (V := V) hx]
    exact (rationalAdd_right_cancel (V := V) hy hx hnegx (by simpa [d] using hEqAdd)).symm
  · exact Or.inr <| Or.inr <| by
      have hdNegEq : rationalNeg d = rationalAdd x (rationalNeg y) := by
        dsimp [d]
        rw [rationalNeg_add (V := V) hy hnegx]
        rw [rationalNeg_neg (V := V) hx]
        rw [rationalAdd_comm (V := V) (rationalNeg_mem_rationals (V := V) hy) hx]
      have hPosDiff : rationalPos (rationalAdd x (rationalNeg y)) := by
        simpa [hdNegEq] using hdNeg
      simpa [rationalLT] using
        (rationalGT_iff_pos_add_neg (V := V) hx hy).2 hPosDiff

lemma rationalLE_total {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalLE x y ∨ rationalLE y x := by
  rcases rationalLT_trichotomy (V := V) hx hy with (hEq | hLt | hGt)
  · exact Or.inl ⟨hx, hy, Or.inl hEq⟩
  · exact Or.inl (rationalLE_of_rationalLT (V := V) hLt)
  · exact Or.inr (rationalLE_of_rationalLT (V := V) hGt)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma two_ne_zero : (2 : V) ≠ (0 : V) := by
  intro h
  have h1 : (1 : V) ∈ (2 : V) := by simp
  rw [h] at h1
  exact not_mem_empty h1

lemma integerOfNat_two_ne_zero :
    integerOfNat (2 : V) ≠ integerOfNat (0 : V) := by
  exact integerOfNat_ne_zero (V := V) two_mem_ω (two_ne_zero (V := V))

lemma cardAdd_one_one : cardAdd (1 : V) (1 : V) = (2 : V) := by
  let ao : Ordinal V := ⟨(1 : V), IsOrdinal.of_mem one_mem_ω⟩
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
    cardAdd (1 : V) (1 : V) = Ordinal.addValue ao ⟨(1 : V), IsOrdinal.of_mem one_mem_ω⟩ := by
      rw [cardAdd_eq_addValue_of_mem_ω (V := V) one_mem_ω one_mem_ω]
    _ = Ordinal.addValue ao ⟨succ (0 : V), IsOrdinal.of_mem (ω_succ_closed zero_mem_ω)⟩ := by
      rw [hone]
    _ = Ordinal.addValue ao (⊥ : Ordinal V).succ := by
      rw [hsucc0]
    _ = succ (Ordinal.addValue ao ⊥) := by
      simp
    _ = succ (1 : V) := by
      simp [ao]
    _ = (2 : V) := by
      rfl

/-- The rational number `1 / 2`. -/
noncomputable def rationalHalf : V :=
  rationalMk (integerOfNat (1 : V)) (integerOfNat (2 : V))

lemma rationalHalf_mem_rationals :
    rationalHalf ∈ (rationals : V) := by
  simpa [rationalHalf] using
    (rationalMk_mem_rationals (V := V)
      (integerOfNat_mem_integers (V := V) one_mem_ω)
      (integerOfNat_mem_integers (V := V) two_mem_ω)
      (integerOfNat_two_ne_zero (V := V)))

lemma rationalHalf_pos :
    rationalPos (rationalHalf : V) := by
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h2Int : integerOfNat (2 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) two_mem_ω
  have h12 : integerLE (integerOfNat (1 : V)) (integerOfNat (2 : V)) := by
    exact (integerOfNat_le_iff (V := V) one_mem_ω two_mem_ω).2 <|
      one_subset_of_ne_zero_mem_ω (V := V) two_mem_ω (two_ne_zero (V := V))
  simpa [rationalHalf] using
    (rationalPos_of_pos_rep (V := V)
      h1Int h2Int
      (integerLE_refl (V := V) h1Int)
      h12)

lemma rationalHalf_add_self :
    rationalAdd rationalHalf rationalHalf = rationalOfNat (1 : V) := by
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h2Int : integerOfNat (2 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) two_mem_ω
  have h20 : integerOfNat (2 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_two_ne_zero (V := V)
  have hAdd :
      integerAdd (integerOfNat (1 : V)) (integerOfNat (1 : V)) = integerOfNat (2 : V) := by
    rw [integerAdd_integerOfNat (V := V) one_mem_ω one_mem_ω]
    exact congrArg integerOfNat (cardAdd_one_one (V := V))
  have hScale :
      rationalOfNat (1 : V) = rationalMk (integerOfNat (2 : V)) (integerOfNat (2 : V)) := by
    simpa [rationalOfNat,
      integerMul_integerOfNat (V := V) one_mem_ω two_mem_ω,
      cardMul_one_left_of_mem_ω (V := V) two_mem_ω] using
        (rationalMk_scale (V := V) h1Int h1Int h2Int
          (integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero) h20)
  rw [show rationalHalf = rationalMk (integerOfNat (1 : V)) (integerOfNat (2 : V)) by
    rfl]
  rw [rationalAdd_eq_same_den (V := V) h1Int h1Int h2Int h20]
  rw [hAdd]
  exact hScale.symm

/-- The midpoint of two rationals, written as `(x + y) / 2`. -/
noncomputable def rationalMid (x y : V) : V :=
  rationalMul (rationalAdd x y) rationalHalf

lemma rationalMid_mem_rationals {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMid x y ∈ (rationals : V) := by
  simpa [rationalMid] using
    (rationalMul_mem_rationals (V := V)
      (rationalAdd_mem_rationals (V := V) hx hy)
      (rationalHalf_mem_rationals (V := V)))

lemma rationalMid_eq {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMid x y =
      rationalAdd (rationalMul x rationalHalf) (rationalMul y rationalHalf) := by
  simpa [rationalMid] using
    (rationalMul_distrib_right (V := V) hx hy (rationalHalf_mem_rationals (V := V)))

lemma rationalLT_mid_left {x y : V}
    (hxy : rationalLT x y) :
    rationalLT x (rationalMid x y) := by
  have hx : x ∈ (rationals : V) := rationalLT_mem_left (V := V) hxy
  have hy : y ∈ (rationals : V) := rationalLT_mem_right (V := V) hxy
  let xh : V := rationalMul x rationalHalf
  let yh : V := rationalMul y rationalHalf
  have hxh : xh ∈ (rationals : V) := by
    dsimp [xh]
    exact rationalMul_mem_rationals (V := V) hx (rationalHalf_mem_rationals (V := V))
  have hyh : yh ∈ (rationals : V) := by
    dsimp [yh]
    exact rationalMul_mem_rationals (V := V) hy (rationalHalf_mem_rationals (V := V))
  have hxyh : rationalLT xh yh := by
    dsimp [xh, yh]
    exact rationalLT_mul_right_of_pos (V := V) hxy (rationalHalf_pos (V := V))
  have hxEq : x = rationalAdd xh xh := by
    calc
      x = rationalMul x (rationalOfNat (1 : V)) := by
            symm
            exact rationalMul_one_right (V := V) hx
      _ = rationalMul x (rationalAdd rationalHalf rationalHalf) := by
            rw [← rationalHalf_add_self (V := V)]
      _ = rationalAdd xh xh := by
            dsimp [xh]
            exact rationalMul_distrib_left (V := V) hx
              (rationalHalf_mem_rationals (V := V))
              (rationalHalf_mem_rationals (V := V))
  have hmEq : rationalMid x y = rationalAdd xh yh := by
    dsimp [xh, yh]
    exact rationalMid_eq (V := V) hx hy
  have hLt : rationalLT (rationalAdd xh xh) (rationalAdd xh yh) := by
    exact rationalLT_add_left (V := V) hxh hxyh
  rw [hmEq]
  exact hxEq ▸ hLt

lemma rationalMid_lt_right {x y : V}
    (hxy : rationalLT x y) :
    rationalLT (rationalMid x y) y := by
  have hx : x ∈ (rationals : V) := rationalLT_mem_left (V := V) hxy
  have hy : y ∈ (rationals : V) := rationalLT_mem_right (V := V) hxy
  let xh : V := rationalMul x rationalHalf
  let yh : V := rationalMul y rationalHalf
  have hxh : xh ∈ (rationals : V) := by
    dsimp [xh]
    exact rationalMul_mem_rationals (V := V) hx (rationalHalf_mem_rationals (V := V))
  have hyh : yh ∈ (rationals : V) := by
    dsimp [yh]
    exact rationalMul_mem_rationals (V := V) hy (rationalHalf_mem_rationals (V := V))
  have hxyh : rationalLT xh yh := by
    dsimp [xh, yh]
    exact rationalLT_mul_right_of_pos (V := V) hxy (rationalHalf_pos (V := V))
  have hyEq : y = rationalAdd yh yh := by
    calc
      y = rationalMul y (rationalOfNat (1 : V)) := by
            symm
            exact rationalMul_one_right (V := V) hy
      _ = rationalMul y (rationalAdd rationalHalf rationalHalf) := by
            rw [← rationalHalf_add_self (V := V)]
      _ = rationalAdd yh yh := by
            dsimp [yh]
            exact rationalMul_distrib_left (V := V) hy
              (rationalHalf_mem_rationals (V := V))
              (rationalHalf_mem_rationals (V := V))
  have hmEq : rationalMid x y = rationalAdd xh yh := by
    dsimp [xh, yh]
    exact rationalMid_eq (V := V) hx hy
  have hLt : rationalLT (rationalAdd xh yh) (rationalAdd yh yh) := by
    exact rationalLT_add_right (V := V) hxyh hyh
  rw [hmEq]
  exact hyEq ▸ hLt

lemma rationalMid_between {x y : V}
    (hxy : rationalLT x y) :
    rationalLT x (rationalMid x y) ∧ rationalLT (rationalMid x y) y := by
  exact ⟨rationalLT_mid_left (V := V) hxy, rationalMid_lt_right (V := V) hxy⟩

lemma exists_rational_between {x y : V}
    (hxy : rationalLT x y) :
    ∃ z ∈ (rationals : V), rationalLT x z ∧ rationalLT z y := by
  refine ⟨rationalMid x y,
    rationalMid_mem_rationals (V := V)
      (rationalLT_mem_left (V := V) hxy)
      (rationalLT_mem_right (V := V) hxy),
    rationalLT_mid_left (V := V) hxy,
    rationalMid_lt_right (V := V) hxy⟩

end LO.FirstOrder.SetTheory
