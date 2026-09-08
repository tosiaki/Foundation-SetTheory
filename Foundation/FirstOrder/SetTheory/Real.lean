module

public import Foundation.FirstOrder.SetTheory.Rational

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A lower Dedekind cut of the rationals. -/
def IsRealCut (A : V) : Prop :=
  A ⊆ (rationals : V) ∧
  (∃ p : V, p ∈ A) ∧
  (∃ q : V, q ∈ (rationals : V) ∧ q ∉ A) ∧
  (∀ p : V, p ∈ A → ∀ q : V, q ∈ (rationals : V) → rationalLT q p → q ∈ A) ∧
  (∀ p : V, p ∈ A → ∃ q : V, q ∈ A ∧ rationalLT p q)

instance IsRealCut.definable : ℒₛₑₜ-predicate[V] IsRealCut := by
  change ℒₛₑₜ-predicate[V] (fun A ↦
    A ⊆ (rationals : V) ∧
    (∃ p : V, p ∈ A) ∧
    (∃ q : V, q ∈ (rationals : V) ∧ q ∉ A) ∧
    (∀ p : V, p ∈ A → ∀ q : V, q ∈ (rationals : V) → rationalLT q p → q ∈ A) ∧
    (∀ p : V, p ∈ A → ∃ q : V, q ∈ A ∧ rationalLT p q))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsRealCut.subset_rationals {A : V} (hA : IsRealCut A) :
    A ⊆ (rationals : V) := hA.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsRealCut.exists_mem {A : V} (hA : IsRealCut A) :
    ∃ p : V, p ∈ A := hA.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsRealCut.exists_not_mem {A : V} (hA : IsRealCut A) :
    ∃ q : V, q ∈ (rationals : V) ∧ q ∉ A := hA.2.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsRealCut.lower {A : V} (hA : IsRealCut A) {p q : V}
    (hp : p ∈ A) (hqRat : q ∈ (rationals : V)) (hqp : rationalLT q p) :
    q ∈ A := hA.2.2.2.1 p hp q hqRat hqp

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsRealCut.noMax {A : V} (hA : IsRealCut A) {p : V} (hp : p ∈ A) :
    ∃ q : V, q ∈ A ∧ rationalLT p q := hA.2.2.2.2 p hp

/-- The set of Dedekind lower cuts of the rationals. -/
noncomputable def reals : V :=
  {A ∈ ℘ (rationals : V) ; IsRealCut A}

@[definability] instance reals.definable :
    ℒₛₑₜ-predicate[V] (· = reals) := by
  change ℒₛₑₜ-predicate[V] (· = {A ∈ ℘ (rationals : V) ; IsRealCut A})
  definability

instance mem_reals.definable : ℒₛₑₜ-predicate[V] (fun x ↦ x ∈ (reals : V)) := by
  change ℒₛₑₜ-predicate[V] (fun x ↦ x ∈ ({A ∈ ℘ (rationals : V) ; IsRealCut A} : V))
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_reals_iff {A : V} :
    A ∈ (reals : V) ↔ IsRealCut A := by
  constructor
  · intro hA
    exact (mem_sep_iff.mp hA).2
  · intro hA
    refine mem_sep_iff.mpr ⟨?_, hA⟩
    simpa [mem_power_iff] using hA.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma subset_rationals_of_mem_reals {A : V} (hA : A ∈ (reals : V)) :
    A ⊆ (rationals : V) :=
  (mem_reals_iff (V := V)).1 hA |>.subset_rationals

omit [V ⊧ₘ* 𝗭𝗙] in
lemma exists_mem_of_mem_reals {A : V} (hA : A ∈ (reals : V)) :
    ∃ p : V, p ∈ A :=
  (mem_reals_iff (V := V)).1 hA |>.exists_mem

omit [V ⊧ₘ* 𝗭𝗙] in
lemma exists_not_mem_of_mem_reals {A : V} (hA : A ∈ (reals : V)) :
    ∃ q : V, q ∈ (rationals : V) ∧ q ∉ A :=
  (mem_reals_iff (V := V)).1 hA |>.exists_not_mem

def realLE (x y : V) : Prop :=
  x ∈ (reals : V) ∧ y ∈ (reals : V) ∧ x ⊆ y

instance realLE.definable : ℒₛₑₜ-relation[V] realLE := by
  change ℒₛₑₜ-relation[V] (fun x y ↦ x ∈ (reals : V) ∧ y ∈ (reals : V) ∧ x ⊆ y)
  definability

def realLT (x y : V) : Prop :=
  x ∈ (reals : V) ∧ y ∈ (reals : V) ∧ x ⊊ y

instance realLT.definable : ℒₛₑₜ-relation[V] realLT := by
  change ℒₛₑₜ-relation[V] (fun x y ↦ x ∈ (reals : V) ∧ y ∈ (reals : V) ∧ x ⊊ y)
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLE_refl {x : V} (hx : x ∈ (reals : V)) :
    realLE x x := by
  exact ⟨hx, hx, by intro z hz; exact hz⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_mem_left {x y : V} (hxy : realLT x y) :
    x ∈ (reals : V) := hxy.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_mem_right {x y : V} (hxy : realLT x y) :
    y ∈ (reals : V) := hxy.2.1

noncomputable def realOfRational (q : V) : V :=
  {p ∈ (rationals : V) ; rationalLT p q}

instance realOfRational.definable : ℒₛₑₜ-function₁[V] realOfRational := by
  have hBody : ℒₛₑₜ-relation₃[V] (fun p z q ↦
      p ∈ z ↔ p ∈ (rationals : V) ∧ rationalLT p q) := by
    definability
  have hRdef : ℒₛₑₜ-relation[V] (fun z q ↦
      ∀ p : V, p ∈ z ↔ p ∈ (rationals : V) ∧ rationalLT p q) :=
    Language.Definable.all hBody
  have hEq : (fun z q ↦ z = realOfRational q) =
      (fun z q ↦ ∀ p : V, p ∈ z ↔ p ∈ (rationals : V) ∧ rationalLT p q) := by
    funext z q
    exact propext (by simp [realOfRational, mem_ext_iff])
  show ℒₛₑₜ-relation[V] (fun z q ↦ z = realOfRational q)
  exact hEq ▸ hRdef

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realOfRational_iff {p q : V} :
    p ∈ realOfRational q ↔ p ∈ (rationals : V) ∧ rationalLT p q := by
  simp [realOfRational]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realOfRational_subset_rationals (q : V) :
    realOfRational q ⊆ (rationals : V) := by
  intro p hp
  exact (mem_realOfRational_iff (V := V)).1 hp |>.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realOfRational_eq_empty_of_not_mem_rationals {q : V}
    (hq : q ∉ (rationals : V)) :
    realOfRational q = ∅ := by
  ext p
  constructor
  · intro hp
    exfalso
    exact hq (rationalLT_mem_right (V := V) ((mem_realOfRational_iff (V := V)).1 hp).2)
  · intro hp
    simp at hp

lemma exists_rational_lt {q : V} (hq : q ∈ (rationals : V)) :
    ∃ p : V, p ∈ (rationals : V) ∧ rationalLT p q := by
  let oneQ : V := rationalOfNat (1 : V)
  let p : V := rationalAdd q (rationalNeg oneQ)
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have hOneRat : oneQ ∈ (rationals : V) := by
    dsimp [oneQ]
    exact rationalOfNat_mem_rationals (V := V) one_mem_ω
  have hnegOneRat : rationalNeg oneQ ∈ (rationals : V) :=
    rationalNeg_mem_rationals (V := V) hOneRat
  have hpRat : p ∈ (rationals : V) := by
    dsimp [p]
    exact rationalAdd_mem_rationals (V := V) hq hnegOneRat
  have hOnePos : rationalPos oneQ := by
    dsimp [oneQ]
    simpa [rationalOfNat] using
      (rationalPos_of_pos_rep (V := V) h1Int h1Int
        (integerLE_refl (V := V) h1Int)
        (integerLE_refl (V := V) h1Int))
  have hpq : rationalLT p q := by
    change rationalGT q p
    refine ⟨hq, hpRat, oneQ, hOnePos, ?_⟩
    dsimp [p]
    symm
    calc
      rationalAdd (rationalAdd q (rationalNeg oneQ)) oneQ
          = rationalAdd q (rationalAdd (rationalNeg oneQ) oneQ) := by
              rw [rationalAdd_assoc (V := V) hq hnegOneRat hOneRat]
      _ = rationalAdd q (rationalOfNat (0 : V)) := by
            rw [rationalAdd_left_neg (V := V) hOneRat]
      _ = q := by
            rw [rationalAdd_zero_right (V := V) hq]
  exact ⟨p, hpRat, hpq⟩

lemma realOfRational_mem_reals {q : V} (hq : q ∈ (rationals : V)) :
    realOfRational q ∈ (reals : V) := by
  rw [mem_reals_iff (V := V)]
  refine ⟨realOfRational_subset_rationals (V := V) q, ?_, ?_, ?_, ?_⟩
  · let oneQ : V := rationalOfNat (1 : V)
    let p : V := rationalAdd q (rationalNeg oneQ)
    have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
      integerOfNat_mem_integers (V := V) one_mem_ω
    have hOneRat : oneQ ∈ (rationals : V) := by
      dsimp [oneQ]
      exact rationalOfNat_mem_rationals (V := V) one_mem_ω
    have hnegOneRat : rationalNeg oneQ ∈ (rationals : V) :=
      rationalNeg_mem_rationals (V := V) hOneRat
    have hpRat : p ∈ (rationals : V) := by
      dsimp [p]
      exact rationalAdd_mem_rationals (V := V) hq hnegOneRat
    have hOnePos : rationalPos oneQ := by
      dsimp [oneQ]
      simpa [rationalOfNat] using
        (rationalPos_of_pos_rep (V := V) h1Int h1Int
          (integerLE_refl (V := V) h1Int)
          (integerLE_refl (V := V) h1Int))
    have hpq : rationalLT p q := by
      change rationalGT q p
      refine ⟨hq, hpRat, oneQ, hOnePos, ?_⟩
      dsimp [p]
      symm
      calc
        rationalAdd (rationalAdd q (rationalNeg oneQ)) oneQ
            = rationalAdd q (rationalAdd (rationalNeg oneQ) oneQ) := by
                rw [rationalAdd_assoc (V := V) hq hnegOneRat hOneRat]
        _ = rationalAdd q (rationalOfNat (0 : V)) := by
              rw [rationalAdd_left_neg (V := V) hOneRat]
        _ = q := by
              rw [rationalAdd_zero_right (V := V) hq]
    exact ⟨p, (mem_realOfRational_iff (V := V)).2 ⟨hpRat, hpq⟩⟩
  · refine ⟨q, hq, ?_⟩
    intro hqMem
    have hqq : rationalLT q q := ((mem_realOfRational_iff (V := V)).1 hqMem).2
    exact (rationalLT_asymm (V := V) hqq) hqq
  · intro p hp r hrRat hrp
    have hpq : rationalLT p q := ((mem_realOfRational_iff (V := V)).1 hp).2
    exact (mem_realOfRational_iff (V := V)).2 ⟨hrRat, rationalLT_trans (V := V) hrp hpq⟩
  · intro p hp
    have hpq : rationalLT p q := ((mem_realOfRational_iff (V := V)).1 hp).2
    rcases exists_rational_between (V := V) hpq with ⟨r, hrRat, hpr, hrq⟩
    exact ⟨r, (mem_realOfRational_iff (V := V)).2 ⟨hrRat, hrq⟩, hpr⟩

lemma realOfRational_le_iff {p q : V}
    (hp : p ∈ (rationals : V)) (hq : q ∈ (rationals : V)) :
    realLE (realOfRational p) (realOfRational q) ↔ rationalLE p q := by
  constructor
  · intro hpqReal
    rcases rationalLT_trichotomy (V := V) hp hq with hEq | hpq | hqp
    · exact ⟨hp, hq, Or.inl hEq⟩
    · exact rationalLE_of_rationalLT (V := V) hpq
    · have hsubset : realOfRational p ⊆ realOfRational q := hpqReal.2.2
      have hqInP : q ∈ realOfRational p := by
        exact (mem_realOfRational_iff (V := V)).2 ⟨hq, hqp⟩
      have hqInQ : q ∈ realOfRational q := hsubset q hqInP
      have hqq : rationalLT q q := ((mem_realOfRational_iff (V := V)).1 hqInQ).2
      exact False.elim ((rationalLT_asymm (V := V) hqq) hqq)
  · intro hpq
    refine ⟨realOfRational_mem_reals (V := V) hp, realOfRational_mem_reals (V := V) hq, ?_⟩
    intro r hr
    rcases (mem_realOfRational_iff (V := V)).1 hr with ⟨hrRat, hrp⟩
    refine (mem_realOfRational_iff (V := V)).2 ⟨hrRat, ?_⟩
    rcases hpq with ⟨_, _, hEq | hLt⟩
    · simpa [hEq] using hrp
    · exact rationalLT_trans (V := V) hrp hLt

lemma realOfRational_lt_iff {p q : V}
    (hp : p ∈ (rationals : V)) (hq : q ∈ (rationals : V)) :
    realLT (realOfRational p) (realOfRational q) ↔ rationalLT p q := by
  constructor
  · intro hpqReal
    have hle : realLE (realOfRational p) (realOfRational q) := by
      exact ⟨hpqReal.1, hpqReal.2.1, (SSubset.iff.mp hpqReal.2.2).1⟩
    have hpqLE : rationalLE p q := (realOfRational_le_iff (V := V) hp hq).1 hle
    rcases SSubset.exists_not_mem hpqReal.2.2 with ⟨z, hzInQ, hzNotInP⟩
    have hpqNe : p ≠ q := by
      intro hEq
      rw [hEq] at hzNotInP
      exact hzNotInP hzInQ
    exact rationalLT_of_rationalLE_of_ne (V := V) hpqLE hpqNe
  · intro hpq
    have hle : realLE (realOfRational p) (realOfRational q) :=
      (realOfRational_le_iff (V := V) hp hq).2 (rationalLE_of_rationalLT (V := V) hpq)
    have hpInQ : p ∈ realOfRational q := by
      exact (mem_realOfRational_iff (V := V)).2 ⟨hp, hpq⟩
    have hpNotInP : p ∉ realOfRational p := by
      intro hpInP
      have hpp : rationalLT p p := ((mem_realOfRational_iff (V := V)).1 hpInP).2
      exact (rationalLT_asymm (V := V) hpp) hpp
    refine ⟨hle.1, hle.2.1, ?_⟩
    exact SSubset.of_subset_of_not_mem_of_mem hle.2.2 hpNotInP hpInQ

lemma realOfRational_eq_iff {p q : V}
    (hp : p ∈ (rationals : V)) (hq : q ∈ (rationals : V)) :
    realOfRational p = realOfRational q ↔ p = q := by
  constructor
  · intro hpqEq
    have hpqLE : rationalLE p q := by
      apply (realOfRational_le_iff (V := V) hp hq).1
      refine ⟨realOfRational_mem_reals (V := V) hp, realOfRational_mem_reals (V := V) hq, ?_⟩
      intro r hr
      rw [hpqEq] at hr
      exact hr
    have hqpLE : rationalLE q p := by
      apply (realOfRational_le_iff (V := V) hq hp).1
      rw [hpqEq]
      exact realLE_refl (V := V) (realOfRational_mem_reals (V := V) hq)
    exact rationalLE_antisymm (V := V) hpqLE hqpLE
  · intro hpqEq
    rw [hpqEq]

lemma realOfRational_injective {p q : V}
    (hp : p ∈ (rationals : V)) (hq : q ∈ (rationals : V))
    (hpqEq : realOfRational p = realOfRational q) :
    p = q :=
  (realOfRational_eq_iff (V := V) hp hq).1 hpqEq

instance integerMk.definable : ℒₛₑₜ-function₂[V] integerMk := by
  change ℒₛₑₜ-function₂[V] (fun a b : V ↦ eqClass integerRel integerRep ⟨a, b⟩ₖ)
  definability

instance integerOfNat.definable : ℒₛₑₜ-function₁[V] integerOfNat := by
  change ℒₛₑₜ-function₁[V] (fun n : V ↦ integerMk n (0 : V))
  definability

instance rationalOfNat.definable : ℒₛₑₜ-function₁[V] rationalOfNat := by
  change ℒₛₑₜ-function₁[V] (fun n : V ↦ rationalMk (integerOfNat n) (integerOfNat (1 : V)))
  definability

noncomputable def realOfNat (n : V) : V :=
  realOfRational (rationalOfNat n)

instance realOfNat.definable : ℒₛₑₜ-function₁[V] realOfNat := by
  change ℒₛₑₜ-function₁[V] (fun n : V ↦ realOfRational (rationalOfNat n))
  definability

lemma realOfNat_mem_reals {n : V} (hnω : n ∈ (ω : V)) :
    realOfNat n ∈ (reals : V) := by
  exact realOfRational_mem_reals (V := V)
    (rationalOfNat_mem_rationals (V := V) hnω)

noncomputable def realAdd (x y : V) : V :=
  {p ∈ (rationals : V) ; ∃ a : V, a ∈ x ∧ ∃ b : V, b ∈ y ∧ rationalLT p (rationalAdd a b)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realAdd_iff {p x y : V} :
    p ∈ realAdd x y ↔
      p ∈ (rationals : V) ∧ ∃ a : V, a ∈ x ∧ ∃ b : V, b ∈ y ∧ rationalLT p (rationalAdd a b) := by
  simp [realAdd]

instance realAdd.definable : ℒₛₑₜ-function₂[V] realAdd := by
  have hBody : ℒₛₑₜ-relation₄[V] (fun p z x y : V ↦
      p ∈ z ↔
        p ∈ (rationals : V) ∧
          ∃ a : V, a ∈ x ∧ ∃ b : V, b ∈ y ∧ rationalLT p (rationalAdd a b)) := by
    definability
  have hRdef : ℒₛₑₜ-relation₃[V] (fun z x y : V ↦
      ∀ p : V, p ∈ z ↔
        p ∈ (rationals : V) ∧
          ∃ a : V, a ∈ x ∧ ∃ b : V, b ∈ y ∧ rationalLT p (rationalAdd a b)) :=
    Language.Definable.all hBody
  have hEq : (fun z x y : V ↦ z = realAdd x y) =
      (fun z x y : V ↦ ∀ p : V, p ∈ z ↔
        p ∈ (rationals : V) ∧
          ∃ a : V, a ∈ x ∧ ∃ b : V, b ∈ y ∧ rationalLT p (rationalAdd a b)) := by
    funext z x y
    exact propext <| by
      constructor
      · intro hz p
        rw [hz]
        exact mem_realAdd_iff (V := V) (p := p) (x := x) (y := y)
      · intro hz
        ext p
        exact (hz p).trans (mem_realAdd_iff (V := V) (p := p) (x := x) (y := y)).symm
  show ℒₛₑₜ-relation₃[V] (fun z x y : V ↦ z = realAdd x y)
  exact hEq ▸ hRdef

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realAdd_subset_rationals (x y : V) :
    realAdd x y ⊆ (rationals : V) := by
  intro p hp
  exact (mem_realAdd_iff (V := V)).1 hp |>.1

lemma IsRealCut.lt_of_mem_of_not_mem {A : V} (hA : IsRealCut A) {p q : V}
    (hp : p ∈ A) (hqRat : q ∈ (rationals : V)) (hqNot : q ∉ A) :
    rationalLT p q := by
  have hpRat : p ∈ (rationals : V) := hA.subset_rationals p hp
  rcases rationalLT_trichotomy (V := V) hpRat hqRat with hEq | hpq | hqp
  · exact False.elim (hqNot (hEq ▸ hp))
  · exact hpq
  · exact False.elim (hqNot (hA.lower hp hqRat hqp))

lemma rationalLT_of_mem_of_not_mem_of_mem_reals {x : V} (hx : x ∈ (reals : V))
    {p q : V} (hp : p ∈ x) (hqRat : q ∈ (rationals : V)) (hqNot : q ∉ x) :
    rationalLT p q :=
  (mem_reals_iff (V := V)).1 hx |>.lt_of_mem_of_not_mem hp hqRat hqNot

lemma realAdd_mem_reals {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd x y ∈ (reals : V) := by
  rw [mem_reals_iff (V := V)]
  refine ⟨realAdd_subset_rationals (V := V) x y, ?_, ?_, ?_, ?_⟩
  · rcases exists_mem_of_mem_reals (V := V) hx with ⟨a, ha⟩
    rcases exists_mem_of_mem_reals (V := V) hy with ⟨b, hb⟩
    rcases (mem_reals_iff (V := V)).1 hy |>.noMax hb with ⟨b', hb', hbb'⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
    have hb'Rat : b' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b' hb'
    refine ⟨rationalAdd a b, ?_⟩
    exact (mem_realAdd_iff (V := V)).2
      ⟨rationalAdd_mem_rationals (V := V) haRat hbRat,
        a, ha, b', hb',
        rationalLT_add_left (V := V) haRat hbb'⟩
  · rcases exists_not_mem_of_mem_reals (V := V) hx with ⟨qx, hqxRat, hqxNot⟩
    rcases exists_not_mem_of_mem_reals (V := V) hy with ⟨qy, hqyRat, hqyNot⟩
    refine ⟨rationalAdd qx qy, rationalAdd_mem_rationals (V := V) hqxRat hqyRat, ?_⟩
    intro hxy
    rcases (mem_realAdd_iff (V := V)).1 hxy with ⟨_, a, ha, b, hb, hxyLt⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
    have haqx : rationalLT a qx :=
      rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha hqxRat hqxNot
    have hbqy : rationalLT b qy :=
      rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hy hb hqyRat hqyNot
    have habqx : rationalLT (rationalAdd a b) (rationalAdd qx b) :=
      rationalLT_add_right (V := V) haqx hbRat
    have hqxby : rationalLT (rationalAdd qx b) (rationalAdd qx qy) :=
      rationalLT_add_left (V := V) hqxRat hbqy
    have habqxy : rationalLT (rationalAdd a b) (rationalAdd qx qy) :=
      rationalLT_trans (V := V) habqx hqxby
    exact (rationalLT_asymm (V := V) hxyLt) habqxy
  · intro p hp r hrRat hrp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨_, a, ha, b, hb, hpab⟩
    exact (mem_realAdd_iff (V := V)).2
      ⟨hrRat, a, ha, b, hb, rationalLT_trans (V := V) hrp hpab⟩
  · intro p hp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨_, a, ha, b, hb, hpab⟩
    rcases exists_rational_between (V := V) hpab with ⟨r, hrRat, hpr, hrab⟩
    exact ⟨r, (mem_realAdd_iff (V := V)).2 ⟨hrRat, a, ha, b, hb, hrab⟩, hpr⟩

lemma realAdd_comm {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd x y = realAdd y x := by
  ext p
  constructor
  · intro hp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, a, ha, b, hb, hpab⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
    exact (mem_realAdd_iff (V := V)).2
      ⟨hpRat, b, hb, a, ha, by simpa [rationalAdd_comm (V := V) haRat hbRat] using hpab⟩
  · intro hp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, b, hb, a, ha, hpba⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
    exact (mem_realAdd_iff (V := V)).2
      ⟨hpRat, a, ha, b, hb, by simpa [rationalAdd_comm (V := V) hbRat haRat] using hpba⟩

lemma realAdd_assoc {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V)) :
    realAdd (realAdd x y) z = realAdd x (realAdd y z) := by
  ext p
  constructor
  · intro hp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, u, hu, c, hc, hpuc⟩
    rcases (mem_realAdd_iff (V := V)).1 hu with ⟨huRat, a, ha, b, hb, huab⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
    have hcRat : c ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz c hc
    let d : V := rationalAdd b c
    have hdRat : d ∈ (rationals : V) := by
      dsimp [d]
      exact rationalAdd_mem_rationals (V := V) hbRat hcRat
    have hdIn : d ∈ realAdd y z := by
      rcases (mem_reals_iff (V := V)).1 hz |>.noMax hc with ⟨c', hc', hcc'⟩
      have hc'Rat : c' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz c' hc'
      refine (mem_realAdd_iff (V := V)).2 ⟨hdRat, b, hb, c', hc', ?_⟩
      dsimp [d]
      exact rationalLT_add_left (V := V) hbRat hcc'
    have huabc : rationalLT (rationalAdd u c) (rationalAdd a d) := by
      dsimp [d]
      simpa [rationalAdd_assoc (V := V) haRat hbRat hcRat] using
        (rationalLT_add_right (V := V) huab hcRat)
    have hpad : rationalLT p (rationalAdd a d) := by
      exact rationalLT_trans (V := V) hpuc huabc
    exact (mem_realAdd_iff (V := V)).2 ⟨hpRat, a, ha, d, hdIn, hpad⟩
  · intro hp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, a, ha, d, hd, hpad⟩
    rcases (mem_realAdd_iff (V := V)).1 hd with ⟨hdRat, b, hb, c, hc, hdbc⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
    have hcRat : c ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz c hc
    let e : V := rationalAdd a b
    have heRat : e ∈ (rationals : V) := by
      dsimp [e]
      exact rationalAdd_mem_rationals (V := V) haRat hbRat
    have heIn : e ∈ realAdd x y := by
      rcases (mem_reals_iff (V := V)).1 hx |>.noMax ha with ⟨a', ha', haa'⟩
      have ha'Rat : a' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a' ha'
      refine (mem_realAdd_iff (V := V)).2 ⟨heRat, a', ha', b, hb, ?_⟩
      dsimp [e]
      exact rationalLT_add_right (V := V) haa' hbRat
    have hpbc : rationalLT p (rationalAdd e c) := by
      dsimp [e] at *
      have h1 : rationalLT (rationalAdd a d) (rationalAdd a (rationalAdd b c)) :=
        rationalLT_add_left (V := V) haRat hdbc
      have h2 : rationalLT p (rationalAdd a (rationalAdd b c)) :=
        rationalLT_trans (V := V) hpad h1
      simpa [rationalAdd_assoc (V := V) haRat hbRat hcRat] using h2
    exact (mem_realAdd_iff (V := V)).2 ⟨hpRat, e, heIn, c, hc, hpbc⟩

lemma realAdd_realOfRational {p q : V}
    (hp : p ∈ (rationals : V)) (hq : q ∈ (rationals : V)) :
    realAdd (realOfRational p) (realOfRational q) = realOfRational (rationalAdd p q) := by
  ext r
  constructor
  · intro hr
    rcases (mem_realAdd_iff (V := V)).1 hr with ⟨hrRat, a, ha, b, hb, hrab⟩
    rcases (mem_realOfRational_iff (V := V)).1 ha with ⟨haRat, hap⟩
    rcases (mem_realOfRational_iff (V := V)).1 hb with ⟨hbRat, hbq⟩
    have habpb : rationalLT (rationalAdd a b) (rationalAdd p b) :=
      rationalLT_add_right (V := V) hap hbRat
    have hpbpq : rationalLT (rationalAdd p b) (rationalAdd p q) :=
      rationalLT_add_left (V := V) hp hbq
    exact (mem_realOfRational_iff (V := V)).2
      ⟨hrRat, rationalLT_trans (V := V) hrab (rationalLT_trans (V := V) habpb hpbpq)⟩
  · intro hr
    rcases (mem_realOfRational_iff (V := V)).1 hr with ⟨hrRat, hrpq⟩
    let d : V := rationalAdd r (rationalNeg q)
    have hnegq : rationalNeg q ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hq
    have hdRat : d ∈ (rationals : V) := by
      dsimp [d]
      exact rationalAdd_mem_rationals (V := V) hrRat hnegq
    have hdp : rationalLT d p := by
      have h : rationalLT (rationalAdd r (rationalNeg q))
          (rationalAdd (rationalAdd p q) (rationalNeg q)) :=
        rationalLT_add_right (V := V) hrpq hnegq
      have hsimpl : rationalAdd (rationalAdd p q) (rationalNeg q) = p := by
        calc
          rationalAdd (rationalAdd p q) (rationalNeg q)
              = rationalAdd p (rationalAdd q (rationalNeg q)) := by
                  rw [rationalAdd_assoc (V := V) hp hq hnegq]
          _ = rationalAdd p (rationalOfNat (0 : V)) := by
                rw [rationalAdd_right_neg (V := V) hq]
          _ = p := by
                rw [rationalAdd_zero_right (V := V) hp]
      simpa [d, hsimpl] using h
    rcases exists_rational_between (V := V) hdp with ⟨a, haRat, hda, hap⟩
    have ha : a ∈ realOfRational p := (mem_realOfRational_iff (V := V)).2 ⟨haRat, hap⟩
    let e : V := rationalAdd r (rationalNeg a)
    have hnega : rationalNeg a ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) haRat
    have heRat : e ∈ (rationals : V) := by
      dsimp [e]
      exact rationalAdd_mem_rationals (V := V) hrRat hnega
    have hraq : rationalLT r (rationalAdd a q) := by
      have h : rationalLT (rationalAdd d q) (rationalAdd a q) :=
        rationalLT_add_right (V := V) hda hq
      have hleft : rationalAdd d q = r := by
        calc
          rationalAdd d q = rationalAdd (rationalAdd r (rationalNeg q)) q := by
                rfl
          _ = rationalAdd r (rationalAdd (rationalNeg q) q) := by
                rw [rationalAdd_assoc (V := V) hrRat hnegq hq]
          _ = rationalAdd r (rationalOfNat (0 : V)) := by
                rw [rationalAdd_left_neg (V := V) hq]
          _ = r := by
                rw [rationalAdd_zero_right (V := V) hrRat]
      simpa [hleft] using h
    have heq : rationalLT e q := by
      have h : rationalLT (rationalAdd r (rationalNeg a))
          (rationalAdd (rationalAdd a q) (rationalNeg a)) :=
        rationalLT_add_right (V := V) hraq hnega
      have hsimpl : rationalAdd (rationalAdd a q) (rationalNeg a) = q := by
        calc
          rationalAdd (rationalAdd a q) (rationalNeg a)
              = rationalAdd a (rationalAdd q (rationalNeg a)) := by
                  rw [rationalAdd_assoc (V := V) haRat hq hnega]
          _ = rationalAdd a (rationalAdd (rationalNeg a) q) := by
                rw [rationalAdd_comm (V := V) hq hnega]
          _ = rationalAdd (rationalAdd a (rationalNeg a)) q := by
                rw [← rationalAdd_assoc (V := V) haRat hnega hq]
          _ = rationalAdd (rationalOfNat (0 : V)) q := by
                rw [rationalAdd_right_neg (V := V) haRat]
          _ = q := by
                rw [rationalAdd_zero_left (V := V) hq]
      simpa [e, hsimpl] using h
    rcases exists_rational_between (V := V) heq with ⟨b, hbRat, heb, hbq⟩
    have hb : b ∈ realOfRational q := (mem_realOfRational_iff (V := V)).2 ⟨hbRat, hbq⟩
    have hrba : rationalLT r (rationalAdd b a) := by
      have h : rationalLT (rationalAdd e a) (rationalAdd b a) :=
        rationalLT_add_right (V := V) heb haRat
      have hleft : rationalAdd e a = r := by
        calc
          rationalAdd e a = rationalAdd (rationalAdd r (rationalNeg a)) a := by
                rfl
          _ = rationalAdd r (rationalAdd (rationalNeg a) a) := by
                rw [rationalAdd_assoc (V := V) hrRat hnega haRat]
          _ = rationalAdd r (rationalOfNat (0 : V)) := by
                rw [rationalAdd_left_neg (V := V) haRat]
          _ = r := by
                rw [rationalAdd_zero_right (V := V) hrRat]
      simpa [hleft] using h
    exact (mem_realAdd_iff (V := V)).2
      ⟨hrRat, a, ha, b, hb, by
        simpa [rationalAdd_comm (V := V) hbRat haRat] using hrba⟩

noncomputable def realZero : V :=
  realOfRational (rationalOfNat (0 : V))

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realZero_iff {p : V} :
    p ∈ (realZero : V) ↔ p ∈ (rationals : V) ∧ rationalLT p (rationalOfNat (0 : V)) := by
  simp [realZero]

lemma realZero_mem_reals :
    realZero ∈ (reals : V) := by
  exact realOfRational_mem_reals (V := V)
    (rationalOfNat_mem_rationals (V := V) zero_mem_ω)

lemma realZero_le_realOfRational_iff {q : V} (hq : q ∈ (rationals : V)) :
    realLE realZero (realOfRational q) ↔ rationalLE (rationalOfNat (0 : V)) q := by
  simpa [realZero] using
    (realOfRational_le_iff (V := V)
      (rationalOfNat_mem_rationals (V := V) zero_mem_ω) hq)

lemma realAdd_zero_right {x : V} (hx : x ∈ (reals : V)) :
    realAdd x realZero = x := by
  ext p
  constructor
  · intro hp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, a, ha, b, hb, hpab⟩
    rcases (mem_realZero_iff (V := V)).1 hb with ⟨hbRat, hb0⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have haba : rationalLT (rationalAdd a b) a := by
      have h : rationalLT (rationalAdd a b) (rationalAdd a (rationalOfNat (0 : V))) :=
        rationalLT_add_left (V := V) haRat hb0
      simpa [rationalAdd_zero_right (V := V) haRat] using h
    exact (mem_reals_iff (V := V)).1 hx |>.lower ha hpRat
      (rationalLT_trans (V := V) hpab haba)
  · intro hp
    have hpRat : p ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx p hp
    rcases (mem_reals_iff (V := V)).1 hx |>.noMax hp with ⟨a, ha, hpa⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hnega : rationalNeg a ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) haRat
    let d : V := rationalAdd p (rationalNeg a)
    have hdRat : d ∈ (rationals : V) := by
      dsimp [d]
      exact rationalAdd_mem_rationals (V := V) hpRat hnega
    have hd0 : rationalLT d (rationalOfNat (0 : V)) := by
      have h : rationalLT (rationalAdd p (rationalNeg a)) (rationalAdd a (rationalNeg a)) :=
        rationalLT_add_right (V := V) hpa hnega
      simpa [d, rationalAdd_right_neg (V := V) haRat] using h
    rcases exists_rational_between (V := V) hd0 with ⟨b, hbRat, hdb, hb0⟩
    have hb : b ∈ realZero := (mem_realZero_iff (V := V)).2 ⟨hbRat, hb0⟩
    have hleft : rationalAdd a d = p := by
      dsimp [d]
      calc
        rationalAdd a (rationalAdd p (rationalNeg a))
            = rationalAdd (rationalAdd a p) (rationalNeg a) := by
                rw [← rationalAdd_assoc (V := V) haRat hpRat hnega]
        _ = rationalAdd (rationalAdd p a) (rationalNeg a) := by
              rw [rationalAdd_comm (V := V) haRat hpRat]
        _ = rationalAdd p (rationalAdd a (rationalNeg a)) := by
              rw [rationalAdd_assoc (V := V) hpRat haRat hnega]
        _ = rationalAdd p (rationalOfNat (0 : V)) := by
              rw [rationalAdd_right_neg (V := V) haRat]
        _ = p := by
              rw [rationalAdd_zero_right (V := V) hpRat]
    have hpb : rationalLT p (rationalAdd a b) := by
      have h : rationalLT (rationalAdd a d) (rationalAdd a b) :=
        rationalLT_add_left (V := V) haRat hdb
      simpa [hleft] using h
    exact (mem_realAdd_iff (V := V)).2 ⟨hpRat, a, ha, b, hb, hpb⟩

lemma realAdd_zero_left {x : V} (hx : x ∈ (reals : V)) :
    realAdd realZero x = x := by
  rw [realAdd_comm (V := V) realZero_mem_reals hx]
  exact realAdd_zero_right (V := V) hx

lemma rationalLT_neg_neg {x y : V} (hxy : rationalLT x y) :
    rationalLT (rationalNeg y) (rationalNeg x) := by
  have hx : x ∈ (rationals : V) := rationalLT_mem_left (V := V) hxy
  have hy : y ∈ (rationals : V) := rationalLT_mem_right (V := V) hxy
  have hnegx : rationalNeg x ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hx
  have hnegy : rationalNeg y ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hy
  have hPos : rationalPos (rationalAdd y (rationalNeg x)) :=
    (rationalGT_iff_pos_add_neg (V := V) hy hx).1 hxy
  have hPos' : rationalPos (rationalAdd (rationalNeg x) (rationalNeg (rationalNeg y))) := by
    simpa [rationalNeg_neg (V := V) hy,
      rationalAdd_comm (V := V) hy hnegx] using hPos
  simpa [rationalLT] using
    (rationalGT_iff_pos_add_neg (V := V) hnegx hnegy).2 hPos'

noncomputable def realNeg (x : V) : V :=
  {p ∈ (rationals : V) ; ∃ q : V, q ∈ (rationals : V) ∧ q ∉ x ∧ rationalLT p (rationalNeg q)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realNeg_iff {p x : V} :
    p ∈ realNeg x ↔
      p ∈ (rationals : V) ∧
        ∃ q : V, q ∈ (rationals : V) ∧ q ∉ x ∧ rationalLT p (rationalNeg q) := by
  simp [realNeg]

instance realNeg.definable : ℒₛₑₜ-function₁[V] realNeg := by
  have hBody : ℒₛₑₜ-relation₃[V] (fun p z x : V ↦
      p ∈ z ↔
        p ∈ (rationals : V) ∧
          ∃ q : V, q ∈ (rationals : V) ∧ q ∉ x ∧ rationalLT p (rationalNeg q)) := by
    definability
  have hRdef : ℒₛₑₜ-relation[V] (fun z x : V ↦
      ∀ p : V, p ∈ z ↔
        p ∈ (rationals : V) ∧
          ∃ q : V, q ∈ (rationals : V) ∧ q ∉ x ∧ rationalLT p (rationalNeg q)) :=
    Language.Definable.all hBody
  have hEq : (fun z x : V ↦ z = realNeg x) =
      (fun z x : V ↦ ∀ p : V, p ∈ z ↔
        p ∈ (rationals : V) ∧
          ∃ q : V, q ∈ (rationals : V) ∧ q ∉ x ∧ rationalLT p (rationalNeg q)) := by
    funext z x
    exact propext <| by
      constructor
      · intro hz p
        rw [hz]
        exact mem_realNeg_iff (V := V) (p := p) (x := x)
      · intro hz
        ext p
        exact (hz p).trans (mem_realNeg_iff (V := V) (p := p) (x := x)).symm
  show ℒₛₑₜ-relation[V] (fun z x : V ↦ z = realNeg x)
  exact hEq ▸ hRdef

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realNeg_subset_rationals (x : V) :
    realNeg x ⊆ (rationals : V) := by
  intro p hp
  exact (mem_realNeg_iff (V := V)).1 hp |>.1

lemma realNeg_mem_reals {x : V} (hx : x ∈ (reals : V)) :
    realNeg x ∈ (reals : V) := by
  rw [mem_reals_iff (V := V)]
  refine ⟨realNeg_subset_rationals (V := V) x, ?_, ?_, ?_, ?_⟩
  · rcases exists_not_mem_of_mem_reals (V := V) hx with ⟨q, hqRat, hqNot⟩
    rcases exists_rational_lt (V := V) (rationalNeg_mem_rationals (V := V) hqRat) with
      ⟨p, hpRat, hpq⟩
    exact ⟨p, (mem_realNeg_iff (V := V)).2 ⟨hpRat, q, hqRat, hqNot, hpq⟩⟩
  · rcases exists_mem_of_mem_reals (V := V) hx with ⟨a, ha⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    refine ⟨rationalNeg a, rationalNeg_mem_rationals (V := V) haRat, ?_⟩
    intro hnega
    rcases (mem_realNeg_iff (V := V)).1 hnega with ⟨_, q, hqRat, hqNot, hlt⟩
    have hqa : rationalLT q a := by
      have h := rationalLT_neg_neg (V := V) hlt
      simpa [rationalNeg_neg (V := V) haRat, rationalNeg_neg (V := V) hqRat] using h
    exact hqNot ((mem_reals_iff (V := V)).1 hx |>.lower ha hqRat hqa)
  · intro p hp r hrRat hrp
    rcases (mem_realNeg_iff (V := V)).1 hp with ⟨_, q, hqRat, hqNot, hpq⟩
    exact (mem_realNeg_iff (V := V)).2
      ⟨hrRat, q, hqRat, hqNot, rationalLT_trans (V := V) hrp hpq⟩
  · intro p hp
    rcases (mem_realNeg_iff (V := V)).1 hp with ⟨_, q, hqRat, hqNot, hpq⟩
    rcases exists_rational_between (V := V) hpq with ⟨r, hrRat, hpr, hrq⟩
    exact ⟨r, (mem_realNeg_iff (V := V)).2 ⟨hrRat, q, hqRat, hqNot, hrq⟩, hpr⟩

lemma realNeg_realOfRational {q : V} (hq : q ∈ (rationals : V)) :
    realNeg (realOfRational q) = realOfRational (rationalNeg q) := by
  ext p
  constructor
  · intro hp
    rcases (mem_realNeg_iff (V := V)).1 hp with ⟨hpRat, r, hrRat, hrNot, hpr⟩
    rcases rationalLT_trichotomy (V := V) hrRat hq with hEq | hrq | hqr
    · exact (mem_realOfRational_iff (V := V)).2 ⟨hpRat, by simpa [hEq] using hpr⟩
    · exfalso
      exact hrNot ((mem_realOfRational_iff (V := V)).2 ⟨hrRat, hrq⟩)
    · have hneg : rationalLT (rationalNeg r) (rationalNeg q) :=
        rationalLT_neg_neg (V := V) hqr
      exact (mem_realOfRational_iff (V := V)).2
        ⟨hpRat, rationalLT_trans (V := V) hpr hneg⟩
  · intro hp
    rcases (mem_realOfRational_iff (V := V)).1 hp with ⟨hpRat, hpq⟩
    have hqNot : q ∉ realOfRational q := by
      intro hqMem
      have hqq : rationalLT q q := ((mem_realOfRational_iff (V := V)).1 hqMem).2
      exact (rationalLT_asymm (V := V) hqq) hqq
    exact (mem_realNeg_iff (V := V)).2 ⟨hpRat, q, hq, hqNot, hpq⟩

lemma realAdd_right_neg_realOfRational {q : V} (hq : q ∈ (rationals : V)) :
    realAdd (realOfRational q) (realNeg (realOfRational q)) = realZero := by
  rw [realNeg_realOfRational (V := V) hq]
  rw [realAdd_realOfRational (V := V) hq (rationalNeg_mem_rationals (V := V) hq)]
  rw [rationalAdd_right_neg (V := V) hq]
  rfl

lemma cardAdd_one_right_of_mem_ω {n : V} (hnω : n ∈ (ω : V)) :
    cardAdd n (1 : V) = succ n := by
  let no : Ordinal V := ⟨n, IsOrdinal.of_mem hnω⟩
  have h1Eq :
      (⟨(1 : V), IsOrdinal.of_mem one_mem_ω⟩ : Ordinal V) =
        (⊥ : Ordinal V).succ := by
    ext z
    simpa [Ordinal.bot_val_eq] using congrArg (fun t : V => z ∈ t) (num_succ_def (V := V) 0)
  calc
    cardAdd n (1 : V) = Ordinal.addValue no ⟨(1 : V), IsOrdinal.of_mem one_mem_ω⟩ := by
      rw [cardAdd_eq_addValue_of_mem_ω (V := V) hnω one_mem_ω]
    _ = Ordinal.addValue no (⊥ : Ordinal V).succ := by
      rw [h1Eq]
    _ = succ (Ordinal.addValue no ⊥) := by
      simp
    _ = succ n := by
      simp [no]

lemma rationalOfNat_add {m n : V}
    (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    rationalAdd (rationalOfNat m) (rationalOfNat n) = rationalOfNat (cardAdd m n) := by
  have hmInt : integerOfNat m ∈ (integers : V) := integerOfNat_mem_integers (V := V) hmω
  have hnInt : integerOfNat n ∈ (integers : V) := integerOfNat_mem_integers (V := V) hnω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  change rationalAdd
      (rationalMk (integerOfNat m) (integerOfNat (1 : V)))
      (rationalMk (integerOfNat n) (integerOfNat (1 : V))) =
    rationalOfNat (cardAdd m n)
  rw [rationalAdd_eq (V := V) hmInt hnInt h1Int h1Int h1ne h1ne]
  simp [rationalOfNat, integerAdd_integerOfNat (V := V) hmω hnω,
    integerMul_one_right (V := V) hmInt, integerMul_one_right (V := V) hnInt,
    integerMul_one_right (V := V) h1Int]

lemma rationalOfNat_succ {n : V} (hnω : n ∈ (ω : V)) :
    rationalOfNat (succ n) = rationalAdd (rationalOfNat n) (rationalOfNat (1 : V)) := by
  calc
    rationalOfNat (succ n) = rationalOfNat (cardAdd n (1 : V)) := by
      rw [cardAdd_one_right_of_mem_ω (V := V) hnω]
    _ = rationalAdd (rationalOfNat n) (rationalOfNat (1 : V)) := by
      symm
      exact rationalOfNat_add (V := V) hnω one_mem_ω

lemma rationalNeg_zero :
    rationalNeg (rationalOfNat (0 : V)) = rationalOfNat (0 : V) := by
  have h0Int : integerOfNat (0 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) zero_mem_ω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  simpa [rationalOfNat, integerNeg_zero (V := V)] using
    (rationalNeg_eq (V := V) h0Int h1Int h1ne)

lemma rationalPos_iff_zero_lt {x : V} (hx : x ∈ (rationals : V)) :
    rationalPos x ↔ rationalLT (rationalOfNat (0 : V)) x := by
  constructor
  · intro hxPos
    have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
      rationalOfNat_mem_rationals (V := V) zero_mem_ω
    have hxPos' : rationalPos (rationalAdd x (rationalNeg (rationalOfNat (0 : V)))) := by
      rw [rationalNeg_zero (V := V), rationalAdd_zero_right (V := V) hx]
      exact hxPos
    simpa [rationalLT] using
      (rationalGT_iff_pos_add_neg (V := V) hx h0Rat).2 hxPos'
  · intro hxPos
    have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
      rationalOfNat_mem_rationals (V := V) zero_mem_ω
    have hgt : rationalGT x (rationalOfNat (0 : V)) := by
      simpa [rationalLT] using hxPos
    simpa [rationalNeg_zero (V := V), rationalAdd_zero_right (V := V) hx] using
      (rationalGT_iff_pos_add_neg (V := V) hx h0Rat).1 hgt

lemma rationalPos_of_nonneg_ne_zero {x : V}
    (hx0 : rationalLE (rationalOfNat (0 : V)) x)
    (hx0ne : x ≠ rationalOfNat (0 : V)) :
    rationalPos x := by
  rcases hx0 with ⟨_, hx, hEq | hLt⟩
  · exact False.elim (hx0ne hEq.symm)
  · exact (rationalPos_iff_zero_lt (V := V) hx).2 hLt

lemma rationalNeg_nonneg_of_nonpos {x : V}
    (hx0 : rationalLE x (rationalOfNat (0 : V))) :
    rationalLE (rationalOfNat (0 : V)) (rationalNeg x) := by
  have hnegx : rationalNeg x ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hx0.1
  have h := rationalLE_add_right (V := V) hx0 hnegx
  simpa [rationalNeg_zero (V := V), rationalAdd_right_neg (V := V) hx0.1,
    rationalAdd_zero_left (V := V) hnegx] using h

lemma rationalNeg_nonpos_of_nonneg {x : V}
    (hx0 : rationalLE (rationalOfNat (0 : V)) x) :
    rationalLE (rationalNeg x) (rationalOfNat (0 : V)) := by
  have hnegx : rationalNeg x ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hx0.2.1
  have h := rationalLE_add_right (V := V) hx0 hnegx
  simpa [rationalNeg_zero (V := V), rationalAdd_zero_left (V := V) hnegx,
    rationalAdd_right_neg (V := V) hx0.2.1] using h

lemma rationalLE_zero_mul_nonneg {x y : V}
    (hx0 : rationalLE (rationalOfNat (0 : V)) x)
    (hy0 : rationalLE (rationalOfNat (0 : V)) y) :
    rationalLE (rationalOfNat (0 : V)) (rationalMul x y) := by
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have hxyRat : rationalMul x y ∈ (rationals : V) :=
    rationalMul_mem_rationals (V := V) hx0.2.1 hy0.2.1
  rcases hx0 with ⟨_, hx, hEqx | hLtx⟩
  · exact ⟨h0Rat, hxyRat, Or.inl <|
      calc
        rationalOfNat (0 : V) = rationalMul (rationalOfNat (0 : V)) y := by
          symm
          exact rationalMul_zero_left (V := V) hy0.2.1
        _ = rationalMul x y := by rw [hEqx]⟩
  · rcases hy0 with ⟨_, hy, hEqy | hLty⟩
    · exact ⟨h0Rat, hxyRat, Or.inl <|
        calc
          rationalOfNat (0 : V) = rationalMul x (rationalOfNat (0 : V)) := by
            symm
            exact rationalMul_zero_right (V := V) hx
          _ = rationalMul x y := by rw [hEqy]⟩
    · have hxPos : rationalPos x := (rationalPos_iff_zero_lt (V := V) hx).2 hLtx
      have hyPos : rationalPos y := (rationalPos_iff_zero_lt (V := V) hy).2 hLty
      exact rationalLE_of_rationalLT (V := V) <|
        (rationalPos_iff_zero_lt (V := V) hxyRat).1 (rationalMul_pos (V := V) hxPos hyPos)

lemma rationalMid_pos_of_nonneg_lt {x y : V}
    (hx0 : rationalLE (rationalOfNat (0 : V)) x) (hxy : rationalLT x y) :
    rationalPos (rationalMid x y) := by
  have hx : x ∈ (rationals : V) := rationalLT_mem_left (V := V) hxy
  have hy : y ∈ (rationals : V) := rationalLT_mem_right (V := V) hxy
  have hmid : rationalMid x y ∈ (rationals : V) :=
    rationalMid_mem_rationals (V := V) hx hy
  apply (rationalPos_iff_zero_lt (V := V) hmid).2
  rcases hx0 with ⟨_, _, hEq | hLt⟩
  · have h0y : rationalLT (rationalOfNat (0 : V)) y := by
      simpa [hEq] using hxy
    simpa [hEq] using (rationalLT_mid_left (V := V) h0y)
  · exact rationalLT_trans (V := V) hLt (rationalLT_mid_left (V := V) hxy)

lemma rationalZero_le_of_not_lt_zero {x : V}
    (hx : x ∈ (rationals : V))
    (hx0 : ¬ rationalLT x (rationalOfNat (0 : V))) :
    rationalLE (rationalOfNat (0 : V)) x := by
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  rcases rationalLE_total (V := V) h0Rat hx with h0x | hx0'
  · exact h0x
  · rcases hx0' with ⟨_, _, hEq | hLt⟩
    · exact ⟨h0Rat, hx, Or.inl hEq.symm⟩
    · exact False.elim (hx0 hLt)

lemma rationalLT_of_rationalLE_of_rationalLT {x y z : V}
    (hxy : rationalLE x y) (hyz : rationalLT y z) :
    rationalLT x z := by
  rcases hxy with ⟨_hx, _hy, hEq | hLt⟩
  · simpa [hEq] using hyz
  · exact rationalLT_trans (V := V) hLt hyz

lemma rationalLT_of_rationalLT_of_rationalLE {x y z : V}
    (hxy : rationalLT x y) (hyz : rationalLE y z) :
    rationalLT x z := by
  rcases hyz with ⟨_hy, _hz, hEq | hLt⟩
  · simpa [hEq] using hxy
  · exact rationalLT_trans (V := V) hxy hLt

lemma rationalOfNat_le_iff {m n : V}
    (hmω : m ∈ (ω : V)) (hnω : n ∈ (ω : V)) :
    rationalLE (rationalOfNat m) (rationalOfNat n) ↔ m ⊆ n := by
  have hmInt : integerOfNat m ∈ (integers : V) := integerOfNat_mem_integers (V := V) hmω
  have hnInt : integerOfNat n ∈ (integers : V) := integerOfNat_mem_integers (V := V) hnω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h11 : integerLE (integerOfNat (1 : V)) (integerOfNat 1) :=
    integerLE_refl h1Int
  change rationalLE
      (rationalMk (integerOfNat m) (integerOfNat (1 : V)))
      (rationalMk (integerOfNat n) (integerOfNat (1 : V))) ↔ m ⊆ n
  rw [rationalLE_iff_cross_of_pos_den (V := V) hmInt hnInt h1Int h1Int h11 h11]
  simp [integerMul_one_right (V := V) hmInt,
    integerMul_one_right (V := V) hnInt, integerOfNat_le_iff (V := V) hmω hnω]

lemma rationalOfNat_lt_succ {n : V} (hnω : n ∈ (ω : V)) :
    rationalLT (rationalOfNat n) (rationalOfNat (succ n)) := by
  have hle : rationalLE (rationalOfNat n) (rationalOfNat (succ n)) := by
    exact (rationalOfNat_le_iff (V := V) hnω (ω_succ_closed hnω)).2 (mem_subset_refl n)
  have hne : rationalOfNat n ≠ rationalOfNat (succ n) := by
    intro hEq
    have hsub : succ n ⊆ n := by
      exact (rationalOfNat_le_iff (V := V) (ω_succ_closed hnω) hnω).1 <| by
        rw [← hEq]
        exact rationalLE_refl (V := V) (rationalOfNat_mem_rationals (V := V) hnω)
    have hnSucc : n ∈ succ n := by
      simp [succ]
    have : n ∈ n := hsub n hnSucc
    exact mem_irrefl _ this
  exact rationalLT_of_rationalLE_of_ne (V := V) hle hne

lemma rationalOne_pos :
    rationalPos (rationalOfNat (1 : V)) := by
  have h1Rat : rationalOfNat (1 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) one_mem_ω
  apply (rationalPos_iff_zero_lt (V := V) h1Rat).2
  simpa using (rationalOfNat_lt_succ (V := V) zero_mem_ω)

lemma exists_rationalMk_nat_of_rationalPos {x : V} (hxPos : rationalPos x) :
    ∃ z ∈ (ω : V), z ≠ (0 : V) ∧
      ∃ m ∈ (ω : V), m ≠ (0 : V) ∧ x = rationalMk (integerOfNat z) (integerOfNat m) := by
  rcases exists_rationalMk_of_rationalPos (V := V) hxPos with ⟨z, hzInt, m, hmInt, h1z, h1m, rfl⟩
  rcases (integerLE_zero_iff_exists_integerOfNat (V := V) (z := z)).1
      (integerLE_zero_of_one_le (V := V) h1z) with ⟨z₀, hz₀ω, hzEq⟩
  rcases (integerLE_zero_iff_exists_integerOfNat (V := V) (z := m)).1
      (integerLE_zero_of_one_le (V := V) h1m) with ⟨m₀, hm₀ω, hmEq⟩
  have hz₀0 : z₀ ≠ (0 : V) := by
    intro hz₀0
    apply integer_ne_zero_of_one_le (V := V) h1z
    rw [hzEq, hz₀0]
  have hm₀0 : m₀ ≠ (0 : V) := by
    intro hm₀0
    apply integer_ne_zero_of_one_le (V := V) h1m
    rw [hmEq, hm₀0]
  exact ⟨z₀, hz₀ω, hz₀0, m₀, hm₀ω, hm₀0, by rw [hzEq, hmEq]⟩

lemma rationalMk_nat_le_num {z m : V}
    (hzω : z ∈ (ω : V)) (hmω : m ∈ (ω : V)) (hm0 : m ≠ (0 : V)) :
    rationalLE (rationalMk (integerOfNat z) (integerOfNat m)) (rationalOfNat z) := by
  have hzInt : integerOfNat z ∈ (integers : V) := integerOfNat_mem_integers (V := V) hzω
  have hmInt : integerOfNat m ∈ (integers : V) := integerOfNat_mem_integers (V := V) hmω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1m : integerLE (integerOfNat 1) (integerOfNat m) :=
    (integerOfNat_le_iff (V := V) one_mem_ω hmω).2
      (one_subset_of_ne_zero_mem_ω (V := V) hmω hm0)
  have hzNonneg : integerLE (integerOfNat 0) (integerOfNat z) :=
    (integerLE_zero_iff_exists_integerOfNat (V := V) (z := integerOfNat z)).2 ⟨z, hzω, rfl⟩
  have hMul :
      integerLE
        (integerMul (integerOfNat z) (integerOfNat (1 : V)))
        (integerMul (integerOfNat z) (integerOfNat m)) := by
    exact integerLE_mul_left_of_nonneg (V := V) h1Int hzInt h1m hzNonneg
  have h11 : integerLE (integerOfNat (1 : V)) (integerOfNat 1) :=
    integerLE_refl h1Int
  simpa [rationalOfNat, integerMul_one_right (V := V) hzInt] using
    (rationalLE_iff_cross_of_pos_den (V := V) hzInt hzInt hmInt h1Int h1m h11).2 hMul

lemma rationalMul_neg_right {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMul x (rationalNeg y) = rationalNeg (rationalMul x y) := by
  rcases exists_rationalMk_of_mem_rationals (V := V) hx with ⟨z, hzInt, m, hmInt, hm0, rfl⟩
  rcases exists_rationalMk_of_mem_rationals (V := V) hy with ⟨w, hwInt, n, hnInt, hn0, rfl⟩
  rw [rationalNeg_eq (V := V) hwInt hnInt hn0]
  rw [rationalMul_eq (V := V) hzInt (integerNeg_mem_integers (V := V) hwInt) hmInt hnInt hm0 hn0]
  rw [rationalMul_eq (V := V) hzInt hwInt hmInt hnInt hm0 hn0]
  rw [rationalNeg_eq (V := V)
    (integerMul_mem_integers (V := V) hzInt hwInt)
    (integerMul_mem_integers (V := V) hmInt hnInt)
    (integerMul_ne_zero_of_ne_zero (V := V) hmInt hnInt hm0 hn0)]
  rw [integerMul_neg_right (V := V) hzInt hwInt]

lemma rationalMul_neg_left {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMul (rationalNeg x) y = rationalNeg (rationalMul x y) := by
  rw [rationalMul_comm (V := V) (rationalNeg_mem_rationals (V := V) hx) hy]
  rw [rationalMul_neg_right (V := V) hy hx]
  rw [rationalMul_comm (V := V) hy hx]

lemma rationalMul_neg_neg {x y : V}
    (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMul (rationalNeg x) (rationalNeg y) = rationalMul x y := by
  rw [rationalMul_neg_right (V := V) (rationalNeg_mem_rationals (V := V) hx) hy]
  rw [rationalMul_neg_left (V := V) hx hy]
  rw [rationalNeg_neg (V := V) (rationalMul_mem_rationals (V := V) hx hy)]

lemma exists_rationalMul_inverse_of_pos {x : V}
    (hxPos : rationalPos x) :
    ∃ y ∈ (rationals : V), rationalPos y ∧ rationalMul x y = rationalOfNat (1 : V) := by
  have hx : x ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hxPos
  have hx0 : x ≠ rationalOfNat (0 : V) := rationalPos_ne_zero (V := V) hxPos
  rcases exists_rationalMul_inverse (V := V) hx hx0 with ⟨y, hy, hxy⟩
  rcases rationalPos_zero_neg_trichotomy (V := V) hy with hyPos | hyZero | hyNeg
  · exact ⟨y, hy, hyPos, hxy⟩
  · exfalso
    exact rationalPos_ne_zero (V := V) (rationalOne_pos (V := V)) <|
      calc
        rationalOfNat (1 : V) = rationalMul x y := hxy.symm
        _ = rationalMul x (rationalOfNat (0 : V)) := by rw [hyZero]
        _ = rationalOfNat (0 : V) := rationalMul_zero_right (V := V) hx
  · have hmulPos : rationalPos (rationalMul x (rationalNeg y)) :=
      rationalMul_pos (V := V) hxPos hyNeg
    have hmulEq : rationalMul x (rationalNeg y) = rationalNeg (rationalOfNat (1 : V)) := by
      calc
        rationalMul x (rationalNeg y) = rationalNeg (rationalMul x y) := by
          exact rationalMul_neg_right (V := V) hx hy
        _ = rationalNeg (rationalOfNat (1 : V)) := by rw [hxy]
    exact ((rationalNeg_not_pos_of_pos (V := V) (rationalOne_pos (V := V))) <|
      hmulEq ▸ hmulPos).elim

lemma rationalMul_ofNat_nat_den {w n k : V}
    (hwω : w ∈ (ω : V)) (hnω : n ∈ (ω : V)) (hkω : k ∈ (ω : V))
    (hn0 : n ≠ (0 : V)) :
    rationalMul (rationalOfNat (cardMul n k))
      (rationalMk (integerOfNat w) (integerOfNat n)) = rationalOfNat (cardMul k w) := by
  have hwInt : integerOfNat w ∈ (integers : V) := integerOfNat_mem_integers (V := V) hwω
  have hnInt : integerOfNat n ∈ (integers : V) := integerOfNat_mem_integers (V := V) hnω
  have hkInt : integerOfNat k ∈ (integers : V) := integerOfNat_mem_integers (V := V) hkω
  have hnkω : cardMul n k ∈ (ω : V) := cardMul_mem_ω (V := V) hnω hkω
  have hnkInt : integerOfNat (cardMul n k) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) hnkω
  have h1Int : integerOfNat (1 : V) ∈ (integers : V) :=
    integerOfNat_mem_integers (V := V) one_mem_ω
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) one_mem_ω one_ne_zero
  have hnne : integerOfNat n ≠ integerOfNat (0 : V) :=
    integerOfNat_ne_zero (V := V) hnω hn0
  change rationalMul
      (rationalMk (integerOfNat (cardMul n k)) (integerOfNat (1 : V)))
      (rationalMk (integerOfNat w) (integerOfNat n)) =
    rationalOfNat (cardMul k w)
  rw [rationalMul_eq (V := V) hnkInt hwInt h1Int hnInt h1ne hnne]
  rw [integerMul_one_left (V := V) hnInt]
  change rationalMk (integerMul (integerOfNat (cardMul n k)) (integerOfNat w)) (integerOfNat n) =
    rationalMk (integerOfNat (cardMul k w)) (integerOfNat (1 : V))
  apply (rationalMk_eq_iff (V := V)
    (integerMul_mem_integers (V := V) hnkInt hwInt)
    (integerOfNat_mem_integers (V := V) (cardMul_mem_ω (V := V) hkω hwω))
    hnInt
    h1Int
    hnne
    h1ne).2
  rw [integerMul_one_right (V := V) (integerMul_mem_integers (V := V) hnkInt hwInt)]
  rw [integerMul_integerOfNat (V := V) hnkω hwω]
  rw [integerMul_integerOfNat (V := V) (cardMul_mem_ω (V := V) hkω hwω) hnω]
  rw [cardMul_assoc_of_mem_ω (V := V) hnω hkω hwω]
  rw [cardMul_comm_of_mem_ω (V := V) hnω (cardMul_mem_ω (V := V) hkω hwω)]

lemma subset_self_cardMul_nat_of_ne_zero {k w : V}
    (hkω : k ∈ (ω : V)) (hwω : w ∈ (ω : V))
    (hk0 : k ≠ (0 : V)) (hw0 : w ≠ (0 : V)) :
    k ⊆ cardMul k w := by
  letI : IsOrdinal k := IsOrdinal.of_mem hkω
  letI : IsOrdinal w := IsOrdinal.of_mem hwω
  letI : IsOrdinal (cardMul k w) := IsOrdinal.of_mem (cardMul_mem_ω (V := V) hkω hwω)
  letI : IsOrdinal (1 : V) := IsOrdinal.of_mem one_mem_ω
  by_cases hw1 : w = (1 : V)
  · simp [hw1, cardMul_one_right_of_mem_ω (V := V) hkω]
  have hkPos : (0 : V) ∈ k := zero_mem_of_ne_zero_mem_ω (V := V) hkω hk0
  have hstepExtend : ∀ u x : V, u ∈ x → u ∈ IsOrdinal.OrdinalMulSuccStep k x := by
    intro u x hux
    simpa [IsOrdinal.OrdinalMulSuccStep] using
      IsOrdinal.ordinalAddValue_extend_left_of_pos k (IsOrdinal.of_mem hkω) hkPos u x hux
  have h1sub : (1 : V) ⊆ w := one_subset_of_ne_zero_mem_ω (V := V) hwω hw0
  have h1w : (1 : V) ∈ w := by
    rcases (IsOrdinal.subset_iff (α := (1 : V)) (β := w)).1 h1sub with (hEq | hMem)
    · exact False.elim (hw1 hEq.symm)
    · exact hMem
  have hmem : cardMul k (1 : V) ∈ cardMul k w := by
    simpa [cardMul_eq_mulValue_of_mem_ω (V := V) hkω one_mem_ω,
      cardMul_eq_mulValue_of_mem_ω (V := V) hkω hwω] using
      (IsOrdinal.ordinalMulValue_strictIncreasing_right_of_left_pos
        k (IsOrdinal.of_mem hkω) hkPos hstepExtend (IsOrdinal.of_mem hwω) h1w)
  have hkMem : k ∈ cardMul k w := by
    simpa [cardMul_one_right_of_mem_ω (V := V) hkω] using hmem
  exact (IsOrdinal.subset_iff (α := k) (β := cardMul k w)).2 (Or.inr hkMem)

lemma exists_nat_rationalMul_gt_of_pos {x y : V}
    (hxPos : rationalPos x) (hyPos : rationalPos y) :
    ∃ N ∈ (ω : V), rationalLT x (rationalMul (rationalOfNat N) y) := by
  rcases exists_rationalMk_nat_of_rationalPos (V := V) hxPos with
    ⟨z, hzω, hz0, m, hmω, hm0, rfl⟩
  rcases exists_rationalMk_nat_of_rationalPos (V := V) hyPos with
    ⟨w, hwω, hw0, n, hnω, hn0, rfl⟩
  let k : V := succ z
  let N : V := cardMul n k
  have hkω : k ∈ (ω : V) := ω_succ_closed hzω
  have hNω : N ∈ (ω : V) := by
    dsimp [N, k]
    exact cardMul_mem_ω (V := V) hnω (ω_succ_closed hzω)
  refine ⟨N, hNω, ?_⟩
  have hxyLe : rationalLE (rationalMk (integerOfNat z) (integerOfNat m)) (rationalOfNat z) :=
    rationalMk_nat_le_num (V := V) hzω hmω hm0
  have hzltk : rationalLT (rationalOfNat z) (rationalOfNat k) := by
    dsimp [k]
    exact rationalOfNat_lt_succ (V := V) hzω
  have hxltk : rationalLT (rationalMk (integerOfNat z) (integerOfNat m)) (rationalOfNat k) :=
    rationalLT_of_rationalLE_of_rationalLT (V := V) hxyLe hzltk
  have htarget :
      rationalMul (rationalOfNat N) (rationalMk (integerOfNat w) (integerOfNat n)) =
        rationalOfNat (cardMul k w) := by
    dsimp [N]
    exact rationalMul_ofNat_nat_den (V := V) hwω hnω hkω hn0
  have hk0 : k ≠ (0 : V) := by
    intro hk0
    have hzMem : z ∈ k := by
      dsimp [k]
      exact mem_succ_self z
    rw [hk0] at hzMem
    exact not_mem_empty hzMem
  have hkLeTarget : rationalLE (rationalOfNat k) (rationalOfNat (cardMul k w)) := by
    apply (rationalOfNat_le_iff (V := V) hkω (cardMul_mem_ω (V := V) hkω hwω)).2
    exact subset_self_cardMul_nat_of_ne_zero (V := V) hkω hwω hk0 hw0
  rw [htarget]
  exact rationalLT_of_rationalLT_of_rationalLE (V := V) hxltk hkLeTarget

lemma exists_nat_gt_rational {q : V} (hq : q ∈ (rationals : V)) :
    ∃ n ∈ (ω : V), rationalLT q (rationalOfNat n) := by
  rcases rationalPos_zero_neg_trichotomy (V := V) hq with hqPos | hqZero | hqNeg
  · rcases exists_nat_rationalMul_gt_of_pos (V := V) hqPos (rationalOne_pos (V := V)) with
      ⟨n, hnω, hqn⟩
    refine ⟨n, hnω, ?_⟩
    simpa [rationalMul_one_right (V := V) (rationalOfNat_mem_rationals (V := V) hnω)]
      using hqn
  · refine ⟨1, one_mem_ω, ?_⟩
    simpa [hqZero] using rationalOfNat_lt_succ (V := V) zero_mem_ω
  · refine ⟨0, zero_mem_ω, ?_⟩
    have hnegqRat : rationalNeg q ∈ (rationals : V) :=
      rationalNeg_mem_rationals (V := V) hq
    have h0negq : rationalLT (rationalOfNat (0 : V)) (rationalNeg q) :=
      (rationalPos_iff_zero_lt (V := V) hnegqRat).1 hqNeg
    simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hq] using
      (rationalLT_neg_neg (V := V) h0negq)

lemma exists_nat_real_gt {x : V} (hx : x ∈ (reals : V)) :
    ∃ n ∈ (ω : V), realLT x (realOfNat n) := by
  rcases exists_not_mem_of_mem_reals (V := V) hx with ⟨q, hqRat, hqNot⟩
  rcases exists_nat_gt_rational (V := V) hqRat with ⟨n, hnω, hqn⟩
  refine ⟨n, hnω, ?_⟩
  have hnRat : rationalOfNat n ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) hnω
  have hsubset : x ⊆ realOfNat n := by
    intro p hp
    have hpRat : p ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx p hp
    have hpq : rationalLT p q :=
      rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx hp hqRat hqNot
    exact (mem_realOfRational_iff (V := V)).2
      ⟨hpRat, rationalLT_trans (V := V) hpq hqn⟩
  have hqIn : q ∈ realOfNat n := by
    exact (mem_realOfRational_iff (V := V)).2 ⟨hqRat, hqn⟩
  refine ⟨hx, realOfNat_mem_reals (V := V) hnω, ?_⟩
  exact SSubset.of_subset_of_not_mem_of_mem hsubset hqNot hqIn

lemma exists_least_nat_real_gt {x : V} (hx : x ∈ (reals : V)) :
    ∃ n ∈ (ω : V), realLT x (realOfNat n) ∧
      ∀ m : V, m ∈ (ω : V) → realLT x (realOfNat m) →
        realLE (realOfNat n) (realOfNat m) := by
  let P : V → Prop := fun n ↦ n ∈ (ω : V) ∧ realLT x (realOfNat n)
  have hP : ℒₛₑₜ-predicate[V] P := by
    change ℒₛₑₜ-predicate[V] (fun n : V ↦
      n ∈ (ω : V) ∧ realLT x (realOfNat n))
    definability
  rcases exists_nat_real_gt (V := V) hx with ⟨n₀, hn₀ω, hxlt₀⟩
  rcases exists_least_ordinal_of_exists (P := P) hP
      ⟨n₀, IsOrdinal.of_mem hn₀ω, hn₀ω, hxlt₀⟩ with
    ⟨n, _hnOrd, hnP, hnLeast⟩
  rcases hnP with ⟨hnω, hxn⟩
  refine ⟨n, hnω, hxn, ?_⟩
  intro m hmω hxm
  have hnm : n ⊆ m := hnLeast m (IsOrdinal.of_mem hmω) ⟨hmω, hxm⟩
  have hnRat : rationalOfNat n ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) hnω
  have hmRat : rationalOfNat m ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) hmω
  simpa [realOfNat] using
    (realOfRational_le_iff (V := V) hnRat hmRat).2
      ((rationalOfNat_le_iff (V := V) hnω hmω).2 hnm)

lemma exists_rational_between_reals {x y : V} (hxy : realLT x y) :
    ∃ q ∈ (rationals : V), realLT x (realOfRational q) ∧
      realLT (realOfRational q) y := by
  have hx : x ∈ (reals : V) := hxy.1
  have hy : y ∈ (reals : V) := hxy.2.1
  rcases SSubset.exists_not_mem hxy.2.2 with ⟨p, hpY, hpNotX⟩
  have hpRat : p ∈ (rationals : V) :=
    subset_rationals_of_mem_reals (V := V) hy p hpY
  rcases (mem_reals_iff (V := V)).1 hy |>.noMax hpY with ⟨s, hsY, hps⟩
  have hsRat : s ∈ (rationals : V) :=
    subset_rationals_of_mem_reals (V := V) hy s hsY
  rcases exists_rational_between (V := V) hps with ⟨q, hqRat, hpq, hqs⟩
  have hqNotX : q ∉ x := by
    intro hqX
    exact hpNotX ((mem_reals_iff (V := V)).1 hx |>.lower hqX hpRat hpq)
  have hxSubQ : x ⊆ realOfRational q := by
    intro r hrX
    have hrRat : r ∈ (rationals : V) :=
      subset_rationals_of_mem_reals (V := V) hx r hrX
    have hrp : rationalLT r p :=
      rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx hrX hpRat hpNotX
    exact (mem_realOfRational_iff (V := V)).2
      ⟨hrRat, rationalLT_trans (V := V) hrp hpq⟩
  have hpInQ : p ∈ realOfRational q := by
    exact (mem_realOfRational_iff (V := V)).2 ⟨hpRat, hpq⟩
  have hxLtQ : realLT x (realOfRational q) := by
    refine ⟨hx, realOfRational_mem_reals (V := V) hqRat, ?_⟩
    exact SSubset.of_subset_of_not_mem_of_mem hxSubQ hpNotX hpInQ
  have hqSubY : realOfRational q ⊆ y := by
    intro r hrQ
    rcases (mem_realOfRational_iff (V := V)).1 hrQ with ⟨hrRat, hrq⟩
    exact (mem_reals_iff (V := V)).1 hy |>.lower hsY hrRat
      (rationalLT_trans (V := V) hrq hqs)
  have hsNotQ : s ∉ realOfRational q := by
    intro hsQ
    have hsq : rationalLT s q := ((mem_realOfRational_iff (V := V)).1 hsQ).2
    exact (rationalLT_asymm (V := V) hqs) hsq
  have hqLtY : realLT (realOfRational q) y := by
    refine ⟨realOfRational_mem_reals (V := V) hqRat, hy, ?_⟩
    exact SSubset.of_subset_of_not_mem_of_mem hqSubY hsNotQ hsY
  exact ⟨q, hqRat, hxLtQ, hqLtY⟩

lemma exists_not_mem_add_neg_of_pos {x ε : V}
    (hx : x ∈ (reals : V)) (hεPos : rationalPos ε) :
    ∃ q : V, q ∈ (rationals : V) ∧ q ∉ x ∧ rationalAdd q (rationalNeg ε) ∈ x := by
  rcases exists_mem_of_mem_reals (V := V) hx with ⟨a, ha⟩
  rcases exists_not_mem_of_mem_reals (V := V) hx with ⟨q, hqRat, hqNot⟩
  have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
  have haq : rationalLT a q := rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha hqRat hqNot
  let δ : V := rationalAdd q (rationalNeg a)
  have hnega : rationalNeg a ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) haRat
  have hδRat : δ ∈ (rationals : V) := by
    dsimp [δ]
    exact rationalAdd_mem_rationals (V := V) hqRat hnega
  have hδPos : rationalPos δ := by
    dsimp [δ]
    simpa [rationalLT] using (rationalGT_iff_pos_add_neg (V := V) hqRat haRat).1 haq
  rcases exists_nat_rationalMul_gt_of_pos (V := V) hδPos hεPos with ⟨N, hNω, hδN⟩
  let shift : V → V := fun n ↦ rationalAdd q (rationalMul (rationalOfNat n) (rationalNeg ε))
  have hεRat : ε ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hεPos
  have hnegε : rationalNeg ε ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hεRat
  have hshiftSucc : ∀ n : V, n ∈ (ω : V) →
      shift (succ n) = rationalAdd (shift n) (rationalNeg ε) := by
    intro n hnω
    have hnRat : rationalOfNat n ∈ (rationals : V) := rationalOfNat_mem_rationals (V := V) hnω
    dsimp [shift]
    rw [rationalOfNat_succ (V := V) hnω]
    rw [rationalMul_distrib_right (V := V)
      (rationalOfNat_mem_rationals (V := V) hnω)
      (rationalOfNat_mem_rationals (V := V) one_mem_ω)
      hnegε]
    rw [rationalMul_one_left (V := V) hnegε]
    rw [rationalAdd_assoc (V := V) hqRat
      (rationalMul_mem_rationals (V := V) hnRat hnegε) hnegε]
  have hNmulRat : rationalMul (rationalOfNat N) ε ∈ (rationals : V) := by
    exact rationalMul_mem_rationals (V := V)
      (rationalOfNat_mem_rationals (V := V) hNω) hεRat
  have hshiftNlt : shift N ∈ x := by
    have hqLt : rationalLT q (rationalAdd a (rationalMul (rationalOfNat N) ε)) := by
      have h1 : rationalLT δ (rationalMul (rationalOfNat N) ε) := hδN
      have h2 : rationalLT (rationalAdd δ a) (rationalAdd (rationalMul (rationalOfNat N) ε) a) :=
        rationalLT_add_right (V := V) h1 haRat
      have hleft : rationalAdd δ a = q := by
        dsimp [δ]
        calc
          rationalAdd (rationalAdd q (rationalNeg a)) a
              = rationalAdd q (rationalAdd (rationalNeg a) a) := by
                  rw [rationalAdd_assoc (V := V) hqRat hnega haRat]
          _ = rationalAdd q (rationalOfNat (0 : V)) := by
                rw [rationalAdd_left_neg (V := V) haRat]
          _ = q := by
                rw [rationalAdd_zero_right (V := V) hqRat]
      have hright : rationalAdd (rationalMul (rationalOfNat N) ε) a =
          rationalAdd a (rationalMul (rationalOfNat N) ε) := by
        rw [rationalAdd_comm (V := V) hNmulRat haRat]
      simpa [hleft, hright] using h2
    have h3 : rationalLT (shift N) a := by
      have hstep' : rationalLT
          (rationalAdd q (rationalNeg (rationalMul (rationalOfNat N) ε)))
          (rationalAdd (rationalAdd a (rationalMul (rationalOfNat N) ε))
            (rationalNeg (rationalMul (rationalOfNat N) ε))) := by
        exact rationalLT_add_right (V := V)
          (by simpa [rationalMul_neg_right (V := V)
                (rationalOfNat_mem_rationals (V := V) hNω) hεRat] using hqLt)
          (rationalNeg_mem_rationals (V := V) hNmulRat)
      have hstep : rationalLT
          (rationalAdd q (rationalNeg (rationalMul (rationalOfNat N) ε)))
          (rationalAdd a (rationalAdd (rationalMul (rationalOfNat N) ε)
            (rationalNeg (rationalMul (rationalOfNat N) ε)))) := by
        simpa [rationalAdd_assoc (V := V) haRat hNmulRat
            (rationalNeg_mem_rationals (V := V) hNmulRat)] using hstep'
      have hsimpl :
          rationalAdd a
            (rationalAdd (rationalMul (rationalOfNat N) ε)
              (rationalNeg (rationalMul (rationalOfNat N) ε))) = a := by
        calc
          rationalAdd a
            (rationalAdd (rationalMul (rationalOfNat N) ε)
              (rationalNeg (rationalMul (rationalOfNat N) ε)))
              = rationalAdd a (rationalOfNat (0 : V)) := by
                  rw [rationalAdd_right_neg (V := V) hNmulRat]
          _ = a := by
                rw [rationalAdd_zero_right (V := V) haRat]
      simpa [shift, rationalMul_neg_right (V := V)
          (rationalOfNat_mem_rationals (V := V) hNω) hεRat, hsimpl] using hstep
    exact (mem_reals_iff (V := V)).1 hx |>.lower ha
      (rationalAdd_mem_rationals (V := V) hqRat
        (rationalMul_mem_rationals (V := V)
          (rationalOfNat_mem_rationals (V := V) hNω) hnegε))
      h3
  by_contra hNo
  have hStep : ∀ n : V, n ∈ (ω : V) → shift n ∉ x → shift (succ n) ∉ x := by
    intro n hnω hnNot
    by_contra hIn
    exact hNo ⟨shift n, by
      exact rationalAdd_mem_rationals (V := V) hqRat
        (rationalMul_mem_rationals (V := V)
          (rationalOfNat_mem_rationals (V := V) hnω) hnegε), hnNot, by
      simpa [hshiftSucc (n := n) hnω] using hIn⟩
  have hAll : ∀ n ∈ (ω : V), shift n ∉ x := by
    refine naturalNumber_induction (V := V)
      (P := fun n ↦ shift n ∉ x) (by definability) ?_ ?_
    · dsimp [shift]
      simpa [rationalMul_zero_left (V := V) hnegε, rationalAdd_zero_right (V := V) hqRat] using hqNot
    · intro n hnω hn
      exact hStep n hnω hn
  exact hAll N hNω hshiftNlt

lemma realAdd_right_neg {x : V} (hx : x ∈ (reals : V)) :
    realAdd x (realNeg x) = realZero := by
  ext p
  constructor
  · intro hp
    rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, a, ha, b, hb, hpab⟩
    rcases (mem_realNeg_iff (V := V)).1 hb with ⟨hbRat, q, hqRat, hqNot, hbq⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have haq : rationalLT a q :=
      rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha hqRat hqNot
    have habaq : rationalLT (rationalAdd a b) (rationalAdd a (rationalNeg q)) := by
      exact rationalLT_add_left (V := V) haRat hbq
    have haq0 : rationalLT (rationalAdd a (rationalNeg q)) (rationalOfNat (0 : V)) := by
      have h : rationalLT (rationalAdd a (rationalNeg q)) (rationalAdd q (rationalNeg q)) :=
        rationalLT_add_right (V := V) haq (rationalNeg_mem_rationals (V := V) hqRat)
      simpa [rationalAdd_right_neg (V := V) hqRat] using h
    exact (mem_realZero_iff (V := V)).2
      ⟨hpRat, rationalLT_trans (V := V) hpab (rationalLT_trans (V := V) habaq haq0)⟩
  · intro hp
    rcases (mem_realZero_iff (V := V)).1 hp with ⟨hpRat, hp0⟩
    have hnegpRat : rationalNeg p ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hpRat
    have hnegpPos : rationalPos (rationalNeg p) := by
      have hlt : rationalLT (rationalOfNat (0 : V)) (rationalNeg p) := by
        simpa [rationalNeg_zero (V := V)] using (rationalLT_neg_neg (V := V) hp0)
      exact (rationalPos_iff_zero_lt (V := V) hnegpRat).2 hlt
    rcases exists_not_mem_add_neg_of_pos (V := V) hx hnegpPos with ⟨q, hqRat, hqNot, hqpIn⟩
    rcases (mem_reals_iff (V := V)).1 hx |>.noMax hqpIn with ⟨a, ha, hqpa⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    have hpLtAq : rationalLT p (rationalAdd a (rationalNeg q)) := by
      have hcomm : rationalAdd q p = rationalAdd p q := by
        rw [rationalAdd_comm (V := V) hqRat hpRat]
      have hqp' : rationalLT (rationalAdd p q) a := by
        simpa [hcomm, rationalNeg_neg (V := V) hpRat] using hqpa
      have htmp : rationalLT
          (rationalAdd (rationalAdd p q) (rationalNeg q))
          (rationalAdd a (rationalNeg q)) := by
        exact rationalLT_add_right (V := V) hqp'
          (rationalNeg_mem_rationals (V := V) hqRat)
      have hsimpl : rationalAdd (rationalAdd p q) (rationalNeg q) = p := by
        calc
          rationalAdd (rationalAdd p q) (rationalNeg q)
              = rationalAdd p (rationalAdd q (rationalNeg q)) := by
                  rw [rationalAdd_assoc (V := V) hpRat hqRat
                    (rationalNeg_mem_rationals (V := V) hqRat)]
          _ = rationalAdd p (rationalOfNat (0 : V)) := by
                rw [rationalAdd_right_neg (V := V) hqRat]
          _ = p := by
                rw [rationalAdd_zero_right (V := V) hpRat]
      simpa [hsimpl] using htmp
    have hpaq : rationalLT (rationalAdd p (rationalNeg a)) (rationalNeg q) := by
      have htmp : rationalLT
          (rationalAdd p (rationalNeg a))
          (rationalAdd (rationalAdd a (rationalNeg q)) (rationalNeg a)) := by
        exact rationalLT_add_right (V := V) hpLtAq
          (rationalNeg_mem_rationals (V := V) haRat)
      have hsimpl : rationalAdd (rationalAdd a (rationalNeg q)) (rationalNeg a) = rationalNeg q := by
        calc
          rationalAdd (rationalAdd a (rationalNeg q)) (rationalNeg a)
              = rationalAdd a (rationalAdd (rationalNeg q) (rationalNeg a)) := by
                  rw [rationalAdd_assoc (V := V) haRat
                    (rationalNeg_mem_rationals (V := V) hqRat)
                    (rationalNeg_mem_rationals (V := V) haRat)]
          _ = rationalAdd a (rationalAdd (rationalNeg a) (rationalNeg q)) := by
                rw [rationalAdd_comm (V := V)
                  (rationalNeg_mem_rationals (V := V) hqRat)
                  (rationalNeg_mem_rationals (V := V) haRat)]
          _ = rationalAdd (rationalAdd a (rationalNeg a)) (rationalNeg q) := by
                rw [← rationalAdd_assoc (V := V) haRat
                  (rationalNeg_mem_rationals (V := V) haRat)
                  (rationalNeg_mem_rationals (V := V) hqRat)]
          _ = rationalAdd (rationalOfNat (0 : V)) (rationalNeg q) := by
                rw [rationalAdd_right_neg (V := V) haRat]
          _ = rationalNeg q := by
                rw [rationalAdd_zero_left (V := V)
                  (rationalNeg_mem_rationals (V := V) hqRat)]
      simpa [hsimpl] using htmp
    rcases exists_rational_between (V := V) hpaq with ⟨b, hbRat, hpab, hbq⟩
    have hb : b ∈ realNeg x := (mem_realNeg_iff (V := V)).2 ⟨hbRat, q, hqRat, hqNot, hbq⟩
    have hpab' : rationalLT p (rationalAdd a b) := by
      have h : rationalLT (rationalAdd p (rationalNeg a)) b := hpab
      have h' : rationalLT (rationalAdd (rationalAdd p (rationalNeg a)) a) (rationalAdd b a) :=
        rationalLT_add_right (V := V) h haRat
      have hsimpl : rationalAdd (rationalAdd p (rationalNeg a)) a = p := by
        calc
          rationalAdd (rationalAdd p (rationalNeg a)) a
              = rationalAdd p (rationalAdd (rationalNeg a) a) := by
                  rw [rationalAdd_assoc (V := V) hpRat
                    (rationalNeg_mem_rationals (V := V) haRat) haRat]
          _ = rationalAdd p (rationalOfNat (0 : V)) := by
                rw [rationalAdd_left_neg (V := V) haRat]
          _ = p := by
                rw [rationalAdd_zero_right (V := V) hpRat]
      simpa [hsimpl, rationalAdd_comm (V := V) hbRat haRat] using h'
    exact (mem_realAdd_iff (V := V)).2 ⟨hpRat, a, ha, b, hb, hpab'⟩

lemma realAdd_left_neg {x : V} (hx : x ∈ (reals : V)) :
    realAdd (realNeg x) x = realZero := by
  rw [realAdd_comm (V := V) (realNeg_mem_reals (V := V) hx) hx]
  exact realAdd_right_neg (V := V) hx

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLE_trans {x y z : V}
    (hxy : realLE x y) (hyz : realLE y z) :
    realLE x z := by
  exact ⟨hxy.1, hyz.2.1, fun p hp ↦ hyz.2.2 p (hxy.2.2 p hp)⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLE_antisymm {x y : V}
    (hxy : realLE x y) (hyx : realLE y x) :
    x = y := by
  exact subset_antisymm hxy.2.2 hyx.2.2

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLE_of_realLT {x y : V} (hxy : realLT x y) :
    realLE x y := by
  exact ⟨hxy.1, hxy.2.1, (ssubset_def (x := x) (y := y)).1 hxy.2.2 |>.1⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_of_realLE_of_ne {x y : V}
    (hxy : realLE x y) (hxyNe : x ≠ y) :
    realLT x y := by
  exact ⟨hxy.1, hxy.2.1, (ssubset_def (x := x) (y := y)).2 ⟨hxy.2.2, hxyNe⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_of_realLE_of_realLT {x y z : V}
    (hxy : realLE x y) (hyz : realLT y z) :
    realLT x z := by
  have hxz : realLE x z := realLE_trans (V := V) hxy (realLE_of_realLT (V := V) hyz)
  refine realLT_of_realLE_of_ne (V := V) hxz ?_
  intro hxzEq
  have hzy : realLE z y := by
    simpa [hxzEq] using hxy
  have hyzLe : realLE y z := realLE_of_realLT (V := V) hyz
  have hyzEq : y = z := realLE_antisymm (V := V) hyzLe hzy
  exact ((ssubset_def (x := y) (y := z)).1 hyz.2.2).2 hyzEq

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLT_of_realLT_of_realLE {x y z : V}
    (hxy : realLT x y) (hyz : realLE y z) :
    realLT x z := by
  have hxz : realLE x z := realLE_trans (V := V) (realLE_of_realLT (V := V) hxy) hyz
  refine realLT_of_realLE_of_ne (V := V) hxz ?_
  intro hxzEq
  have hyx : realLE y x := by
    simpa [hxzEq] using hyz
  have hxyLe : realLE x y := realLE_of_realLT (V := V) hxy
  have hxyEq : x = y := realLE_antisymm (V := V) hxyLe hyx
  exact ((ssubset_def (x := x) (y := y)).1 hxy.2.2).2 hxyEq

lemma realLE_total {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE x y ∨ realLE y x := by
  by_cases hxy : x ⊆ y
  · exact Or.inl ⟨hx, hy, hxy⟩
  · by_cases hyx : y ⊆ x
    · exact Or.inr ⟨hy, hx, hyx⟩
    · simp only [subset_def, not_forall] at hxy hyx
      rcases hxy with ⟨a, ha, haNot⟩
      rcases hyx with ⟨b, hb, hbNot⟩
      have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
      have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
      have hab : rationalLT a b :=
        rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha hbRat hbNot
      have hba : rationalLT b a :=
        rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hy hb haRat haNot
      exact False.elim <| (rationalLT_asymm (V := V) hab) hba

lemma realLT_trichotomy {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    x = y ∨ realLT x y ∨ realLT y x := by
  rcases realLE_total (V := V) hx hy with hxy | hyx
  · by_cases hEq : x = y
    · exact Or.inl hEq
    · exact Or.inr <| Or.inl <| realLT_of_realLE_of_ne (V := V) hxy hEq
  · by_cases hEq : x = y
    · exact Or.inl hEq
    · have hyxNe : y ≠ x := by
        intro hEq'
        exact hEq hEq'.symm
      exact Or.inr <| Or.inr <| realLT_of_realLE_of_ne (V := V) hyx hyxNe

lemma realAdd_right_cancel {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V))
    (hEq : realAdd x z = realAdd y z) :
    x = y := by
  have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
  calc
    x = realAdd x realZero := by
          symm
          exact realAdd_zero_right (V := V) hx
    _ = realAdd x (realAdd z (realNeg z)) := by
          rw [realAdd_right_neg (V := V) hz]
    _ = realAdd (realAdd x z) (realNeg z) := by
          rw [← realAdd_assoc (V := V) hx hz hnegz]
    _ = realAdd (realAdd y z) (realNeg z) := by
          rw [hEq]
    _ = realAdd y (realAdd z (realNeg z)) := by
          rw [realAdd_assoc (V := V) hy hz hnegz]
    _ = realAdd y realZero := by
          rw [realAdd_right_neg (V := V) hz]
    _ = y := by
          rw [realAdd_zero_right (V := V) hy]

lemma realAdd_left_cancel {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V))
    (hEq : realAdd z x = realAdd z y) :
    x = y := by
  apply realAdd_right_cancel (V := V) hx hy hz
  calc
    realAdd x z = realAdd z x := by
      rw [realAdd_comm (V := V) hx hz]
    _ = realAdd z y := hEq
    _ = realAdd y z := by
      rw [realAdd_comm (V := V) hz hy]

lemma realLE_add_right {x y z : V}
    (hxy : realLE x y) (hz : z ∈ (reals : V)) :
    realLE (realAdd x z) (realAdd y z) := by
  refine ⟨realAdd_mem_reals (V := V) hxy.1 hz, realAdd_mem_reals (V := V) hxy.2.1 hz, ?_⟩
  intro p hp
  rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, a, ha, b, hb, hpab⟩
  exact (mem_realAdd_iff (V := V)).2 ⟨hpRat, a, hxy.2.2 a ha, b, hb, hpab⟩

lemma realLE_add_left {x y z : V}
    (hz : z ∈ (reals : V)) (hxy : realLE x y) :
    realLE (realAdd z x) (realAdd z y) := by
  have hzx : realAdd z x = realAdd x z := realAdd_comm (V := V) hz hxy.1
  have hzy : realAdd z y = realAdd y z := realAdd_comm (V := V) hz hxy.2.1
  rw [hzx, hzy]
  exact realLE_add_right (V := V) hxy hz

lemma realLT_add_right {x y z : V}
    (hxy : realLT x y) (hz : z ∈ (reals : V)) :
    realLT (realAdd x z) (realAdd y z) := by
  have hle : realLE (realAdd x z) (realAdd y z) :=
    realLE_add_right (V := V) (realLE_of_realLT (V := V) hxy) hz
  have hne : realAdd x z ≠ realAdd y z := by
    intro hEq
    have hxyEq : x = y := realAdd_right_cancel (V := V) hxy.1 hxy.2.1 hz hEq
    exact ((ssubset_def (x := x) (y := y)).1 hxy.2.2).2 hxyEq
  exact realLT_of_realLE_of_ne (V := V) hle hne

lemma realLT_add_left {x y z : V}
    (hz : z ∈ (reals : V)) (hxy : realLT x y) :
    realLT (realAdd z x) (realAdd z y) := by
  have hzx : realAdd z x = realAdd x z := realAdd_comm (V := V) hz hxy.1
  have hzy : realAdd z y = realAdd y z := realAdd_comm (V := V) hz hxy.2.1
  rw [hzx, hzy]
  exact realLT_add_right (V := V) hxy hz

lemma realLT_realZero_iff_realZero_LT_realNeg {x : V}
    (hx : x ∈ (reals : V)) :
    realLT x realZero ↔ realLT realZero (realNeg x) := by
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  constructor
  · intro hx0
    have h : realLT (realAdd x (realNeg x)) (realAdd realZero (realNeg x)) :=
      realLT_add_right (V := V) hx0 hnegx
    simpa [realAdd_right_neg (V := V) hx, realAdd_zero_left (V := V) hnegx] using h
  · intro hnegx0
    have h : realLT (realAdd realZero x) (realAdd (realNeg x) x) :=
      realLT_add_right (V := V) hnegx0 hx
    simpa [realAdd_zero_left (V := V) hx, realAdd_left_neg (V := V) hx] using h

lemma realAdd_inverse_unique {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V))
    (hxy : realAdd x y = realZero) (hxz : realAdd x z = realZero) :
    y = z := by
  calc
    y = realAdd y realZero := by
          symm
          exact realAdd_zero_right (V := V) hy
    _ = realAdd y (realAdd x z) := by
          rw [hxz]
    _ = realAdd (realAdd y x) z := by
          rw [← realAdd_assoc (V := V) hy hx hz]
    _ = realAdd (realAdd x y) z := by
          rw [realAdd_comm (V := V) hy hx]
    _ = realAdd realZero z := by
          rw [hxy]
    _ = z := by
          rw [realAdd_zero_left (V := V) hz]

lemma realNeg_unique {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hxy : realAdd x y = realZero) :
    y = realNeg x := by
  exact realAdd_inverse_unique (V := V) hx hy
    (realNeg_mem_reals (V := V) hx) hxy (realAdd_right_neg (V := V) hx)

lemma realNeg_neg {x : V} (hx : x ∈ (reals : V)) :
    realNeg (realNeg x) = x := by
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have hEq : x = realNeg (realNeg x) :=
    realNeg_unique (V := V) hnegx hx (realAdd_left_neg (V := V) hx)
  exact hEq.symm

lemma realNeg_add {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realNeg (realAdd x y) = realAdd (realNeg x) (realNeg y) := by
  have hxy : realAdd x y ∈ (reals : V) := realAdd_mem_reals (V := V) hx hy
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  have hnegxy : realAdd (realNeg x) (realNeg y) ∈ (reals : V) :=
    realAdd_mem_reals (V := V) hnegx hnegy
  have hInv : realAdd (realAdd x y) (realAdd (realNeg x) (realNeg y)) = realZero := by
    calc
      realAdd (realAdd x y) (realAdd (realNeg x) (realNeg y))
          = realAdd x (realAdd y (realAdd (realNeg x) (realNeg y))) := by
              rw [realAdd_assoc (V := V) hx hy hnegxy]
      _ = realAdd x (realAdd (realNeg x) (realAdd y (realNeg y))) := by
            rw [← realAdd_assoc (V := V) hy hnegx hnegy]
            rw [realAdd_comm (V := V) hy hnegx]
            rw [realAdd_assoc (V := V) hnegx hy hnegy]
      _ = realAdd x (realAdd (realNeg x) realZero) := by
            rw [realAdd_right_neg (V := V) hy]
      _ = realAdd x (realNeg x) := by
            rw [realAdd_zero_right (V := V) hnegx]
      _ = realZero := by
            rw [realAdd_right_neg (V := V) hx]
  exact (realNeg_unique (V := V) hxy hnegxy hInv).symm

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_of_lt_zero_of_realLE_realZero {x p : V}
    (hx0 : realLE realZero x)
    (hpRat : p ∈ (rationals : V)) (hp0 : rationalLT p (rationalOfNat (0 : V))) :
    p ∈ x := by
  exact hx0.2.2 p <| (mem_realZero_iff (V := V)).2 ⟨hpRat, hp0⟩

lemma zero_mem_of_pos_mem_of_mem_reals {x p : V}
    (hx : x ∈ (reals : V)) (hp : p ∈ x) (hpPos : rationalPos p) :
    rationalOfNat (0 : V) ∈ x := by
  have hpRat : p ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx p hp
  have h0p : rationalLT (rationalOfNat (0 : V)) p :=
    (rationalPos_iff_zero_lt (V := V) hpRat).1 hpPos
  exact (mem_reals_iff (V := V)).1 hx |>.lower hp
    (rationalOfNat_mem_rationals (V := V) zero_mem_ω) h0p

lemma eq_zero_or_rationalPos_of_not_mem_of_realLE_realZero {x q : V}
    (hx0 : realLE realZero x)
    (hqRat : q ∈ (rationals : V)) (hqNot : q ∉ x) :
    q = rationalOfNat (0 : V) ∨ rationalPos q := by
  rcases rationalPos_zero_neg_trichotomy (V := V) hqRat with hqPos | hqZero | hqNeg
  · exact Or.inr hqPos
  · exact Or.inl hqZero
  · exfalso
    have hnegqRat : rationalNeg q ∈ (rationals : V) :=
      rationalNeg_mem_rationals (V := V) hqRat
    have h0ltNegq : rationalLT (rationalOfNat (0 : V)) (rationalNeg q) :=
      (rationalPos_iff_zero_lt (V := V) hnegqRat).1 hqNeg
    have hq0 : rationalLT q (rationalOfNat (0 : V)) := by
      simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hqRat] using
        (rationalLT_neg_neg (V := V) h0ltNegq)
    exact hqNot <| mem_of_lt_zero_of_realLE_realZero (V := V) hx0 hqRat hq0

/-- Multiplication of nonnegative real cuts: all negative rationals together with
those lying below a product of positive members. -/
noncomputable def realMulNonneg (x y : V) : V :=
  {p ∈ (rationals : V) ;
    rationalLT p (rationalOfNat (0 : V)) ∨
      ∃ a : V, a ∈ x ∧ rationalPos a ∧
        ∃ b : V, b ∈ y ∧ rationalPos b ∧ rationalLT p (rationalMul a b)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realMulNonneg_iff {p x y : V} :
    p ∈ realMulNonneg x y ↔
      p ∈ (rationals : V) ∧
        (rationalLT p (rationalOfNat (0 : V)) ∨
          ∃ a : V, a ∈ x ∧ rationalPos a ∧
            ∃ b : V, b ∈ y ∧ rationalPos b ∧ rationalLT p (rationalMul a b)) := by
  simp [realMulNonneg]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMulNonneg_subset_rationals (x y : V) :
    realMulNonneg x y ⊆ (rationals : V) := by
  intro p hp
  exact (mem_realMulNonneg_iff (V := V)).1 hp |>.1

lemma realMulNonneg_mem_reals {x y : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) :
    realMulNonneg x y ∈ (reals : V) := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hy : y ∈ (reals : V) := hy0.2.1
  rw [mem_reals_iff (V := V)]
  refine ⟨realMulNonneg_subset_rationals (V := V) x y, ?_, ?_, ?_, ?_⟩
  · have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
      rationalOfNat_mem_rationals (V := V) zero_mem_ω
    rcases exists_rational_lt (V := V) h0Rat with ⟨p, hpRat, hp0⟩
    exact ⟨p, (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩⟩
  · rcases exists_not_mem_of_mem_reals (V := V) hx with ⟨qx, hqxRat, hqxNot⟩
    rcases exists_not_mem_of_mem_reals (V := V) hy with ⟨qy, hqyRat, hqyNot⟩
    let r : V := rationalMul qx qy
    have hrRat : r ∈ (rationals : V) := by
      dsimp [r]
      exact rationalMul_mem_rationals (V := V) hqxRat hqyRat
    refine ⟨r, hrRat, ?_⟩
    intro hr
    rcases (mem_realMulNonneg_iff (V := V)).1 hr with
      ⟨_, hrNeg | ⟨a, ha, haPos, b, hb, hbPos, hrlt⟩⟩
    · rcases eq_zero_or_rationalPos_of_not_mem_of_realLE_realZero (V := V) hx0 hqxRat hqxNot with
        hqxZero | hqxPos
      · have hrZero : r = rationalOfNat (0 : V) := by
          dsimp [r]
          rw [hqxZero, rationalMul_zero_left (V := V) hqyRat]
        rw [hrZero] at hrNeg
        exact (rationalLT_asymm (V := V) hrNeg) hrNeg
      · rcases eq_zero_or_rationalPos_of_not_mem_of_realLE_realZero (V := V) hy0 hqyRat hqyNot with
          hqyZero | hqyPos
        · have hrZero : r = rationalOfNat (0 : V) := by
            dsimp [r]
            rw [hqyZero, rationalMul_zero_right (V := V) hqxRat]
          rw [hrZero] at hrNeg
          exact (rationalLT_asymm (V := V) hrNeg) hrNeg
        · have hrPos : rationalPos r := by
            dsimp [r]
            exact rationalMul_pos (V := V) hqxPos hqyPos
          have h0r : rationalLT (rationalOfNat (0 : V)) r :=
            (rationalPos_iff_zero_lt (V := V) hrRat).1 hrPos
          exact (rationalLT_asymm (V := V) hrNeg) h0r
    · rcases eq_zero_or_rationalPos_of_not_mem_of_realLE_realZero (V := V) hx0 hqxRat hqxNot with
        hqxZero | hqxPos
      · have h0xMem : rationalOfNat (0 : V) ∈ x :=
          zero_mem_of_pos_mem_of_mem_reals (V := V) hx ha haPos
        have hqxMem : qx ∈ x := by
          simpa [hqxZero] using h0xMem
        exact hqxNot hqxMem
      · rcases eq_zero_or_rationalPos_of_not_mem_of_realLE_realZero (V := V) hy0 hqyRat hqyNot with
          hqyZero | hqyPos
        · have h0yMem : rationalOfNat (0 : V) ∈ y :=
            zero_mem_of_pos_mem_of_mem_reals (V := V) hy hb hbPos
          have hqyMem : qy ∈ y := by
            simpa [hqyZero] using h0yMem
          exact hqyNot hqyMem
        · have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
          have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
          have haqx : rationalLT a qx :=
            rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha hqxRat hqxNot
          have hbqy : rationalLT b qy :=
            rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hy hb hqyRat hqyNot
          have habqx : rationalLT (rationalMul a b) (rationalMul qx b) :=
            rationalLT_mul_right_of_pos (V := V) haqx hbPos
          have hqxbqxy : rationalLT (rationalMul qx b) (rationalMul qx qy) :=
            rationalLT_mul_left_of_pos (V := V) hqxPos hbqy
          have habr : rationalLT (rationalMul a b) r := by
            dsimp [r]
            exact rationalLT_trans (V := V) habqx hqxbqxy
          exact (rationalLT_asymm (V := V) hrlt) habr
  · intro p hp q hqRat hqp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with
      ⟨_, hp0 | ⟨a, ha, haPos, b, hb, hbPos, hpab⟩⟩
    · exact (mem_realMulNonneg_iff (V := V)).2
        ⟨hqRat, Or.inl (rationalLT_trans (V := V) hqp hp0)⟩
    · exact (mem_realMulNonneg_iff (V := V)).2
        ⟨hqRat, Or.inr ⟨a, ha, haPos, b, hb, hbPos, rationalLT_trans (V := V) hqp hpab⟩⟩
  · intro p hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with
      ⟨_, hp0 | ⟨a, ha, haPos, b, hb, hbPos, hpab⟩⟩
    · rcases exists_rational_between (V := V) hp0 with ⟨q, hqRat, hpq, hq0⟩
      exact ⟨q, (mem_realMulNonneg_iff (V := V)).2 ⟨hqRat, Or.inl hq0⟩, hpq⟩
    · rcases exists_rational_between (V := V) hpab with ⟨q, hqRat, hpq, hqab⟩
      exact ⟨q, (mem_realMulNonneg_iff (V := V)).2
        ⟨hqRat, Or.inr ⟨a, ha, haPos, b, hb, hbPos, hqab⟩⟩, hpq⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_realMulNonneg_of_lt_mul {p x y a b : V}
    (hpRat : p ∈ (rationals : V))
    (ha : a ∈ x) (haPos : rationalPos a)
    (hb : b ∈ y) (hbPos : rationalPos b)
    (hpab : rationalLT p (rationalMul a b)) :
    p ∈ realMulNonneg x y := by
  exact (mem_realMulNonneg_iff (V := V)).2
    ⟨hpRat, Or.inr ⟨a, ha, haPos, b, hb, hbPos, hpab⟩⟩

lemma exists_lt_mul_of_mem_realMulNonneg_of_pos {p x y : V}
    (hp : p ∈ realMulNonneg x y) (hpPos : rationalPos p) :
    ∃ a : V, a ∈ x ∧ rationalPos a ∧
      ∃ b : V, b ∈ y ∧ rationalPos b ∧ rationalLT p (rationalMul a b) := by
  rcases (mem_realMulNonneg_iff (V := V)).1 hp with ⟨hpRat, hp0 | hMul⟩
  · have h0p : rationalLT (rationalOfNat (0 : V)) p :=
      (rationalPos_iff_zero_lt (V := V) hpRat).1 hpPos
    exact False.elim ((rationalLT_asymm (V := V) hp0) h0p)
  · exact hMul

lemma realZero_le_realMulNonneg {x y : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) :
    realLE realZero (realMulNonneg x y) := by
  refine ⟨realZero_mem_reals, realMulNonneg_mem_reals (V := V) hx0 hy0, ?_⟩
  intro p hp
  rcases (mem_realZero_iff (V := V)).1 hp with ⟨hpRat, hp0⟩
  exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩

lemma rationalMul_mem_realMulNonneg_of_pos {x y a b : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (ha : a ∈ x) (haPos : rationalPos a)
    (hb : b ∈ y) (hbPos : rationalPos b) :
    rationalMul a b ∈ realMulNonneg x y := by
  have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
  have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
  rcases (mem_reals_iff (V := V)).1 hy |>.noMax hb with ⟨b', hb', hbb'⟩
  have hb'Rat : b' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b' hb'
  have hb'Pos : rationalPos b' := by
    apply (rationalPos_iff_zero_lt (V := V) hb'Rat).2
    exact rationalLT_trans (V := V)
      ((rationalPos_iff_zero_lt (V := V) hbRat).1 hbPos) hbb'
  exact mem_realMulNonneg_of_lt_mul (V := V)
    (rationalMul_mem_rationals (V := V) haRat hbRat)
    ha haPos hb' hb'Pos <|
    by simpa using rationalLT_mul_left_of_pos (V := V) haPos hbb'

lemma realMulNonneg_assoc {x y z : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) (hz0 : realLE realZero z) :
    realMulNonneg (realMulNonneg x y) z = realMulNonneg x (realMulNonneg y z) := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hy : y ∈ (reals : V) := hy0.2.1
  have hz : z ∈ (reals : V) := hz0.2.1
  have hxy : realMulNonneg x y ∈ (reals : V) := realMulNonneg_mem_reals (V := V) hx0 hy0
  have hyz : realMulNonneg y z ∈ (reals : V) := realMulNonneg_mem_reals (V := V) hy0 hz0
  ext p
  constructor
  · intro hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with ⟨hpRat, hp0 | hmul⟩
    · exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩
    · rcases hmul with ⟨u, hu, huPos, c, hc, hcPos, hpuc⟩
      rcases exists_lt_mul_of_mem_realMulNonneg_of_pos (V := V) hu huPos with
        ⟨a, ha, haPos, b, hb, hbPos, huab⟩
      have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
      have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
      have hcRat : c ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz c hc
      have hbcIn : rationalMul b c ∈ realMulNonneg y z :=
        rationalMul_mem_realMulNonneg_of_pos (V := V) hy hz hb hbPos hc hcPos
      have hbcPos : rationalPos (rationalMul b c) :=
        rationalMul_pos (V := V) hbPos hcPos
      have hpabc : rationalLT p (rationalMul a (rationalMul b c)) := by
        have h1 : rationalLT (rationalMul u c) (rationalMul (rationalMul a b) c) :=
          rationalLT_mul_right_of_pos (V := V) huab hcPos
        have h2 : rationalLT p (rationalMul (rationalMul a b) c) :=
          rationalLT_trans (V := V) hpuc h1
        simpa [rationalMul_assoc (V := V) haRat hbRat hcRat] using h2
      exact mem_realMulNonneg_of_lt_mul (V := V) hpRat
        ha haPos hbcIn hbcPos hpabc
  · intro hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with ⟨hpRat, hp0 | hmul⟩
    · exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩
    · rcases hmul with ⟨a, ha, haPos, v, hv, hvPos, hpav⟩
      rcases exists_lt_mul_of_mem_realMulNonneg_of_pos (V := V) hv hvPos with
        ⟨b, hb, hbPos, c, hc, hcPos, hvbc⟩
      have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
      have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
      have hcRat : c ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz c hc
      have habIn : rationalMul a b ∈ realMulNonneg x y :=
        rationalMul_mem_realMulNonneg_of_pos (V := V) hx hy ha haPos hb hbPos
      have habPos : rationalPos (rationalMul a b) :=
        rationalMul_pos (V := V) haPos hbPos
      have hpabc : rationalLT p (rationalMul (rationalMul a b) c) := by
        have h1 : rationalLT (rationalMul a v) (rationalMul a (rationalMul b c)) :=
          rationalLT_mul_left_of_pos (V := V) haPos hvbc
        have h2 : rationalLT p (rationalMul a (rationalMul b c)) :=
          rationalLT_trans (V := V) hpav h1
        simpa [rationalMul_assoc (V := V) haRat hbRat hcRat] using h2
      exact mem_realMulNonneg_of_lt_mul (V := V) hpRat
        habIn habPos hc hcPos hpabc

lemma realLE_realZero_of_not_realZeroLE {x : V}
    (hx : x ∈ (reals : V)) (hx0 : ¬ realLE realZero x) :
    realLE x realZero := by
  rcases realLE_total (V := V) realZero_mem_reals hx with h0x | hx0'
  · exact False.elim (hx0 h0x)
  · exact hx0'

lemma realNeg_nonneg_of_nonpos {x : V}
    (hx0 : realLE x realZero) :
    realLE realZero (realNeg x) := by
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx0.1
  have h := realLE_add_right (V := V) hx0 hnegx
  simpa [realAdd_right_neg (V := V) hx0.1, realAdd_zero_left (V := V) hnegx] using h

lemma realNeg_nonpos_of_nonneg {x : V}
    (hx0 : realLE realZero x) :
    realLE (realNeg x) realZero := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have h := realLE_add_right (V := V) hx0 hnegx
  simpa [realAdd_zero_left (V := V) hnegx, realAdd_right_neg (V := V) hx] using h

/-- The absolute value of a real number. -/
noncomputable def realAbs (x : V) : V :=
  open Classical in if _hx0 : realLE realZero x then x else realNeg x

instance realAbs.definable : ℒₛₑₜ-function₁[V] realAbs := by
  have hR : ℒₛₑₜ-relation[V] (fun z x : V ↦
      (realLE realZero x ∧ z = x) ∨ (¬ realLE realZero x ∧ z = realNeg x)) := by
    letI : ℒₛₑₜ-function₁[V] realNeg := realNeg.definable
    definability
  have hEq : (fun z x : V ↦ z = realAbs x) =
      (fun z x : V ↦ (realLE realZero x ∧ z = x) ∨
        (¬ realLE realZero x ∧ z = realNeg x)) := by
    funext z x
    exact propext <| by
      by_cases hx0 : realLE realZero x
      · simp [realAbs, hx0]
      · simp [realAbs, hx0]
  show ℒₛₑₜ-relation[V] (fun z x : V ↦ z = realAbs x)
  exact hEq ▸ hR

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realAbs_eq_self_of_nonneg {x : V}
    (hx0 : realLE realZero x) :
    realAbs x = x := by
  simp [realAbs, hx0]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realAbs_eq_neg_of_not_nonneg {x : V}
    (hx0 : ¬ realLE realZero x) :
    realAbs x = realNeg x := by
  simp [realAbs, hx0]

lemma realAbs_nonneg {x : V}
    (hx : x ∈ (reals : V)) :
    realLE realZero (realAbs x) := by
  by_cases hx0 : realLE realZero x
  · simp [realAbs, hx0]
  · have hx0' : realLE x realZero :=
      realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    have h0negx : realLE realZero (realNeg x) :=
      realNeg_nonneg_of_nonpos (V := V) hx0'
    simpa [realAbs, hx0] using h0negx

lemma realAbs_mem_reals {x : V}
    (hx : x ∈ (reals : V)) :
    realAbs x ∈ (reals : V) :=
  (realAbs_nonneg (V := V) hx).2.1

lemma realAbs_zero :
    realAbs (realZero : V) = realZero := by
  exact realAbs_eq_self_of_nonneg (V := V) (realLE_refl (V := V) realZero_mem_reals)

lemma realLE_self_abs {x : V}
    (hx : x ∈ (reals : V)) :
    realLE x (realAbs x) := by
  by_cases hx0 : realLE realZero x
  · simpa [realAbs, hx0] using realLE_refl (V := V) hx
  · have hx0' : realLE x realZero :=
      realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    have h0negx : realLE realZero (realNeg x) :=
      realNeg_nonneg_of_nonpos (V := V) hx0'
    have hxnegx : realLE x (realNeg x) :=
      realLE_trans (V := V) hx0' h0negx
    simpa [realAbs, hx0] using hxnegx

lemma realLE_neg_abs {x : V}
    (hx : x ∈ (reals : V)) :
    realLE (realNeg x) (realAbs x) := by
  by_cases hx0 : realLE realZero x
  · have hnegx0 : realLE (realNeg x) realZero :=
      realNeg_nonpos_of_nonneg (V := V) hx0
    have hnegxx : realLE (realNeg x) x :=
      realLE_trans (V := V) hnegx0 hx0
    simpa [realAbs, hx0] using hnegxx
  · simpa [realAbs, hx0] using
      realLE_refl (V := V) (realNeg_mem_reals (V := V) hx)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realAbs_le_of_bounds {x y : V}
    (hx_le_y : realLE x y)
    (hnegx_le_y : realLE (realNeg x) y) :
    realLE (realAbs x) y := by
  by_cases hx0 : realLE realZero x
  · simpa [realAbs, hx0] using hx_le_y
  · simpa [realAbs, hx0] using hnegx_le_y

lemma realAbs_neg {x : V}
    (hx : x ∈ (reals : V)) :
    realAbs (realNeg x) = realAbs x := by
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  apply realLE_antisymm (V := V)
  · refine realAbs_le_of_bounds (V := V) (x := realNeg x) (y := realAbs x) ?_ ?_
    · exact realLE_neg_abs (V := V) hx
    · simpa [realNeg_neg (V := V) hx] using realLE_self_abs (V := V) hx
  · refine realAbs_le_of_bounds (V := V) (x := x) (y := realAbs (realNeg x)) ?_ ?_
    · simpa [realNeg_neg (V := V) hx] using realLE_neg_abs (V := V) hnegx
    · exact realLE_self_abs (V := V) hnegx

lemma realAbs_eq_zero {x : V}
    (hx : x ∈ (reals : V)) (hAbs : realAbs x = realZero) :
    x = realZero := by
  have hx0 : realLE x realZero := by
    simpa [hAbs] using realLE_self_abs (V := V) hx
  have hnegx0 : realLE (realNeg x) realZero := by
    simpa [hAbs] using realLE_neg_abs (V := V) hx
  have h0x : realLE realZero x := by
    have h0negneg : realLE realZero (realNeg (realNeg x)) :=
      realNeg_nonneg_of_nonpos (V := V) hnegx0
    simpa [realNeg_neg (V := V) hx] using h0negneg
  exact realLE_antisymm (V := V) hx0 h0x

lemma realAbs_add_le_add_abs {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE (realAbs (realAdd x y)) (realAdd (realAbs x) (realAbs y)) := by
  have hAbsx : realAbs x ∈ (reals : V) := realAbs_mem_reals (V := V) hx
  have hAbsy : realAbs y ∈ (reals : V) := realAbs_mem_reals (V := V) hy
  have hNegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have hNegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  have hxy : realAdd x y ∈ (reals : V) := realAdd_mem_reals (V := V) hx hy
  have hxAbs : realLE x (realAbs x) := realLE_self_abs (V := V) hx
  have hyAbs : realLE y (realAbs y) := realLE_self_abs (V := V) hy
  have hnegxAbs : realLE (realNeg x) (realAbs x) := realLE_neg_abs (V := V) hx
  have hnegyAbs : realLE (realNeg y) (realAbs y) := realLE_neg_abs (V := V) hy
  have hsum_le_abs : realLE (realAdd x y) (realAdd (realAbs x) (realAbs y)) := by
    have h₁ : realLE (realAdd x y) (realAdd (realAbs x) y) :=
      realLE_add_right (V := V) hxAbs hy
    have h₂ : realLE (realAdd (realAbs x) y) (realAdd (realAbs x) (realAbs y)) :=
      realLE_add_left (V := V) hAbsx hyAbs
    exact realLE_trans (V := V) h₁ h₂
  have hnegsum_le_abs :
      realLE (realNeg (realAdd x y)) (realAdd (realAbs x) (realAbs y)) := by
    have h₁ : realLE (realAdd (realNeg x) (realNeg y))
        (realAdd (realAbs x) (realNeg y)) :=
      realLE_add_right (V := V) hnegxAbs hNegy
    have h₂ : realLE (realAdd (realAbs x) (realNeg y))
        (realAdd (realAbs x) (realAbs y)) :=
      realLE_add_left (V := V) hAbsx hnegyAbs
    have hsum : realLE (realAdd (realNeg x) (realNeg y))
        (realAdd (realAbs x) (realAbs y)) :=
      realLE_trans (V := V) h₁ h₂
    simpa [realNeg_add (V := V) hx hy] using hsum
  exact realAbs_le_of_bounds (V := V) hsum_le_abs hnegsum_le_abs

noncomputable def realMul (x y : V) : V :=
  open Classical in if _hx0 : realLE realZero x then
    if _hy0 : realLE realZero y then
      realMulNonneg x y
    else
      realNeg (realMulNonneg x (realNeg y))
  else
    if _hy0 : realLE realZero y then
      realNeg (realMulNonneg (realNeg x) y)
    else
      realMulNonneg (realNeg x) (realNeg y)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMul_eq_realMulNonneg_of_nonneg {x y : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) :
    realMul x y = realMulNonneg x y := by
  simp [realMul, hx0, hy0]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMul_eq_realNeg_realMulNonneg_right {x y : V}
    (hx0 : realLE realZero x) (hy0 : ¬ realLE realZero y) :
    realMul x y = realNeg (realMulNonneg x (realNeg y)) := by
  simp [realMul, hx0, hy0]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMul_eq_realNeg_realMulNonneg_left {x y : V}
    (hx0 : ¬ realLE realZero x) (hy0 : realLE realZero y) :
    realMul x y = realNeg (realMulNonneg (realNeg x) y) := by
  simp [realMul, hx0, hy0]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realMul_eq_realMulNonneg_neg_neg {x y : V}
    (hx0 : ¬ realLE realZero x) (hy0 : ¬ realLE realZero y) :
    realMul x y = realMulNonneg (realNeg x) (realNeg y) := by
  simp [realMul, hx0, hy0]

lemma realMul_mem_reals {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMul x y ∈ (reals : V) := by
  by_cases hx0 : realLE realZero x
  · by_cases hy0 : realLE realZero y
    · simpa [realMul, hx0, hy0] using
        realMulNonneg_mem_reals (V := V) hx0 hy0
    · have hy0' : realLE y realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hy hy0
      have h0negy : realLE realZero (realNeg y) :=
        realNeg_nonneg_of_nonpos (V := V) hy0'
      have hxy : realMulNonneg x (realNeg y) ∈ (reals : V) :=
        realMulNonneg_mem_reals (V := V) hx0 h0negy
      simpa [realMul, hx0, hy0] using
        realNeg_mem_reals (V := V) hxy
  · have hx0' : realLE x realZero :=
      realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    by_cases hy0 : realLE realZero y
    · have h0negx : realLE realZero (realNeg x) :=
        realNeg_nonneg_of_nonpos (V := V) hx0'
      have hxy : realMulNonneg (realNeg x) y ∈ (reals : V) :=
        realMulNonneg_mem_reals (V := V) h0negx hy0
      simpa [realMul, hx0, hy0] using
        realNeg_mem_reals (V := V) hxy
    · have hy0' : realLE y realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hy hy0
      have h0negx : realLE realZero (realNeg x) :=
        realNeg_nonneg_of_nonpos (V := V) hx0'
      have h0negy : realLE realZero (realNeg y) :=
        realNeg_nonneg_of_nonpos (V := V) hy0'
      simpa [realMul, hx0, hy0] using
        realMulNonneg_mem_reals (V := V) h0negx h0negy

lemma realMulNonneg_realOfRational {p q : V}
    (hp : p ∈ (rationals : V)) (hq : q ∈ (rationals : V))
    (hp0 : rationalLE (rationalOfNat (0 : V)) p)
    (hq0 : rationalLE (rationalOfNat (0 : V)) q) :
    realMulNonneg (realOfRational p) (realOfRational q) =
      realOfRational (rationalMul p q) := by
  ext r
  constructor
  · intro hr
    rcases (mem_realMulNonneg_iff (V := V)).1 hr with
      ⟨hrRat, hr0 | ⟨a, ha, haPos, b, hb, hbPos, hrab⟩⟩
    · exact (mem_realOfRational_iff (V := V)).2 ⟨hrRat,
        rationalLT_of_rationalLT_of_rationalLE (V := V) hr0
          (rationalLE_zero_mul_nonneg (V := V) hp0 hq0)⟩
    · rcases (mem_realOfRational_iff (V := V)).1 ha with ⟨haRat, hap⟩
      rcases (mem_realOfRational_iff (V := V)).1 hb with ⟨hbRat, hbq⟩
      have h0a : rationalLT (rationalOfNat (0 : V)) a :=
        (rationalPos_iff_zero_lt (V := V) haRat).1 haPos
      have h0b : rationalLT (rationalOfNat (0 : V)) b :=
        (rationalPos_iff_zero_lt (V := V) hbRat).1 hbPos
      have h0p : rationalLT (rationalOfNat (0 : V)) p :=
        rationalLT_trans (V := V) h0a hap
      have h0q : rationalLT (rationalOfNat (0 : V)) q :=
        rationalLT_trans (V := V) h0b hbq
      have hpPos : rationalPos p := (rationalPos_iff_zero_lt (V := V) hp).2 h0p
      have hqPos : rationalPos q := (rationalPos_iff_zero_lt (V := V) hq).2 h0q
      have habpb : rationalLT (rationalMul a b) (rationalMul p b) :=
        rationalLT_mul_right_of_pos (V := V) hap hbPos
      have hpbpq : rationalLT (rationalMul p b) (rationalMul p q) :=
        rationalLT_mul_left_of_pos (V := V) hpPos hbq
      exact (mem_realOfRational_iff (V := V)).2 ⟨hrRat,
        rationalLT_trans (V := V) hrab <|
          rationalLT_trans (V := V) habpb hpbpq⟩
  · intro hr
    rcases (mem_realOfRational_iff (V := V)).1 hr with ⟨hrRat, hrpq⟩
    rcases rationalPos_zero_neg_trichotomy (V := V) hrRat with hrPos | hrZero | hrNeg
    · have h0r : rationalLE (rationalOfNat (0 : V)) r :=
        rationalLE_of_rationalLT (V := V) <|
          (rationalPos_iff_zero_lt (V := V) hrRat).1 hrPos
      have hpqRat : rationalMul p q ∈ (rationals : V) :=
        rationalMul_mem_rationals (V := V) hp hq
      have h0pq : rationalLT (rationalOfNat (0 : V)) (rationalMul p q) :=
        rationalLT_of_rationalLE_of_rationalLT (V := V) h0r hrpq
      have hp0ne : p ≠ rationalOfNat (0 : V) := by
        intro hpEq
        rw [hpEq, rationalMul_zero_left (V := V) hq] at h0pq
        exact (rationalLT_asymm (V := V) h0pq) h0pq
      have hq0ne : q ≠ rationalOfNat (0 : V) := by
        intro hqEq
        rw [hqEq, rationalMul_zero_right (V := V) hp] at h0pq
        exact (rationalLT_asymm (V := V) h0pq) h0pq
      have hpPos : rationalPos p := rationalPos_of_nonneg_ne_zero (V := V) hp0 hp0ne
      have hqPos : rationalPos q := rationalPos_of_nonneg_ne_zero (V := V) hq0 hq0ne
      rcases exists_rationalMul_inverse_of_pos (V := V) hqPos with
        ⟨qInv, hqInvRat, hqInvPos, hqInvEq⟩
      have h0qInv : rationalLE (rationalOfNat (0 : V)) qInv :=
        rationalLE_of_rationalLT (V := V) <|
          (rationalPos_iff_zero_lt (V := V) hqInvRat).1 hqInvPos
      let s : V := rationalMul r qInv
      have hsRat : s ∈ (rationals : V) := by
        dsimp [s]
        exact rationalMul_mem_rationals (V := V) hrRat hqInvRat
      have hs0 : rationalLE (rationalOfNat (0 : V)) s := by
        dsimp [s]
        exact rationalLE_zero_mul_nonneg (V := V) h0r h0qInv
      have hsltp : rationalLT s p := by
        dsimp [s]
        have h := rationalLT_mul_right_of_pos (V := V) hrpq hqInvPos
        calc
          rationalLT (rationalMul r qInv) (rationalMul (rationalMul p q) qInv) := h
          _ = rationalMul p (rationalMul q qInv) := by
                rw [rationalMul_assoc (V := V) hp hq hqInvRat]
          _ = rationalMul p (rationalOfNat (1 : V)) := by rw [hqInvEq]
          _ = p := by rw [rationalMul_one_right (V := V) hp]
      let a : V := rationalMid s p
      have haRat : a ∈ (rationals : V) := by
        dsimp [a]
        exact rationalMid_mem_rationals (V := V) hsRat hp
      have hsltA : rationalLT s a := by
        dsimp [a]
        exact (rationalMid_between (V := V) hsltp).1
      have hAltp : rationalLT a p := by
        dsimp [a]
        exact (rationalMid_between (V := V) hsltp).2
      have haPos : rationalPos a := by
        dsimp [a]
        exact rationalMid_pos_of_nonneg_lt (V := V) hs0 hsltp
      have hsqEq : rationalMul s q = r := by
        dsimp [s]
        calc
          rationalMul (rationalMul r qInv) q = rationalMul r (rationalMul qInv q) := by
                rw [rationalMul_assoc (V := V) hrRat hqInvRat hq]
          _ = rationalMul r (rationalMul q qInv) := by
                rw [rationalMul_comm (V := V) hqInvRat hq]
          _ = rationalMul r (rationalOfNat (1 : V)) := by rw [hqInvEq]
          _ = r := by rw [rationalMul_one_right (V := V) hrRat]
      have hrltaq : rationalLT r (rationalMul a q) := by
        have hsqaq : rationalLT (rationalMul s q) (rationalMul a q) :=
          rationalLT_mul_right_of_pos (V := V) hsltA hqPos
        simpa [hsqEq] using hsqaq
      rcases exists_rationalMul_inverse_of_pos (V := V) haPos with
        ⟨aInv, haInvRat, haInvPos, haInvEq⟩
      have h0aInv : rationalLE (rationalOfNat (0 : V)) aInv :=
        rationalLE_of_rationalLT (V := V) <|
          (rationalPos_iff_zero_lt (V := V) haInvRat).1 haInvPos
      let t : V := rationalMul r aInv
      have htRat : t ∈ (rationals : V) := by
        dsimp [t]
        exact rationalMul_mem_rationals (V := V) hrRat haInvRat
      have ht0 : rationalLE (rationalOfNat (0 : V)) t := by
        dsimp [t]
        exact rationalLE_zero_mul_nonneg (V := V) h0r h0aInv
      have htltq : rationalLT t q := by
        dsimp [t]
        have h :=
          rationalLT_mul_right_of_pos (V := V) hrltaq haInvPos
        calc
          rationalLT (rationalMul r aInv) (rationalMul (rationalMul a q) aInv) := h
          _ = rationalMul a (rationalMul q aInv) := by
                rw [rationalMul_assoc (V := V) haRat hq haInvRat]
          _ = rationalMul a (rationalMul aInv q) := by
                rw [rationalMul_comm (V := V) hq haInvRat]
          _ = rationalMul (rationalMul a aInv) q := by
                symm
                rw [rationalMul_assoc (V := V) haRat haInvRat hq]
          _ = rationalMul (rationalOfNat (1 : V)) q := by rw [haInvEq]
          _ = q := by rw [rationalMul_one_left (V := V) hq]
      let b : V := rationalMid t q
      have hbRat : b ∈ (rationals : V) := by
        dsimp [b]
        exact rationalMid_mem_rationals (V := V) htRat hq
      have htltb : rationalLT t b := by
        dsimp [b]
        exact (rationalMid_between (V := V) htltq).1
      have hbltq : rationalLT b q := by
        dsimp [b]
        exact (rationalMid_between (V := V) htltq).2
      have hbPos : rationalPos b := by
        dsimp [b]
        exact rationalMid_pos_of_nonneg_lt (V := V) ht0 htltq
      have hatEq : rationalMul a t = r := by
        dsimp [t]
        calc
          rationalMul a (rationalMul r aInv) = rationalMul (rationalMul a r) aInv := by
                symm
                rw [rationalMul_assoc (V := V) haRat hrRat haInvRat]
          _ = rationalMul (rationalMul r a) aInv := by
                rw [rationalMul_comm (V := V) haRat hrRat]
          _ = rationalMul r (rationalMul a aInv) := by
                rw [rationalMul_assoc (V := V) hrRat haRat haInvRat]
          _ = rationalMul r (rationalOfNat (1 : V)) := by rw [haInvEq]
          _ = r := by rw [rationalMul_one_right (V := V) hrRat]
      have hltab : rationalLT r (rationalMul a b) := by
        have hAtab : rationalLT (rationalMul a t) (rationalMul a b) :=
          rationalLT_mul_left_of_pos (V := V) haPos htltb
        simpa [hatEq] using hAtab
      exact (mem_realMulNonneg_iff (V := V)).2 ⟨hrRat, Or.inr
        ⟨a, (mem_realOfRational_iff (V := V)).2 ⟨haRat, hAltp⟩, haPos,
         b, (mem_realOfRational_iff (V := V)).2 ⟨hbRat, hbltq⟩, hbPos, hltab⟩⟩
    · have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
        rationalOfNat_mem_rationals (V := V) zero_mem_ω
      have h0r : rationalLE (rationalOfNat (0 : V)) r := ⟨h0Rat, hrRat, Or.inl hrZero.symm⟩
      have hpqRat : rationalMul p q ∈ (rationals : V) :=
        rationalMul_mem_rationals (V := V) hp hq
      have h0pq : rationalLT (rationalOfNat (0 : V)) (rationalMul p q) :=
        rationalLT_of_rationalLE_of_rationalLT (V := V) h0r hrpq
      have hp0ne : p ≠ rationalOfNat (0 : V) := by
        intro hpEq
        rw [hpEq, rationalMul_zero_left (V := V) hq] at h0pq
        exact (rationalLT_asymm (V := V) h0pq) h0pq
      have hq0ne : q ≠ rationalOfNat (0 : V) := by
        intro hqEq
        rw [hqEq, rationalMul_zero_right (V := V) hp] at h0pq
        exact (rationalLT_asymm (V := V) h0pq) h0pq
      have hpPos : rationalPos p := rationalPos_of_nonneg_ne_zero (V := V) hp0 hp0ne
      have hqPos : rationalPos q := rationalPos_of_nonneg_ne_zero (V := V) hq0 hq0ne
      rcases exists_rationalMul_inverse_of_pos (V := V) hqPos with
        ⟨qInv, hqInvRat, hqInvPos, hqInvEq⟩
      have h0qInv : rationalLE (rationalOfNat (0 : V)) qInv :=
        rationalLE_of_rationalLT (V := V) <|
          (rationalPos_iff_zero_lt (V := V) hqInvRat).1 hqInvPos
      let s : V := rationalMul r qInv
      have hsRat : s ∈ (rationals : V) := by
        dsimp [s]
        exact rationalMul_mem_rationals (V := V) hrRat hqInvRat
      have hs0 : rationalLE (rationalOfNat (0 : V)) s := by
        dsimp [s]
        exact rationalLE_zero_mul_nonneg (V := V) h0r h0qInv
      have hsltp : rationalLT s p := by
        dsimp [s]
        have h := rationalLT_mul_right_of_pos (V := V) hrpq hqInvPos
        calc
          rationalLT (rationalMul r qInv) (rationalMul (rationalMul p q) qInv) := h
          _ = rationalMul p (rationalMul q qInv) := by
                rw [rationalMul_assoc (V := V) hp hq hqInvRat]
          _ = rationalMul p (rationalOfNat (1 : V)) := by rw [hqInvEq]
          _ = p := by rw [rationalMul_one_right (V := V) hp]
      let a : V := rationalMid s p
      have haRat : a ∈ (rationals : V) := by
        dsimp [a]
        exact rationalMid_mem_rationals (V := V) hsRat hp
      have hsltA : rationalLT s a := by
        dsimp [a]
        exact (rationalMid_between (V := V) hsltp).1
      have hAltp : rationalLT a p := by
        dsimp [a]
        exact (rationalMid_between (V := V) hsltp).2
      have haPos : rationalPos a := by
        dsimp [a]
        exact rationalMid_pos_of_nonneg_lt (V := V) hs0 hsltp
      have hsqEq : rationalMul s q = r := by
        dsimp [s]
        calc
          rationalMul (rationalMul r qInv) q = rationalMul r (rationalMul qInv q) := by
                rw [rationalMul_assoc (V := V) hrRat hqInvRat hq]
          _ = rationalMul r (rationalMul q qInv) := by
                rw [rationalMul_comm (V := V) hqInvRat hq]
          _ = rationalMul r (rationalOfNat (1 : V)) := by rw [hqInvEq]
          _ = r := by rw [rationalMul_one_right (V := V) hrRat]
      have hrltaq : rationalLT r (rationalMul a q) := by
        have hsqaq : rationalLT (rationalMul s q) (rationalMul a q) :=
          rationalLT_mul_right_of_pos (V := V) hsltA hqPos
        simpa [hsqEq] using hsqaq
      rcases exists_rationalMul_inverse_of_pos (V := V) haPos with
        ⟨aInv, haInvRat, haInvPos, haInvEq⟩
      have h0aInv : rationalLE (rationalOfNat (0 : V)) aInv :=
        rationalLE_of_rationalLT (V := V) <|
          (rationalPos_iff_zero_lt (V := V) haInvRat).1 haInvPos
      let t : V := rationalMul r aInv
      have htRat : t ∈ (rationals : V) := by
        dsimp [t]
        exact rationalMul_mem_rationals (V := V) hrRat haInvRat
      have ht0 : rationalLE (rationalOfNat (0 : V)) t := by
        dsimp [t]
        exact rationalLE_zero_mul_nonneg (V := V) h0r h0aInv
      have htltq : rationalLT t q := by
        dsimp [t]
        have h :=
          rationalLT_mul_right_of_pos (V := V) hrltaq haInvPos
        calc
          rationalLT (rationalMul r aInv) (rationalMul (rationalMul a q) aInv) := h
          _ = rationalMul a (rationalMul q aInv) := by
                rw [rationalMul_assoc (V := V) haRat hq haInvRat]
          _ = rationalMul a (rationalMul aInv q) := by
                rw [rationalMul_comm (V := V) hq haInvRat]
          _ = rationalMul (rationalMul a aInv) q := by
                symm
                rw [rationalMul_assoc (V := V) haRat haInvRat hq]
          _ = rationalMul (rationalOfNat (1 : V)) q := by rw [haInvEq]
          _ = q := by rw [rationalMul_one_left (V := V) hq]
      let b : V := rationalMid t q
      have hbRat : b ∈ (rationals : V) := by
        dsimp [b]
        exact rationalMid_mem_rationals (V := V) htRat hq
      have htltb : rationalLT t b := by
        dsimp [b]
        exact (rationalMid_between (V := V) htltq).1
      have hbltq : rationalLT b q := by
        dsimp [b]
        exact (rationalMid_between (V := V) htltq).2
      have hbPos : rationalPos b := by
        dsimp [b]
        exact rationalMid_pos_of_nonneg_lt (V := V) ht0 htltq
      have hatEq : rationalMul a t = r := by
        dsimp [t]
        calc
          rationalMul a (rationalMul r aInv) = rationalMul (rationalMul a r) aInv := by
                symm
                rw [rationalMul_assoc (V := V) haRat hrRat haInvRat]
          _ = rationalMul (rationalMul r a) aInv := by
                rw [rationalMul_comm (V := V) haRat hrRat]
          _ = rationalMul r (rationalMul a aInv) := by
                rw [rationalMul_assoc (V := V) hrRat haRat haInvRat]
          _ = rationalMul r (rationalOfNat (1 : V)) := by rw [haInvEq]
          _ = r := by rw [rationalMul_one_right (V := V) hrRat]
      have hltab : rationalLT r (rationalMul a b) := by
        have hAtab : rationalLT (rationalMul a t) (rationalMul a b) :=
          rationalLT_mul_left_of_pos (V := V) haPos htltb
        simpa [hatEq] using hAtab
      exact (mem_realMulNonneg_iff (V := V)).2 ⟨hrRat, Or.inr
        ⟨a, (mem_realOfRational_iff (V := V)).2 ⟨haRat, hAltp⟩, haPos,
         b, (mem_realOfRational_iff (V := V)).2 ⟨hbRat, hbltq⟩, hbPos, hltab⟩⟩
    · have hnegRat : rationalNeg r ∈ (rationals : V) :=
        rationalNeg_mem_rationals (V := V) hrRat
      have h0neg : rationalLT (rationalOfNat (0 : V)) (rationalNeg r) :=
        (rationalPos_iff_zero_lt (V := V) hnegRat).1 hrNeg
      have hr0 : rationalLT r (rationalOfNat (0 : V)) := by
        simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hrRat] using
          (rationalLT_neg_neg (V := V) h0neg)
      exact (mem_realMulNonneg_iff (V := V)).2 ⟨hrRat, Or.inl hr0⟩

lemma realMul_realOfRational {p q : V}
    (hp : p ∈ (rationals : V)) (hq : q ∈ (rationals : V)) :
    realMul (realOfRational p) (realOfRational q) =
      realOfRational (rationalMul p q) := by
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  by_cases hp0 : rationalLE (rationalOfNat (0 : V)) p
  · have hp0Real : realLE realZero (realOfRational p) :=
      (realZero_le_realOfRational_iff (V := V) hp).2 hp0
    by_cases hq0 : rationalLE (rationalOfNat (0 : V)) q
    · have hq0Real : realLE realZero (realOfRational q) :=
        (realZero_le_realOfRational_iff (V := V) hq).2 hq0
      rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hp0Real hq0Real]
      exact realMulNonneg_realOfRational (V := V) hp hq hp0 hq0
    · have hq0Real : ¬ realLE realZero (realOfRational q) := by
        intro h
        exact hq0 ((realZero_le_realOfRational_iff (V := V) hq).1 h)
      have hq0' : rationalLE q (rationalOfNat (0 : V)) := by
        rcases rationalLE_total (V := V) hq h0Rat with hq0' | h0q
        · exact hq0'
        · exact False.elim (hq0 h0q)
      have h0negq : rationalLE (rationalOfNat (0 : V)) (rationalNeg q) :=
        rationalNeg_nonneg_of_nonpos (V := V) hq0'
      rw [realMul_eq_realNeg_realMulNonneg_right (V := V) hp0Real hq0Real]
      rw [realNeg_realOfRational (V := V) hq]
      rw [realMulNonneg_realOfRational (V := V) hp
        (rationalNeg_mem_rationals (V := V) hq) hp0 h0negq]
      rw [realNeg_realOfRational (V := V)
        (rationalMul_mem_rationals (V := V) hp
          (rationalNeg_mem_rationals (V := V) hq))]
      rw [rationalMul_neg_right (V := V) hp hq]
      rw [rationalNeg_neg (V := V) (rationalMul_mem_rationals (V := V) hp hq)]
  · have hp0Real : ¬ realLE realZero (realOfRational p) := by
      intro h
      exact hp0 ((realZero_le_realOfRational_iff (V := V) hp).1 h)
    have hp0' : rationalLE p (rationalOfNat (0 : V)) := by
      rcases rationalLE_total (V := V) hp h0Rat with hp0' | h0p
      · exact hp0'
      · exact False.elim (hp0 h0p)
    by_cases hq0 : rationalLE (rationalOfNat (0 : V)) q
    · have hq0Real : realLE realZero (realOfRational q) :=
        (realZero_le_realOfRational_iff (V := V) hq).2 hq0
      have h0negp : rationalLE (rationalOfNat (0 : V)) (rationalNeg p) :=
        rationalNeg_nonneg_of_nonpos (V := V) hp0'
      rw [realMul_eq_realNeg_realMulNonneg_left (V := V) hp0Real hq0Real]
      rw [realNeg_realOfRational (V := V) hp]
      rw [realMulNonneg_realOfRational (V := V)
        (rationalNeg_mem_rationals (V := V) hp) hq h0negp hq0]
      rw [realNeg_realOfRational (V := V)
        (rationalMul_mem_rationals (V := V)
          (rationalNeg_mem_rationals (V := V) hp) hq)]
      rw [rationalMul_neg_left (V := V) hp hq]
      rw [rationalNeg_neg (V := V) (rationalMul_mem_rationals (V := V) hp hq)]
    · have hq0Real : ¬ realLE realZero (realOfRational q) := by
        intro h
        exact hq0 ((realZero_le_realOfRational_iff (V := V) hq).1 h)
      have hq0' : rationalLE q (rationalOfNat (0 : V)) := by
        rcases rationalLE_total (V := V) hq h0Rat with hq0' | h0q
        · exact hq0'
        · exact False.elim (hq0 h0q)
      have h0negp : rationalLE (rationalOfNat (0 : V)) (rationalNeg p) :=
        rationalNeg_nonneg_of_nonpos (V := V) hp0'
      have h0negq : rationalLE (rationalOfNat (0 : V)) (rationalNeg q) :=
        rationalNeg_nonneg_of_nonpos (V := V) hq0'
      rw [realMul_eq_realMulNonneg_neg_neg (V := V) hp0Real hq0Real]
      rw [realNeg_realOfRational (V := V) hp]
      rw [realNeg_realOfRational (V := V) hq]
      rw [realMulNonneg_realOfRational (V := V)
        (rationalNeg_mem_rationals (V := V) hp)
        (rationalNeg_mem_rationals (V := V) hq)
        h0negp h0negq]
      rw [rationalMul_neg_neg (V := V) hp hq]

lemma realMulNonneg_comm {x y : V} :
    realMulNonneg x y = realMulNonneg y x := by
  ext p
  constructor
  · intro hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with ⟨hpRat, hp0 | hmul⟩
    · exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩
    · rcases hmul with ⟨a, ha, haPos, b, hb, hbPos, hpab⟩
      refine (mem_realMulNonneg_iff (V := V)).2 ?_
      refine ⟨hpRat, Or.inr ?_⟩
      refine ⟨b, hb, hbPos, a, ha, haPos, ?_⟩
      simpa [rationalMul_comm (V := V)
        (rationalPos_mem_rationals (V := V) haPos)
        (rationalPos_mem_rationals (V := V) hbPos)] using hpab
  · intro hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with ⟨hpRat, hp0 | hmul⟩
    · exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩
    · rcases hmul with ⟨a, ha, haPos, b, hb, hbPos, hpab⟩
      refine (mem_realMulNonneg_iff (V := V)).2 ?_
      refine ⟨hpRat, Or.inr ?_⟩
      refine ⟨b, hb, hbPos, a, ha, haPos, ?_⟩
      simpa [rationalMul_comm (V := V)
        (rationalPos_mem_rationals (V := V) haPos)
        (rationalPos_mem_rationals (V := V) hbPos)] using hpab

lemma realMul_comm {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMul x y = realMul y x := by
  by_cases hx0 : realLE realZero x
  · by_cases hy0 : realLE realZero y
    · rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hy0]
      rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hy0 hx0]
      exact realMulNonneg_comm (V := V)
    · have hxy : y ∈ (reals : V) := hy
      have hy0' : realLE y realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hxy hy0
      have h0negy : realLE realZero (realNeg y) :=
        realNeg_nonneg_of_nonpos (V := V) hy0'
      rw [realMul_eq_realNeg_realMulNonneg_right (V := V) hx0 hy0]
      rw [realMul_eq_realNeg_realMulNonneg_left (V := V) hy0 hx0]
      rw [realMulNonneg_comm (V := V) (x := x) (y := realNeg y)]
  · have hx0' : realLE x realZero :=
      realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    by_cases hy0 : realLE realZero y
    · have h0negx : realLE realZero (realNeg x) :=
        realNeg_nonneg_of_nonpos (V := V) hx0'
      rw [realMul_eq_realNeg_realMulNonneg_left (V := V) hx0 hy0]
      rw [realMul_eq_realNeg_realMulNonneg_right (V := V) hy0 hx0]
      rw [realMulNonneg_comm (V := V) (x := realNeg x) (y := y)]
    · have hy0' : realLE y realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hy hy0
      have h0negx : realLE realZero (realNeg x) :=
        realNeg_nonneg_of_nonpos (V := V) hx0'
      have h0negy : realLE realZero (realNeg y) :=
        realNeg_nonneg_of_nonpos (V := V) hy0'
      rw [realMul_eq_realMulNonneg_neg_neg (V := V) hx0 hy0]
      rw [realMul_eq_realMulNonneg_neg_neg (V := V) hy0 hx0]
      rw [realMulNonneg_comm (V := V) (x := realNeg x) (y := realNeg y)]

lemma realNeg_zero :
    realNeg (realZero : V) = realZero := by
  rw [realZero]
  rw [realNeg_realOfRational (V := V)
    (rationalOfNat_mem_rationals (V := V) zero_mem_ω)]
  rw [rationalNeg_zero (V := V)]

lemma realMulNonneg_zero_right (x : V) :
    realMulNonneg x realZero = realZero := by
  ext p
  constructor
  · intro hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with
      ⟨hpRat, hp0 | ⟨a, ha, haPos, b, hb, hbPos, hpab⟩⟩
    · exact (mem_realZero_iff (V := V)).2 ⟨hpRat, hp0⟩
    · rcases (mem_realZero_iff (V := V)).1 hb with ⟨hbRat, hb0⟩
      have h0b : rationalLT (rationalOfNat (0 : V)) b :=
        (rationalPos_iff_zero_lt (V := V) hbRat).1 hbPos
      exact False.elim ((rationalLT_asymm (V := V) hb0) h0b)
  · intro hp
    rcases (mem_realZero_iff (V := V)).1 hp with ⟨hpRat, hp0⟩
    exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩

lemma realMulNonneg_zero_left (x : V) :
    realMulNonneg realZero x = realZero := by
  rw [realMulNonneg_comm (V := V) (x := realZero) (y := x)]
  exact realMulNonneg_zero_right (V := V) x

lemma realMul_zero_right {x : V} :
    realMul x realZero = realZero := by
  have h00 : realLE realZero realZero :=
    realLE_refl (V := V) realZero_mem_reals
  by_cases hx0 : realLE realZero x
  · rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 h00]
    exact realMulNonneg_zero_right (V := V) x
  · rw [realMul_eq_realNeg_realMulNonneg_left (V := V) hx0 h00]
    rw [realMulNonneg_zero_right (V := V) (realNeg x)]
    exact realNeg_zero (V := V)

lemma realMul_zero_left {x : V} (hx : x ∈ (reals : V)) :
    realMul realZero x = realZero := by
  rw [realMul_comm (V := V) realZero_mem_reals hx]
  exact realMul_zero_right

lemma realMul_assoc_of_nonneg {x y z : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) (hz0 : realLE realZero z) :
    realMul (realMul x y) z = realMul x (realMul y z) := by
  have hxy0 : realLE realZero (realMul x y) := by
    rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hy0]
    exact realZero_le_realMulNonneg (V := V) hx0 hy0
  have hyz0 : realLE realZero (realMul y z) := by
    rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hy0 hz0]
    exact realZero_le_realMulNonneg (V := V) hy0 hz0
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hxy0 hz0]
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hyz0]
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hy0]
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hy0 hz0]
  exact realMulNonneg_assoc (V := V) hx0 hy0 hz0

lemma realMul_neg_right {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMul x (realNeg y) = realNeg (realMul x y) := by
  have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
  by_cases hy0 : realLE realZero y
  · by_cases h0negy : realLE realZero (realNeg y)
    · have hnegy0 : realLE (realNeg y) realZero :=
        realNeg_nonpos_of_nonneg (V := V) hy0
      have hyNegZero : realNeg y = realZero :=
        realLE_antisymm (V := V) hnegy0 h0negy
      have hyZero : y = realZero := by
        calc
          y = realNeg (realNeg y) := by
                symm
                exact realNeg_neg (V := V) hy
          _ = realZero := by
                rw [hyNegZero, realNeg_zero (V := V)]
      rw [hyZero, realNeg_zero (V := V)]
      rw [realMul_zero_right]
      exact realNeg_zero.symm
    · by_cases hx0 : realLE realZero x
      · rw [realMul_eq_realNeg_realMulNonneg_right (V := V) hx0 h0negy]
        rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hy0]
        rw [realNeg_neg (V := V) hy]
      · have hx0' : realLE x realZero :=
          realLE_realZero_of_not_realZeroLE (V := V) hx hx0
        have h0negx : realLE realZero (realNeg x) :=
          realNeg_nonneg_of_nonpos (V := V) hx0'
        rw [realMul_eq_realMulNonneg_neg_neg (V := V) hx0 h0negy]
        rw [realNeg_neg (V := V) hy]
        rw [realMul_eq_realNeg_realMulNonneg_left (V := V) hx0 hy0]
        rw [realNeg_neg (V := V)
          (realMulNonneg_mem_reals (V := V) h0negx hy0)]
  · have hy0' : realLE y realZero :=
      realLE_realZero_of_not_realZeroLE (V := V) hy hy0
    have h0negy : realLE realZero (realNeg y) :=
      realNeg_nonneg_of_nonpos (V := V) hy0'
    by_cases hx0 : realLE realZero x
    · rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 h0negy]
      rw [realMul_eq_realNeg_realMulNonneg_right (V := V) hx0 hy0]
      rw [realNeg_neg (V := V)
        (realMulNonneg_mem_reals (V := V) hx0 h0negy)]
    · rw [realMul_eq_realNeg_realMulNonneg_left (V := V) hx0 h0negy]
      rw [realMul_eq_realMulNonneg_neg_neg (V := V) hx0 hy0]

lemma realMul_neg_left {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMul (realNeg x) y = realNeg (realMul x y) := by
  rw [realMul_comm (V := V) (realNeg_mem_reals (V := V) hx) hy]
  rw [realMul_neg_right (V := V) hy hx]
  rw [realMul_comm (V := V) hy hx]

lemma realMul_neg_neg {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMul (realNeg x) (realNeg y) = realMul x y := by
  rw [realMul_neg_right (V := V) (realNeg_mem_reals (V := V) hx) hy]
  rw [realMul_neg_left (V := V) hx hy]
  rw [realNeg_neg (V := V) (realMul_mem_reals (V := V) hx hy)]

lemma realMul_assoc {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V)) :
    realMul (realMul x y) z = realMul x (realMul y z) := by
  by_cases hx0 : realLE realZero x
  · by_cases hy0 : realLE realZero y
    · by_cases hz0 : realLE realZero z
      · exact realMul_assoc_of_nonneg (V := V) hx0 hy0 hz0
      · have hz0' : realLE z realZero :=
          realLE_realZero_of_not_realZeroLE (V := V) hz hz0
        have h0negz : realLE realZero (realNeg z) :=
          realNeg_nonneg_of_nonpos (V := V) hz0'
        have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
        have hyz' : realMul y (realNeg z) ∈ (reals : V) :=
          realMul_mem_reals (V := V) hy hnegz
        have hyzEq : realMul y z = realNeg (realMul y (realNeg z)) := by
          calc
            realMul y z = realMul y (realNeg (realNeg z)) := by
                  rw [realNeg_neg (V := V) hz]
            _ = realNeg (realMul y (realNeg z)) := by
                  rw [realMul_neg_right (V := V) hy hnegz]
        calc
          realMul (realMul x y) z
              = realMul (realMul x y) (realNeg (realNeg z)) := by
                  rw [realNeg_neg (V := V) hz]
          _ = realNeg (realMul (realMul x y) (realNeg z)) := by
                rw [realMul_neg_right (V := V)
                  (realMul_mem_reals (V := V) hx hy) hnegz]
          _ = realNeg (realMul x (realMul y (realNeg z))) := by
                congr 1
                exact realMul_assoc_of_nonneg (V := V) hx0 hy0 h0negz
          _ = realMul x (realNeg (realMul y (realNeg z))) := by
                symm
                rw [realMul_neg_right (V := V) hx hyz']
          _ = realMul x (realMul y z) := by
                rw [hyzEq]
    · have hy0' : realLE y realZero :=
          realLE_realZero_of_not_realZeroLE (V := V) hy hy0
      have h0negy : realLE realZero (realNeg y) :=
        realNeg_nonneg_of_nonpos (V := V) hy0'
      have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
      by_cases hz0 : realLE realZero z
      · have hnegyz : realMul (realNeg y) z ∈ (reals : V) :=
          realMul_mem_reals (V := V) hnegy hz
        have hxyEq : realMul x y = realNeg (realMul x (realNeg y)) := by
          calc
            realMul x y = realMul x (realNeg (realNeg y)) := by
                  rw [realNeg_neg (V := V) hy]
            _ = realNeg (realMul x (realNeg y)) := by
                  rw [realMul_neg_right (V := V) hx hnegy]
        have hyzEq : realMul y z = realNeg (realMul (realNeg y) z) := by
          calc
            realMul y z = realMul (realNeg (realNeg y)) z := by
                  rw [realNeg_neg (V := V) hy]
            _ = realNeg (realMul (realNeg y) z) := by
                  rw [realMul_neg_left (V := V) hnegy hz]
        calc
          realMul (realMul x y) z
              = realMul (realNeg (realMul x (realNeg y))) z := by
                  rw [hxyEq]
          _ = realNeg (realMul (realMul x (realNeg y)) z) := by
                rw [realMul_neg_left (V := V)
                  (realMul_mem_reals (V := V) hx hnegy) hz]
          _ = realNeg (realMul x (realMul (realNeg y) z)) := by
                congr 1
                exact realMul_assoc_of_nonneg (V := V) hx0 h0negy hz0
          _ = realMul x (realNeg (realMul (realNeg y) z)) := by
                symm
                rw [realMul_neg_right (V := V) hx hnegyz]
          _ = realMul x (realMul y z) := by
                rw [hyzEq]
      · have hz0' : realLE z realZero :=
            realLE_realZero_of_not_realZeroLE (V := V) hz hz0
        have h0negz : realLE realZero (realNeg z) :=
          realNeg_nonneg_of_nonpos (V := V) hz0'
        have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
        have hxyEq : realMul x y = realNeg (realMul x (realNeg y)) := by
          calc
            realMul x y = realMul x (realNeg (realNeg y)) := by
                  rw [realNeg_neg (V := V) hy]
            _ = realNeg (realMul x (realNeg y)) := by
                  rw [realMul_neg_right (V := V) hx hnegy]
        have hyzEq : realMul y z = realMul (realNeg y) (realNeg z) := by
          calc
            realMul y z = realMul (realNeg (realNeg y)) (realNeg (realNeg z)) := by
                  rw [realNeg_neg (V := V) hy, realNeg_neg (V := V) hz]
            _ = realMul (realNeg y) (realNeg z) := by
                  rw [realMul_neg_neg (V := V) hnegy hnegz]
        calc
          realMul (realMul x y) z
              = realMul (realNeg (realMul x (realNeg y))) z := by
                  rw [hxyEq]
          _ = realMul (realNeg (realMul x (realNeg y))) (realNeg (realNeg z)) := by
                rw [realNeg_neg (V := V) hz]
          _ = realMul (realMul x (realNeg y)) (realNeg z) := by
                rw [realMul_neg_neg (V := V)
                  (realMul_mem_reals (V := V) hx hnegy) hnegz]
          _ = realMul x (realMul (realNeg y) (realNeg z)) := by
                exact realMul_assoc_of_nonneg (V := V) hx0 h0negy h0negz
          _ = realMul x (realMul y z) := by
                rw [← hyzEq]
  · have hx0' : realLE x realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    have h0negx : realLE realZero (realNeg x) :=
      realNeg_nonneg_of_nonpos (V := V) hx0'
    have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
    by_cases hy0 : realLE realZero y
    · by_cases hz0 : realLE realZero z
      · have hyz : realMul y z ∈ (reals : V) := realMul_mem_reals (V := V) hy hz
        have hxyEq : realMul x y = realNeg (realMul (realNeg x) y) := by
          calc
            realMul x y = realMul (realNeg (realNeg x)) y := by
                  rw [realNeg_neg (V := V) hx]
            _ = realNeg (realMul (realNeg x) y) := by
                  rw [realMul_neg_left (V := V) hnegx hy]
        have hxzEq : realMul x (realMul y z) = realNeg (realMul (realNeg x) (realMul y z)) := by
          calc
            realMul x (realMul y z) = realMul (realNeg (realNeg x)) (realMul y z) := by
                  rw [realNeg_neg (V := V) hx]
            _ = realNeg (realMul (realNeg x) (realMul y z)) := by
                  rw [realMul_neg_left (V := V) hnegx hyz]
        calc
          realMul (realMul x y) z
              = realMul (realNeg (realMul (realNeg x) y)) z := by
                  rw [hxyEq]
          _ = realNeg (realMul (realMul (realNeg x) y) z) := by
                rw [realMul_neg_left (V := V)
                  (realMul_mem_reals (V := V) hnegx hy) hz]
          _ = realNeg (realMul (realNeg x) (realMul y z)) := by
                congr 1
                exact realMul_assoc_of_nonneg (V := V) h0negx hy0 hz0
          _ = realMul x (realMul y z) := by
                rw [hxzEq]
      · have hz0' : realLE z realZero :=
            realLE_realZero_of_not_realZeroLE (V := V) hz hz0
        have h0negz : realLE realZero (realNeg z) :=
          realNeg_nonneg_of_nonpos (V := V) hz0'
        have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
        have hyz' : realMul y (realNeg z) ∈ (reals : V) :=
          realMul_mem_reals (V := V) hy hnegz
        have hyzEq : realMul y z = realNeg (realMul y (realNeg z)) := by
          calc
            realMul y z = realMul y (realNeg (realNeg z)) := by
                  rw [realNeg_neg (V := V) hz]
            _ = realNeg (realMul y (realNeg z)) := by
                  rw [realMul_neg_right (V := V) hy hnegz]
        have hxyEq : realMul x y = realNeg (realMul (realNeg x) y) := by
          calc
            realMul x y = realMul (realNeg (realNeg x)) y := by
                  rw [realNeg_neg (V := V) hx]
            _ = realNeg (realMul (realNeg x) y) := by
                  rw [realMul_neg_left (V := V) hnegx hy]
        have hxzEq :
            realMul (realNeg x) (realMul y (realNeg z)) = realMul x (realMul y z) := by
          calc
            realMul (realNeg x) (realMul y (realNeg z))
                = realMul (realNeg (realNeg x)) (realNeg (realMul y (realNeg z))) := by
                    symm
                    simpa using (realMul_neg_neg (V := V) hnegx hyz')
            _ = realMul x (realMul y z) := by
                  rw [realNeg_neg (V := V) hx, hyzEq]
        calc
          realMul (realMul x y) z
              = realMul (realNeg (realMul (realNeg x) y)) z := by
                  rw [hxyEq]
          _ = realMul (realNeg (realMul (realNeg x) y)) (realNeg (realNeg z)) := by
                rw [realNeg_neg (V := V) hz]
          _ = realMul (realMul (realNeg x) y) (realNeg z) := by
                rw [realMul_neg_neg (V := V)
                  (realMul_mem_reals (V := V) hnegx hy) hnegz]
          _ = realMul (realNeg x) (realMul y (realNeg z)) := by
                exact realMul_assoc_of_nonneg (V := V) h0negx hy0 h0negz
          _ = realMul x (realMul y z) := by
                rw [hxzEq]
    · have hy0' : realLE y realZero :=
          realLE_realZero_of_not_realZeroLE (V := V) hy hy0
      have h0negy : realLE realZero (realNeg y) :=
        realNeg_nonneg_of_nonpos (V := V) hy0'
      have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
      by_cases hz0 : realLE realZero z
      · have hnegyz : realMul (realNeg y) z ∈ (reals : V) :=
          realMul_mem_reals (V := V) hnegy hz
        have hyzEq : realMul y z = realNeg (realMul (realNeg y) z) := by
          calc
            realMul y z = realMul (realNeg (realNeg y)) z := by
                  rw [realNeg_neg (V := V) hy]
            _ = realNeg (realMul (realNeg y) z) := by
                  rw [realMul_neg_left (V := V) hnegy hz]
        have hxyEq : realMul x y = realMul (realNeg x) (realNeg y) := by
          calc
            realMul x y = realMul (realNeg (realNeg x)) (realNeg (realNeg y)) := by
                  rw [realNeg_neg (V := V) hx, realNeg_neg (V := V) hy]
            _ = realMul (realNeg x) (realNeg y) := by
                  rw [realMul_neg_neg (V := V) hnegx hnegy]
        have hxzEq :
            realMul (realNeg x) (realMul (realNeg y) z) = realMul x (realMul y z) := by
          calc
            realMul (realNeg x) (realMul (realNeg y) z)
                = realMul (realNeg (realNeg x)) (realNeg (realMul (realNeg y) z)) := by
                    symm
                    simpa using (realMul_neg_neg (V := V) hnegx hnegyz)
            _ = realMul x (realMul y z) := by
                  rw [realNeg_neg (V := V) hx, hyzEq]
        calc
          realMul (realMul x y) z
              = realMul (realMul (realNeg x) (realNeg y)) z := by
                  rw [hxyEq]
          _ = realMul (realNeg x) (realMul (realNeg y) z) := by
                exact realMul_assoc_of_nonneg (V := V) h0negx h0negy hz0
          _ = realMul x (realMul y z) := by
                rw [hxzEq]
      · have hz0' : realLE z realZero :=
            realLE_realZero_of_not_realZeroLE (V := V) hz hz0
        have h0negz : realLE realZero (realNeg z) :=
          realNeg_nonneg_of_nonpos (V := V) hz0'
        have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
        have hyzEq : realMul y z = realMul (realNeg y) (realNeg z) := by
          calc
            realMul y z = realMul (realNeg (realNeg y)) (realNeg (realNeg z)) := by
                  rw [realNeg_neg (V := V) hy, realNeg_neg (V := V) hz]
            _ = realMul (realNeg y) (realNeg z) := by
                  rw [realMul_neg_neg (V := V) hnegy hnegz]
        have hxyEq : realMul x y = realMul (realNeg x) (realNeg y) := by
          calc
            realMul x y = realMul (realNeg (realNeg x)) (realNeg (realNeg y)) := by
                  rw [realNeg_neg (V := V) hx, realNeg_neg (V := V) hy]
            _ = realMul (realNeg x) (realNeg y) := by
                  rw [realMul_neg_neg (V := V) hnegx hnegy]
        have hxzEq :
            realNeg (realMul (realNeg x) (realMul (realNeg y) (realNeg z))) =
              realMul x (realMul y z) := by
          calc
            realNeg (realMul (realNeg x) (realMul (realNeg y) (realNeg z)))
                = realMul (realNeg (realNeg x)) (realMul (realNeg y) (realNeg z)) := by
                    exact (realMul_neg_left (V := V) hnegx
                      (realMul_mem_reals (V := V) hnegy hnegz)).symm
            _ = realMul x (realMul y z) := by
                  rw [realNeg_neg (V := V) hx, ← hyzEq]
        calc
          realMul (realMul x y) z
              = realMul (realMul (realNeg x) (realNeg y)) z := by
                  rw [hxyEq]
          _ = realMul (realMul (realNeg x) (realNeg y)) (realNeg (realNeg z)) := by
                rw [realNeg_neg (V := V) hz]
          _ = realNeg (realMul (realMul (realNeg x) (realNeg y)) (realNeg z)) := by
                rw [realMul_neg_right (V := V)
                  (realMul_mem_reals (V := V) hnegx hnegy) hnegz]
          _ = realNeg (realMul (realNeg x) (realMul (realNeg y) (realNeg z))) := by
                congr 1
                exact realMul_assoc_of_nonneg (V := V) h0negx h0negy h0negz
          _ = realMul x (realMul y z) := by
                rw [hxzEq]

lemma rationalAdd_mem_realAdd_of_mem {x y a b : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (ha : a ∈ x) (hb : b ∈ y) :
    rationalAdd a b ∈ realAdd x y := by
  have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
  have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
  rcases (mem_reals_iff (V := V)).1 hy |>.noMax hb with ⟨b', hb', hbb'⟩
  exact (mem_realAdd_iff (V := V)).2
    ⟨rationalAdd_mem_rationals (V := V) haRat hbRat,
      a, ha, b', hb', by
        simpa using rationalLT_add_left (V := V) haRat hbb'⟩

lemma realZero_le_realAdd {x y : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) :
    realLE realZero (realAdd x y) := by
  have hxy : realLE x (realAdd x y) := by
    have h := realLE_add_left (V := V) hx0.2.1 hy0
    simpa [realAdd_zero_right (V := V) hx0.2.1] using h
  exact realLE_trans (V := V) hx0 hxy

lemma exists_pos_mem_of_nonneg_ne_zero {x : V}
    (hx0 : realLE realZero x) (hxNe : x ≠ realZero) :
    ∃ p : V, p ∈ x ∧ rationalPos p := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hNotSub : ¬ x ⊆ realZero := by
    intro hSub
    exact hxNe (subset_antisymm hSub hx0.2.2)
  simp only [subset_def, not_forall] at hNotSub
  rcases hNotSub with ⟨q, hq, hqNot⟩
  have hqRat : q ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx q hq
  have hq0 : rationalLE (rationalOfNat (0 : V)) q := by
    apply rationalZero_le_of_not_lt_zero (V := V) hqRat
    intro hqNeg
    exact hqNot ((mem_realZero_iff (V := V)).2 ⟨hqRat, hqNeg⟩)
  rcases hq0 with ⟨_, _, hEq | hLt⟩
  · rcases (mem_reals_iff (V := V)).1 hx |>.noMax hq with ⟨p, hp, hqp⟩
    have hpRat : p ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx p hp
    have h0p : rationalLT (rationalOfNat (0 : V)) p := by
      simpa [hEq] using hqp
    exact ⟨p, hp, (rationalPos_iff_zero_lt (V := V) hpRat).2 h0p⟩
  · exact ⟨q, hq, (rationalPos_iff_zero_lt (V := V) hqRat).2 hLt⟩

lemma exists_pos_gt_of_mem_of_nonneg_ne_zero {x b : V}
    (hx0 : realLE realZero x) (hxNe : x ≠ realZero) (hb : b ∈ x) :
    ∃ b' : V, b' ∈ x ∧ rationalPos b' ∧ rationalLT b b' := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx b hb
  rcases rationalPos_zero_neg_trichotomy (V := V) hbRat with hbPos | hEq | hbNeg
  · rcases (mem_reals_iff (V := V)).1 hx |>.noMax hb with ⟨b', hb', hbb'⟩
    have hb'Rat : b' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx b' hb'
    have hb'Pos : rationalPos b' := by
      apply (rationalPos_iff_zero_lt (V := V) hb'Rat).2
      exact rationalLT_trans (V := V)
        ((rationalPos_iff_zero_lt (V := V) hbRat).1 hbPos) hbb'
    exact ⟨b', hb', hb'Pos, hbb'⟩
  · rcases exists_pos_mem_of_nonneg_ne_zero (V := V) hx0 hxNe with ⟨b', hb', hb'Pos⟩
    have hb'Rat : b' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx b' hb'
    have h0b' : rationalLT (rationalOfNat (0 : V)) b' :=
      (rationalPos_iff_zero_lt (V := V) hb'Rat).1 hb'Pos
    exact ⟨b', hb', hb'Pos, by simpa [hEq] using h0b'⟩
  · rcases exists_pos_mem_of_nonneg_ne_zero (V := V) hx0 hxNe with ⟨b', hb', hb'Pos⟩
    have hb'Rat : b' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx b' hb'
    have hnegbRat : rationalNeg b ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hbRat
    have hb0 : rationalLT b (rationalOfNat (0 : V)) := by
      have h0negb : rationalLT (rationalOfNat (0 : V)) (rationalNeg b) :=
        (rationalPos_iff_zero_lt (V := V) hnegbRat).1 hbNeg
      simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hbRat] using
        (rationalLT_neg_neg (V := V) h0negb)
    have h0b' : rationalLT (rationalOfNat (0 : V)) b' :=
      (rationalPos_iff_zero_lt (V := V) hb'Rat).1 hb'Pos
    exact ⟨b', hb', hb'Pos, rationalLT_trans (V := V) hb0 h0b'⟩

lemma exists_pos_mem_gt_two {x a c : V}
    (hx : x ∈ (reals : V))
    (ha : a ∈ x) (haPos : rationalPos a)
    (hc : c ∈ x) (hcPos : rationalPos c) :
    ∃ e : V, e ∈ x ∧ rationalPos e ∧ rationalLT a e ∧ rationalLT c e := by
  have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
  have hcRat : c ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx c hc
  rcases rationalLT_trichotomy (V := V) haRat hcRat with hEq | hac | hca
  · rcases (mem_reals_iff (V := V)).1 hx |>.noMax hc with ⟨e, he, hce⟩
    have heRat : e ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx e he
    have hePos : rationalPos e := by
      apply (rationalPos_iff_zero_lt (V := V) heRat).2
      exact rationalLT_trans (V := V)
        ((rationalPos_iff_zero_lt (V := V) hcRat).1 hcPos) hce
    exact ⟨e, he, hePos, by simpa [hEq] using hce, hce⟩
  · rcases (mem_reals_iff (V := V)).1 hx |>.noMax hc with ⟨e, he, hce⟩
    have heRat : e ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx e he
    have hePos : rationalPos e := by
      apply (rationalPos_iff_zero_lt (V := V) heRat).2
      exact rationalLT_trans (V := V)
        ((rationalPos_iff_zero_lt (V := V) hcRat).1 hcPos) hce
    exact ⟨e, he, hePos, rationalLT_trans (V := V) hac hce, hce⟩
  · rcases (mem_reals_iff (V := V)).1 hx |>.noMax ha with ⟨e, he, hae⟩
    have heRat : e ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx e he
    have hePos : rationalPos e := by
      apply (rationalPos_iff_zero_lt (V := V) heRat).2
      exact rationalLT_trans (V := V)
        ((rationalPos_iff_zero_lt (V := V) haRat).1 haPos) hae
    exact ⟨e, he, hePos, hae, rationalLT_trans (V := V) hca hae⟩

lemma realMulNonneg_ne_zero_of_nonneg_ne_zero {x y : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y)
    (hxNe : x ≠ realZero) (hyNe : y ≠ realZero) :
    realMulNonneg x y ≠ realZero := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hy : y ∈ (reals : V) := hy0.2.1
  rcases exists_pos_mem_of_nonneg_ne_zero (V := V) hx0 hxNe with ⟨a, ha, haPos⟩
  rcases exists_pos_mem_of_nonneg_ne_zero (V := V) hy0 hyNe with ⟨b, hb, hbPos⟩
  have habIn : rationalMul a b ∈ realMulNonneg x y :=
    rationalMul_mem_realMulNonneg_of_pos (V := V) hx hy ha haPos hb hbPos
  have habRat : rationalMul a b ∈ (rationals : V) :=
    realMulNonneg_subset_rationals (V := V) x y _ habIn
  have habPos : rationalPos (rationalMul a b) :=
    rationalMul_pos (V := V) haPos hbPos
  have habNotZero : rationalMul a b ∉ (realZero : V) := by
    intro hab0
    rcases (mem_realZero_iff (V := V)).1 hab0 with ⟨_, habLt0⟩
    have h0ab : rationalLT (rationalOfNat (0 : V)) (rationalMul a b) :=
      (rationalPos_iff_zero_lt (V := V) habRat).1 habPos
    exact (rationalLT_asymm (V := V) habLt0) h0ab
  intro hEq
  exact habNotZero (hEq ▸ habIn)

lemma exists_lt_add_of_mem_realAdd_of_nonneg_nonzero {d y z : V}
    (hd : d ∈ realAdd y z)
    (hy0 : realLE realZero y) (hz0 : realLE realZero z)
    (hyNe : y ≠ realZero) (hzNe : z ≠ realZero) :
    ∃ b : V, b ∈ y ∧ rationalPos b ∧
      ∃ c : V, c ∈ z ∧ rationalPos c ∧ rationalLT d (rationalAdd b c) := by
  have hy : y ∈ (reals : V) := hy0.2.1
  have hz : z ∈ (reals : V) := hz0.2.1
  rcases (mem_realAdd_iff (V := V)).1 hd with ⟨_, b₀, hb₀, c₀, hc₀, hdlt⟩
  rcases exists_pos_gt_of_mem_of_nonneg_ne_zero (V := V) hy0 hyNe hb₀ with
    ⟨b, hb, hbPos, hb₀b⟩
  rcases exists_pos_gt_of_mem_of_nonneg_ne_zero (V := V) hz0 hzNe hc₀ with
    ⟨c, hc, hcPos, hc₀c⟩
  have hb₀Rat : b₀ ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b₀ hb₀
  have hc₀Rat : c₀ ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz c₀ hc₀
  have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
  have hdbc : rationalLT d (rationalAdd b c) := by
    have h1 : rationalLT (rationalAdd b₀ c₀) (rationalAdd b c₀) :=
      rationalLT_add_right (V := V) hb₀b hc₀Rat
    have h2 : rationalLT (rationalAdd b c₀) (rationalAdd b c) :=
      rationalLT_add_left (V := V) hbRat hc₀c
    exact rationalLT_trans (V := V) hdlt (rationalLT_trans (V := V) h1 h2)
  exact ⟨b, hb, hbPos, c, hc, hcPos, hdbc⟩

lemma realMulNonneg_distrib_right {x y z : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) (hz0 : realLE realZero z) :
    realMulNonneg x (realAdd y z) =
      realAdd (realMulNonneg x y) (realMulNonneg x z) := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hy : y ∈ (reals : V) := hy0.2.1
  have hz : z ∈ (reals : V) := hz0.2.1
  by_cases hxEq : x = realZero
  · rw [hxEq, realMulNonneg_zero_left (V := V) (realAdd y z)]
    rw [realMulNonneg_zero_left (V := V) y]
    rw [realMulNonneg_zero_left (V := V) z]
    rw [realAdd_zero_left (V := V) realZero_mem_reals]
  · by_cases hyEq : y = realZero
    · rw [hyEq, realAdd_zero_left (V := V) hz]
      rw [realMulNonneg_zero_right (V := V) x]
      rw [realAdd_zero_left (V := V) (realMulNonneg_mem_reals (V := V) hx0 hz0)]
    · by_cases hzEq : z = realZero
      · rw [hzEq, realAdd_zero_right (V := V) hy]
        rw [realMulNonneg_zero_right (V := V) x]
        rw [realAdd_zero_right (V := V) (realMulNonneg_mem_reals (V := V) hx0 hy0)]
      · have hsum0 : realLE realZero (realAdd y z) :=
          realZero_le_realAdd (V := V) hy0 hz0
        have hxy0 : realLE realZero (realMulNonneg x y) :=
          realZero_le_realMulNonneg (V := V) hx0 hy0
        have hxz0 : realLE realZero (realMulNonneg x z) :=
          realZero_le_realMulNonneg (V := V) hx0 hz0
        have hxy : realMulNonneg x y ∈ (reals : V) :=
          realMulNonneg_mem_reals (V := V) hx0 hy0
        have hxz : realMulNonneg x z ∈ (reals : V) :=
          realMulNonneg_mem_reals (V := V) hx0 hz0
        have hLhs : realMulNonneg x (realAdd y z) ∈ (reals : V) :=
          realMulNonneg_mem_reals (V := V) hx0 hsum0
        have hRhs0 : realLE realZero (realAdd (realMulNonneg x y) (realMulNonneg x z)) :=
          realZero_le_realAdd (V := V) hxy0 hxz0
        have hRhs : realAdd (realMulNonneg x y) (realMulNonneg x z) ∈ (reals : V) :=
          realAdd_mem_reals (V := V) hxy hxz
        have hxyNe : realMulNonneg x y ≠ realZero :=
          realMulNonneg_ne_zero_of_nonneg_ne_zero (V := V) hx0 hy0 hxEq hyEq
        have hxzNe : realMulNonneg x z ≠ realZero :=
          realMulNonneg_ne_zero_of_nonneg_ne_zero (V := V) hx0 hz0 hxEq hzEq
        have hPosLeft :
            ∀ {p : V}, p ∈ realMulNonneg x (realAdd y z) →
              rationalPos p →
              p ∈ realAdd (realMulNonneg x y) (realMulNonneg x z) := by
          intro p hp hpPos
          have hpRat : p ∈ (rationals : V) :=
            realMulNonneg_subset_rationals (V := V) x (realAdd y z) _ hp
          rcases exists_lt_mul_of_mem_realMulNonneg_of_pos (V := V) hp hpPos with
            ⟨a, ha, haPos, d, hd, hdPos, hpad⟩
          rcases exists_lt_add_of_mem_realAdd_of_nonneg_nonzero (V := V) hd hy0 hz0 hyEq hzEq with
            ⟨b, hb, hbPos, c, hc, hcPos, hdbc⟩
          have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
          have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
          have hcRat : c ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz c hc
          have habIn : rationalMul a b ∈ realMulNonneg x y :=
            rationalMul_mem_realMulNonneg_of_pos (V := V) hx hy ha haPos hb hbPos
          have hacIn : rationalMul a c ∈ realMulNonneg x z :=
            rationalMul_mem_realMulNonneg_of_pos (V := V) hx hz ha haPos hc hcPos
          have hpabc : rationalLT p
              (rationalAdd (rationalMul a b) (rationalMul a c)) := by
            have h1 : rationalLT (rationalMul a d) (rationalMul a (rationalAdd b c)) :=
              rationalLT_mul_left_of_pos (V := V) haPos hdbc
            have h2 : rationalLT p (rationalMul a (rationalAdd b c)) :=
              rationalLT_trans (V := V) hpad h1
            simpa [rationalMul_distrib_left (V := V) haRat hbRat hcRat] using h2
          exact (mem_realAdd_iff (V := V)).2
            ⟨hpRat, rationalMul a b, habIn, rationalMul a c, hacIn, hpabc⟩
        have hPosRight :
            ∀ {p : V}, p ∈ realAdd (realMulNonneg x y) (realMulNonneg x z) →
              rationalPos p →
              p ∈ realMulNonneg x (realAdd y z) := by
          intro p hp hpPos
          rcases (mem_realAdd_iff (V := V)).1 hp with ⟨hpRat, q, hq, r, hr, hpqr⟩
          rcases exists_pos_gt_of_mem_of_nonneg_ne_zero (V := V) hxy0 hxyNe hq with
            ⟨q', hq', hq'Pos, hqq'⟩
          rcases exists_pos_gt_of_mem_of_nonneg_ne_zero (V := V) hxz0 hxzNe hr with
            ⟨r', hr', hr'Pos, hrr'⟩
          rcases exists_lt_mul_of_mem_realMulNonneg_of_pos (V := V) hq' hq'Pos with
            ⟨a, ha, haPos, b, hb, hbPos, hq'ab⟩
          rcases exists_lt_mul_of_mem_realMulNonneg_of_pos (V := V) hr' hr'Pos with
            ⟨c, hc, hcPos, d, hd, hdPos, hr'cd⟩
          rcases exists_pos_mem_gt_two (V := V) hx ha haPos hc hcPos with
            ⟨e, he, hePos, hae, hce⟩
          have hq'Rat : q' ∈ (rationals : V) :=
            realMulNonneg_subset_rationals (V := V) x y _ hq'
          have hr'Rat : r' ∈ (rationals : V) :=
            realMulNonneg_subset_rationals (V := V) x z _ hr'
          have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
          have hbRat : b ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hy b hb
          have hcRat : c ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx c hc
          have hdRat : d ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hz d hd
          have heRat : e ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx e he
          have hpq'r' : rationalLT p (rationalAdd q' r') := by
            have h1 : rationalLT (rationalAdd q r) (rationalAdd q' r) :=
              rationalLT_add_right (V := V) hqq'
                (realMulNonneg_subset_rationals (V := V) x z _ hr)
            have h2 : rationalLT (rationalAdd q' r) (rationalAdd q' r') :=
              rationalLT_add_left (V := V) hq'Rat hrr'
            exact rationalLT_trans (V := V) hpqr (rationalLT_trans (V := V) h1 h2)
          have hpabcd : rationalLT p
              (rationalAdd (rationalMul a b) (rationalMul c d)) := by
            have h1 : rationalLT (rationalAdd q' r') (rationalAdd (rationalMul a b) r') :=
              rationalLT_add_right (V := V) hq'ab hr'Rat
            have h2 : rationalLT (rationalAdd (rationalMul a b) r')
                (rationalAdd (rationalMul a b) (rationalMul c d)) :=
              rationalLT_add_left (V := V)
                (rationalMul_mem_rationals (V := V) haRat hbRat) hr'cd
            exact rationalLT_trans (V := V) hpq'r' (rationalLT_trans (V := V) h1 h2)
          have h1 : rationalLT (rationalMul a b) (rationalMul e b) :=
            rationalLT_mul_right_of_pos (V := V) hae hbPos
          have h2 : rationalLT (rationalMul c d) (rationalMul e d) :=
            rationalLT_mul_right_of_pos (V := V) hce hdPos
          have hpebd : rationalLT p
              (rationalAdd (rationalMul e b) (rationalMul e d)) := by
            have h3 : rationalLT (rationalAdd (rationalMul a b) (rationalMul c d))
                (rationalAdd (rationalMul e b) (rationalMul c d)) :=
              rationalLT_add_right (V := V) h1
                (rationalMul_mem_rationals (V := V) hcRat hdRat)
            have h4 : rationalLT (rationalAdd (rationalMul e b) (rationalMul c d))
                (rationalAdd (rationalMul e b) (rationalMul e d)) :=
              rationalLT_add_left (V := V)
                (rationalMul_mem_rationals (V := V) heRat hbRat) h2
            exact rationalLT_trans (V := V) hpabcd (rationalLT_trans (V := V) h3 h4)
          have hsumIn : rationalAdd b d ∈ realAdd y z :=
            rationalAdd_mem_realAdd_of_mem (V := V) hy hz hb hd
          have hsumPos : rationalPos (rationalAdd b d) :=
            rationalAdd_pos (V := V) hbPos hdPos
          have hped : rationalLT p (rationalMul e (rationalAdd b d)) := by
            simpa [rationalMul_distrib_left (V := V) heRat hbRat hdRat] using hpebd
          exact mem_realMulNonneg_of_lt_mul (V := V) hpRat
            he hePos hsumIn hsumPos hped
        ext p
        constructor
        · intro hp
          have hpRat : p ∈ (rationals : V) :=
            realMulNonneg_subset_rationals (V := V) x (realAdd y z) _ hp
          rcases rationalPos_zero_neg_trichotomy (V := V) hpRat with hpPos | hpZero | hpNeg
          · exact hPosLeft hp hpPos
          · rcases (mem_reals_iff (V := V)).1 hLhs |>.noMax hp with ⟨p', hp', hpp'⟩
            have hp'Rat : p' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hLhs p' hp'
            have hp'Pos : rationalPos p' := by
              apply (rationalPos_iff_zero_lt (V := V) hp'Rat).2
              simpa [hpZero] using hpp'
            have hp'In : p' ∈ realAdd (realMulNonneg x y) (realMulNonneg x z) := hPosLeft hp' hp'Pos
            exact (mem_reals_iff (V := V)).1 hRhs |>.lower hp'In hpRat
              (by simpa [hpZero] using hpp')
          · have hnegRat : rationalNeg p ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hpRat
            have hp0 : rationalLT p (rationalOfNat (0 : V)) := by
              have h0neg : rationalLT (rationalOfNat (0 : V)) (rationalNeg p) :=
                (rationalPos_iff_zero_lt (V := V) hnegRat).1 hpNeg
              simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hpRat] using
                (rationalLT_neg_neg (V := V) h0neg)
            exact mem_of_lt_zero_of_realLE_realZero (V := V) hRhs0 hpRat hp0
        · intro hp
          have hpRat : p ∈ (rationals : V) :=
            realAdd_subset_rationals (V := V) (realMulNonneg x y) (realMulNonneg x z) p hp
          rcases rationalPos_zero_neg_trichotomy (V := V) hpRat with hpPos | hpZero | hpNeg
          · exact hPosRight hp hpPos
          · rcases (mem_reals_iff (V := V)).1 hRhs |>.noMax hp with ⟨p', hp', hpp'⟩
            have hp'Rat : p' ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hRhs p' hp'
            have hp'Pos : rationalPos p' := by
              apply (rationalPos_iff_zero_lt (V := V) hp'Rat).2
              simpa [hpZero] using hpp'
            have hp'In : p' ∈ realMulNonneg x (realAdd y z) := hPosRight hp' hp'Pos
            exact (mem_reals_iff (V := V)).1 hLhs |>.lower hp'In hpRat
              (by simpa [hpZero] using hpp')
          · have hnegRat : rationalNeg p ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hpRat
            have hp0 : rationalLT p (rationalOfNat (0 : V)) := by
              have h0neg : rationalLT (rationalOfNat (0 : V)) (rationalNeg p) :=
                (rationalPos_iff_zero_lt (V := V) hnegRat).1 hpNeg
              simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hpRat] using
                (rationalLT_neg_neg (V := V) h0neg)
            exact mem_of_lt_zero_of_realLE_realZero (V := V) (realZero_le_realMulNonneg (V := V) hx0 hsum0) hpRat hp0

lemma realMulNonneg_distrib_left {x y z : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) (hz0 : realLE realZero z) :
    realMulNonneg (realAdd x y) z =
      realAdd (realMulNonneg x z) (realMulNonneg y z) := by
  rw [realMulNonneg_comm (V := V) (x := realAdd x y) (y := z)]
  rw [realMulNonneg_distrib_right (V := V) hz0 hx0 hy0]
  rw [realMulNonneg_comm (V := V) (x := z) (y := x)]
  rw [realMulNonneg_comm (V := V) (x := z) (y := y)]

lemma realMul_distrib_right_of_nonneg {x y z : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) (hz0 : realLE realZero z) :
    realMul x (realAdd y z) = realAdd (realMul x y) (realMul x z) := by
  have hsum0 : realLE realZero (realAdd y z) :=
    realZero_le_realAdd (V := V) hy0 hz0
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hsum0]
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hy0]
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hz0]
  exact realMulNonneg_distrib_right (V := V) hx0 hy0 hz0

lemma realMul_distrib_left_of_nonneg {x y z : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) (hz0 : realLE realZero z) :
    realMul (realAdd x y) z = realAdd (realMul x z) (realMul y z) := by
  have hsum0 : realLE realZero (realAdd x y) :=
    realZero_le_realAdd (V := V) hx0 hy0
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hsum0 hz0]
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hz0]
  rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hy0 hz0]
  exact realMulNonneg_distrib_left (V := V) hx0 hy0 hz0

lemma realMul_distrib_right_mixed_of_nonneg {x y z : V}
    (hx0 : realLE realZero x) (hy0 : realLE realZero y)
    (hz : z ∈ (reals : V)) (hz0 : ¬ realLE realZero z) :
    realMul x (realAdd y z) = realAdd (realMul x y) (realMul x z) := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have hy : y ∈ (reals : V) := hy0.2.1
  have hyz : realAdd y z ∈ (reals : V) := realAdd_mem_reals (V := V) hy hz
  have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
  have hz0' : realLE z realZero :=
    realLE_realZero_of_not_realZeroLE (V := V) hz hz0
  have h0negz : realLE realZero (realNeg z) :=
    realNeg_nonneg_of_nonpos (V := V) hz0'
  by_cases hyz0 : realLE realZero (realAdd y z)
  · have hStep :
        realAdd (realMul x (realAdd y z)) (realNeg (realMul x z)) = realMul x y := by
      calc
        realAdd (realMul x (realAdd y z)) (realNeg (realMul x z))
            = realAdd (realMul x (realAdd y z)) (realMul x (realNeg z)) := by
                rw [realMul_neg_right (V := V) hx hz]
        _ = realMul x (realAdd (realAdd y z) (realNeg z)) := by
              symm
              exact realMul_distrib_right_of_nonneg (V := V) hx0 hyz0 h0negz
        _ = realMul x y := by
              congr 1
              calc
                realAdd (realAdd y z) (realNeg z)
                    = realAdd y (realAdd z (realNeg z)) := by
                        rw [realAdd_assoc (V := V) hy hz hnegz]
                _ = realAdd y realZero := by
                      rw [realAdd_right_neg (V := V) hz]
                _ = y := by
                      rw [realAdd_zero_right (V := V) hy]
    exact
      calc
        realMul x (realAdd y z)
            = realAdd (realMul x (realAdd y z)) realZero := by
                symm
                exact realAdd_zero_right (V := V) (realMul_mem_reals (V := V) hx hyz)
        _ = realAdd (realMul x (realAdd y z))
              (realAdd (realNeg (realMul x z)) (realMul x z)) := by
                rw [realAdd_left_neg (V := V) (realMul_mem_reals (V := V) hx hz)]
        _ = realAdd
              (realAdd (realMul x (realAdd y z)) (realNeg (realMul x z)))
              (realMul x z) := by
                rw [← realAdd_assoc (V := V)
                  (realMul_mem_reals (V := V) hx hyz)
                  (realNeg_mem_reals (V := V) (realMul_mem_reals (V := V) hx hz))
                  (realMul_mem_reals (V := V) hx hz)]
        _ = realAdd (realMul x y) (realMul x z) := by
              rw [hStep]
  · have hyz0' : realLE (realAdd y z) realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hyz hyz0
    have hnegyz : realNeg (realAdd y z) ∈ (reals : V) :=
      realNeg_mem_reals (V := V) hyz
    have h0negyz : realLE realZero (realNeg (realAdd y z)) :=
      realNeg_nonneg_of_nonpos (V := V) hyz0'
    have hnegzEq : realNeg z = realAdd (realNeg (realAdd y z)) y := by
      symm
      calc
        realAdd (realNeg (realAdd y z)) y
            = realAdd (realAdd (realNeg y) (realNeg z)) y := by
                rw [realNeg_add (V := V) hy hz]
        _ = realAdd (realNeg y) (realAdd (realNeg z) y) := by
              rw [realAdd_assoc (V := V)
                (realNeg_mem_reals (V := V) hy) hnegz hy]
        _ = realAdd (realNeg y) (realAdd y (realNeg z)) := by
              rw [realAdd_comm (V := V) hnegz hy]
        _ = realAdd (realAdd (realNeg y) y) (realNeg z) := by
              rw [← realAdd_assoc (V := V)
                (realNeg_mem_reals (V := V) hy) hy hnegz]
        _ = realAdd realZero (realNeg z) := by
              rw [realAdd_left_neg (V := V) hy]
        _ = realNeg z := by
              rw [realAdd_zero_left (V := V) hnegz]
    have hStep :
        realAdd (realMul x (realAdd y z)) (realNeg (realMul x z)) = realMul x y := by
      have hEq0 :
          realNeg (realMul x z) =
            realAdd (realNeg (realMul x (realAdd y z))) (realMul x y) := by
        calc
          realNeg (realMul x z) = realMul x (realNeg z) := by
                symm
                exact realMul_neg_right (V := V) hx hz
          _ = realMul x (realAdd (realNeg (realAdd y z)) y) := by
                rw [hnegzEq]
          _ = realAdd (realMul x (realNeg (realAdd y z))) (realMul x y) := by
                exact realMul_distrib_right_of_nonneg (V := V) hx0 h0negyz hy0
          _ = realAdd (realNeg (realMul x (realAdd y z))) (realMul x y) := by
                rw [realMul_neg_right (V := V) hx hyz]
      calc
        realAdd (realMul x (realAdd y z)) (realNeg (realMul x z))
            = realAdd (realMul x (realAdd y z))
                (realAdd (realNeg (realMul x (realAdd y z))) (realMul x y)) := by
                  rw [hEq0]
        _ = realAdd
              (realAdd (realMul x (realAdd y z))
                (realNeg (realMul x (realAdd y z))))
              (realMul x y) := by
                rw [← realAdd_assoc (V := V)
                  (realMul_mem_reals (V := V) hx hyz)
                  (realNeg_mem_reals (V := V) (realMul_mem_reals (V := V) hx hyz))
                  (realMul_mem_reals (V := V) hx hy)]
        _ = realAdd realZero (realMul x y) := by
              rw [realAdd_right_neg (V := V) (realMul_mem_reals (V := V) hx hyz)]
        _ = realMul x y := by
              rw [realAdd_zero_left (V := V) (realMul_mem_reals (V := V) hx hy)]
    exact
      calc
        realMul x (realAdd y z)
            = realAdd (realMul x (realAdd y z)) realZero := by
                symm
                exact realAdd_zero_right (V := V) (realMul_mem_reals (V := V) hx hyz)
        _ = realAdd (realMul x (realAdd y z))
              (realAdd (realNeg (realMul x z)) (realMul x z)) := by
                rw [realAdd_left_neg (V := V) (realMul_mem_reals (V := V) hx hz)]
        _ = realAdd
              (realAdd (realMul x (realAdd y z)) (realNeg (realMul x z)))
              (realMul x z) := by
                rw [← realAdd_assoc (V := V)
                  (realMul_mem_reals (V := V) hx hyz)
                  (realNeg_mem_reals (V := V) (realMul_mem_reals (V := V) hx hz))
                  (realMul_mem_reals (V := V) hx hz)]
        _ = realAdd (realMul x y) (realMul x z) := by
              rw [hStep]

lemma realMul_distrib_right_of_nonneg_factor {x y z : V}
    (hx0 : realLE realZero x) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V)) :
    realMul x (realAdd y z) = realAdd (realMul x y) (realMul x z) := by
  by_cases hy0 : realLE realZero y
  · by_cases hz0 : realLE realZero z
    · exact realMul_distrib_right_of_nonneg (V := V) hx0 hy0 hz0
    · exact realMul_distrib_right_mixed_of_nonneg (V := V) hx0 hy0 hz hz0
  · by_cases hz0 : realLE realZero z
    · calc
        realMul x (realAdd y z) = realMul x (realAdd z y) := by
            rw [realAdd_comm (V := V) hy hz]
        _ = realAdd (realMul x z) (realMul x y) := by
              exact realMul_distrib_right_mixed_of_nonneg (V := V) hx0 hz0 hy hy0
        _ = realAdd (realMul x y) (realMul x z) := by
              rw [realAdd_comm (V := V)
                (realMul_mem_reals (V := V) hx0.2.1 hz)
                (realMul_mem_reals (V := V) hx0.2.1 hy)]
    · have hy0' : realLE y realZero :=
          realLE_realZero_of_not_realZeroLE (V := V) hy hy0
      have hz0' : realLE z realZero :=
          realLE_realZero_of_not_realZeroLE (V := V) hz hz0
      have hnegy : realNeg y ∈ (reals : V) := realNeg_mem_reals (V := V) hy
      have hnegz : realNeg z ∈ (reals : V) := realNeg_mem_reals (V := V) hz
      have h0negy : realLE realZero (realNeg y) :=
        realNeg_nonneg_of_nonpos (V := V) hy0'
      have h0negz : realLE realZero (realNeg z) :=
        realNeg_nonneg_of_nonpos (V := V) hz0'
      calc
        realMul x (realAdd y z)
            = realMul x (realNeg (realAdd (realNeg y) (realNeg z))) := by
                have hEq : realNeg (realAdd (realNeg y) (realNeg z)) = realAdd y z := by
                  rw [realNeg_add (V := V) hnegy hnegz]
                  rw [realNeg_neg (V := V) hy, realNeg_neg (V := V) hz]
                rw [hEq]
        _ = realNeg (realMul x (realAdd (realNeg y) (realNeg z))) := by
              rw [realMul_neg_right (V := V) hx0.2.1
                (realAdd_mem_reals (V := V) hnegy hnegz)]
        _ = realNeg (realAdd (realMul x (realNeg y)) (realMul x (realNeg z))) := by
              rw [realMul_distrib_right_of_nonneg (V := V) hx0 h0negy h0negz]
        _ = realAdd (realNeg (realMul x (realNeg y))) (realNeg (realMul x (realNeg z))) := by
              rw [realNeg_add (V := V)
                (realMul_mem_reals (V := V) hx0.2.1 hnegy)
                (realMul_mem_reals (V := V) hx0.2.1 hnegz)]
        _ = realAdd (realMul x y) (realMul x z) := by
              rw [realMul_neg_right (V := V) hx0.2.1 hy]
              rw [realNeg_neg (V := V) (realMul_mem_reals (V := V) hx0.2.1 hy)]
              rw [realMul_neg_right (V := V) hx0.2.1 hz]
              rw [realNeg_neg (V := V) (realMul_mem_reals (V := V) hx0.2.1 hz)]

lemma realMul_distrib_right {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V)) :
    realMul x (realAdd y z) = realAdd (realMul x y) (realMul x z) := by
  by_cases hx0 : realLE realZero x
  · exact realMul_distrib_right_of_nonneg_factor (V := V) hx0 hy hz
  · have hx0' : realLE x realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
    have h0negx : realLE realZero (realNeg x) :=
      realNeg_nonneg_of_nonpos (V := V) hx0'
    have hxyNeg : realMul x y = realNeg (realMul (realNeg x) y) := by
      simpa [realNeg_neg (V := V) hx] using
        (realMul_neg_left (V := V) hnegx hy)
    have hxzNeg : realMul x z = realNeg (realMul (realNeg x) z) := by
      simpa [realNeg_neg (V := V) hx] using
        (realMul_neg_left (V := V) hnegx hz)
    calc
      realMul x (realAdd y z)
          = realNeg (realMul (realNeg x) (realAdd y z)) := by
              simpa [realNeg_neg (V := V) hx] using
                (realMul_neg_left (V := V) hnegx (realAdd_mem_reals (V := V) hy hz))
      _ = realNeg (realAdd (realMul (realNeg x) y) (realMul (realNeg x) z)) := by
            rw [realMul_distrib_right_of_nonneg_factor (V := V) h0negx hy hz]
      _ = realAdd (realNeg (realMul (realNeg x) y)) (realNeg (realMul (realNeg x) z)) := by
            rw [realNeg_add (V := V)
              (realMul_mem_reals (V := V) hnegx hy)
              (realMul_mem_reals (V := V) hnegx hz)]
      _ = realAdd (realMul x y) (realMul x z) := by
            rw [← hxyNeg, ← hxzNeg]

lemma realMul_distrib_left {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V)) :
    realMul (realAdd x y) z = realAdd (realMul x z) (realMul y z) := by
  rw [realMul_comm (V := V) (realAdd_mem_reals (V := V) hx hy) hz]
  rw [realMul_distrib_right (V := V) hz hx hy]
  rw [realMul_comm (V := V) hz hx]
  rw [realMul_comm (V := V) hz hy]

noncomputable def realOne : V :=
  realOfRational (rationalOfNat (1 : V))

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realOne_iff {p : V} :
    p ∈ (realOne : V) ↔ p ∈ (rationals : V) ∧ rationalLT p (rationalOfNat (1 : V)) := by
  simp [realOne]

lemma realOne_mem_reals :
    realOne ∈ (reals : V) := by
  exact realOfRational_mem_reals (V := V)
    (rationalOfNat_mem_rationals (V := V) one_mem_ω)

lemma realZero_le_realOne :
    realLE realZero (realOne : V) := by
  have h1Rat : rationalOfNat (1 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) one_mem_ω
  have h01 : rationalLE (rationalOfNat (0 : V)) (rationalOfNat (1 : V)) :=
    rationalLE_of_rationalLT (V := V)
      ((rationalPos_iff_zero_lt (V := V) h1Rat).1 (rationalOne_pos (V := V)))
  simpa [realOne] using
    (realZero_le_realOfRational_iff (V := V) h1Rat).2 h01

lemma realMulNonneg_one_right {x : V}
    (hx0 : realLE realZero x) :
    realMulNonneg x realOne = x := by
  have hx : x ∈ (reals : V) := hx0.2.1
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have h1Rat : rationalOfNat (1 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) one_mem_ω
  ext p
  constructor
  · intro hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with
      ⟨hpRat, hp0 | ⟨a, ha, haPos, b, hb, hbPos, hpab⟩⟩
    · exact mem_of_lt_zero_of_realLE_realZero (V := V) hx0 hpRat hp0
    · have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
      have hb1 : rationalLT b (rationalOfNat (1 : V)) :=
        (mem_realOne_iff (V := V)).1 hb |>.2
      have hMulLt : rationalLT (rationalMul a b) a := by
        have h := rationalLT_mul_left_of_pos (V := V) haPos hb1
        simpa [rationalMul_one_right (V := V) haRat] using h
      exact (mem_reals_iff (V := V)).1 hx |>.lower ha hpRat
        (rationalLT_trans (V := V) hpab hMulLt)
  · intro hp
    have hpRat : p ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx p hp
    have hNonnegCase :
        rationalLE (rationalOfNat (0 : V)) p →
        x ≠ realZero →
        p ∈ realMulNonneg x realOne := by
      intro h0p hxNe
      rcases exists_pos_gt_of_mem_of_nonneg_ne_zero (V := V) hx0 hxNe hp with
        ⟨a, ha, haPos, hpa⟩
      have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
      rcases exists_rationalMul_inverse_of_pos (V := V) haPos with
        ⟨aInv, haInvRat, haInvPos, haInvEq⟩
      have h0aInv : rationalLE (rationalOfNat (0 : V)) aInv :=
        rationalLE_of_rationalLT (V := V) <|
          (rationalPos_iff_zero_lt (V := V) haInvRat).1 haInvPos
      let s : V := rationalMul p aInv
      have hsRat : s ∈ (rationals : V) := by
        dsimp [s]
        exact rationalMul_mem_rationals (V := V) hpRat haInvRat
      have hs0 : rationalLE (rationalOfNat (0 : V)) s := by
        dsimp [s]
        exact rationalLE_zero_mul_nonneg (V := V) h0p h0aInv
      have hslt1 : rationalLT s (rationalOfNat (1 : V)) := by
        dsimp [s]
        have h := rationalLT_mul_right_of_pos (V := V) hpa haInvPos
        calc
          rationalLT (rationalMul p aInv) (rationalMul a aInv) := h
          _ = rationalOfNat (1 : V) := by rw [haInvEq]
      let b : V := rationalMid s (rationalOfNat (1 : V))
      have hbRat : b ∈ (rationals : V) := by
        dsimp [b]
        exact rationalMid_mem_rationals (V := V) hsRat h1Rat
      have hsltb : rationalLT s b := by
        dsimp [b]
        exact (rationalMid_between (V := V) hslt1).1
      have hblt1 : rationalLT b (rationalOfNat (1 : V)) := by
        dsimp [b]
        exact (rationalMid_between (V := V) hslt1).2
      have hbPos : rationalPos b := by
        dsimp [b]
        exact rationalMid_pos_of_nonneg_lt (V := V) hs0 hslt1
      have hasEq : rationalMul a s = p := by
        dsimp [s]
        calc
          rationalMul a (rationalMul p aInv) = rationalMul (rationalMul a p) aInv := by
                symm
                rw [rationalMul_assoc (V := V) haRat hpRat haInvRat]
          _ = rationalMul (rationalMul p a) aInv := by
                rw [rationalMul_comm (V := V) haRat hpRat]
          _ = rationalMul p (rationalMul a aInv) := by
                rw [rationalMul_assoc (V := V) hpRat haRat haInvRat]
          _ = rationalMul p (rationalOfNat (1 : V)) := by rw [haInvEq]
          _ = p := by rw [rationalMul_one_right (V := V) hpRat]
      have hltab : rationalLT p (rationalMul a b) := by
        have hsb : rationalLT (rationalMul a s) (rationalMul a b) :=
          rationalLT_mul_left_of_pos (V := V) haPos hsltb
        simpa [hasEq] using hsb
      exact (mem_realMulNonneg_iff (V := V)).2
        ⟨hpRat, Or.inr ⟨a, ha, haPos, b, (mem_realOne_iff (V := V)).2 ⟨hbRat, hblt1⟩, hbPos, hltab⟩⟩
    rcases rationalPos_zero_neg_trichotomy (V := V) hpRat with hpPos | hpZero | hpNeg
    · have h0p : rationalLE (rationalOfNat (0 : V)) p :=
        rationalLE_of_rationalLT (V := V)
          ((rationalPos_iff_zero_lt (V := V) hpRat).1 hpPos)
      have hpNotZeroCut : p ∉ (realZero : V) := by
        intro hp0
        rcases (mem_realZero_iff (V := V)).1 hp0 with ⟨_, hpLt0⟩
        exact (rationalLT_asymm (V := V) hpLt0)
          ((rationalPos_iff_zero_lt (V := V) hpRat).1 hpPos)
      exact hNonnegCase h0p (by
        intro hEq
        exact hpNotZeroCut (hEq ▸ hp))
    · have h0p : rationalLE (rationalOfNat (0 : V)) p := ⟨h0Rat, hpRat, Or.inl hpZero.symm⟩
      have hpNotZeroCut : p ∉ (realZero : V) := by
        intro hp0
        rcases (mem_realZero_iff (V := V)).1 hp0 with ⟨_, hpLt0⟩
        have h00 : rationalLT (rationalOfNat (0 : V)) (rationalOfNat (0 : V)) := by
          simpa [hpZero] using hpLt0
        exact (rationalLT_asymm (V := V) h00) h00
      exact hNonnegCase h0p (by
        intro hEq
        exact hpNotZeroCut (hEq ▸ hp))
    · have hnegRat : rationalNeg p ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hpRat
      have h0neg : rationalLT (rationalOfNat (0 : V)) (rationalNeg p) :=
        (rationalPos_iff_zero_lt (V := V) hnegRat).1 hpNeg
      have hp0 : rationalLT p (rationalOfNat (0 : V)) := by
        simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hpRat] using
          (rationalLT_neg_neg (V := V) h0neg)
      exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩

lemma realMulNonneg_one_left {x : V}
    (hx0 : realLE realZero x) :
    realMulNonneg realOne x = x := by
  rw [realMulNonneg_comm (V := V) (x := realOne) (y := x)]
  exact realMulNonneg_one_right (V := V) hx0

lemma realMul_one_right {x : V}
    (hx : x ∈ (reals : V)) :
    realMul x realOne = x := by
  by_cases hx0 : realLE realZero x
  · rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 (realZero_le_realOne (V := V))]
    exact realMulNonneg_one_right (V := V) hx0
  · have hx0' : realLE x realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
    have h0negx : realLE realZero (realNeg x) :=
      realNeg_nonneg_of_nonpos (V := V) hx0'
    have hEqNeg : realNeg (realMul x realOne) = realNeg x := by
      calc
        realNeg (realMul x realOne) = realMul (realNeg x) realOne := by
              symm
              exact realMul_neg_left (V := V) hx (realOne_mem_reals (V := V))
        _ = realNeg x := by
              rw [realMul_eq_realMulNonneg_of_nonneg (V := V) h0negx (realZero_le_realOne (V := V))]
              exact realMulNonneg_one_right (V := V) h0negx
    have h := congrArg realNeg hEqNeg
    simpa [realNeg_neg (V := V) (realMul_mem_reals (V := V) hx (realOne_mem_reals (V := V))),
      realNeg_neg (V := V) hx] using h

lemma realMul_one_left {x : V}
    (hx : x ∈ (reals : V)) :
    realMul realOne x = x := by
  rw [realMul_comm (V := V) (realOne_mem_reals (V := V)) hx]
  exact realMul_one_right (V := V) hx

/-- Inverse cut for positive reals: all negative rationals together with those whose
product with some positive rational upper bound of `x` is below `1`. -/
noncomputable def realInvPos (x : V) : V :=
  {p ∈ (rationals : V) ;
    rationalLT p (rationalOfNat (0 : V)) ∨
      ∃ a : V, a ∈ (rationals : V) ∧ a ∉ x ∧ rationalPos a ∧
        rationalLT (rationalMul p a) (rationalOfNat (1 : V))}

instance realInvPos.definable : ℒₛₑₜ-function₁[V] realInvPos := by
  have hBody : ℒₛₑₜ-relation₃[V] (fun p z x ↦
      p ∈ z ↔
        p ∈ (rationals : V) ∧
          (rationalLT p (rationalOfNat (0 : V)) ∨
            ∃ a : V, a ∈ (rationals : V) ∧ a ∉ x ∧ rationalPos a ∧
              rationalLT (rationalMul p a) (rationalOfNat (1 : V)))) := by
    letI : ℒₛₑₜ-function₁[V] rationalOfNat := rationalOfNat.definable
    letI : ℒₛₑₜ-function₂[V] rationalMul := rationalMul.definable
    letI : ℒₛₑₜ-predicate[V] rationalPos := rationalPos.definable
    definability
  have hRdef : ℒₛₑₜ-relation[V] (fun z x ↦
      ∀ p : V, p ∈ z ↔
        p ∈ (rationals : V) ∧
          (rationalLT p (rationalOfNat (0 : V)) ∨
            ∃ a : V, a ∈ (rationals : V) ∧ a ∉ x ∧ rationalPos a ∧
              rationalLT (rationalMul p a) (rationalOfNat (1 : V)))) :=
    Language.Definable.all hBody
  have hEq : (fun z x : V ↦ z = realInvPos x) =
      (fun z x ↦
        ∀ p : V, p ∈ z ↔
          p ∈ (rationals : V) ∧
            (rationalLT p (rationalOfNat (0 : V)) ∨
              ∃ a : V, a ∈ (rationals : V) ∧ a ∉ x ∧ rationalPos a ∧
                rationalLT (rationalMul p a) (rationalOfNat (1 : V)))) := by
    funext z x
    exact propext (by simp [realInvPos, mem_ext_iff])
  show ℒₛₑₜ-relation[V] (fun z x ↦ z = realInvPos x)
  exact hEq ▸ hRdef

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_realInvPos_iff {p x : V} :
    p ∈ realInvPos x ↔
      p ∈ (rationals : V) ∧
        (rationalLT p (rationalOfNat (0 : V)) ∨
          ∃ a : V, a ∈ (rationals : V) ∧ a ∉ x ∧ rationalPos a ∧
            rationalLT (rationalMul p a) (rationalOfNat (1 : V))) := by
  simp [realInvPos]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realInvPos_subset_rationals (x : V) :
    realInvPos x ⊆ (rationals : V) := by
  intro p hp
  exact (mem_realInvPos_iff (V := V)).1 hp |>.1

lemma realInvPos_mem_reals {x : V}
    (hxPos : realLT realZero x) :
    realInvPos x ∈ (reals : V) := by
  have hx : x ∈ (reals : V) := hxPos.2.1
  have hx0 : realLE realZero x := realLE_of_realLT (V := V) hxPos
  have hxNe : x ≠ realZero := by
    intro hEq
    exact ((ssubset_def (x := realZero) (y := x)).1 hxPos.2.2).2 hEq.symm
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have h1Rat : rationalOfNat (1 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) one_mem_ω
  rw [mem_reals_iff (V := V)]
  refine ⟨realInvPos_subset_rationals (V := V) x, ?_, ?_, ?_, ?_⟩
  · rcases exists_rational_lt (V := V) h0Rat with ⟨p, hpRat, hp0⟩
    exact ⟨p, (mem_realInvPos_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩⟩
  · rcases exists_mem_of_mem_reals (V := V) hx with ⟨b, hb⟩
    rcases exists_pos_gt_of_mem_of_nonneg_ne_zero (V := V) hx0 hxNe hb with
      ⟨a, ha, haPos, _⟩
    have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
    rcases exists_rationalMul_inverse_of_pos (V := V) haPos with
      ⟨aInv, haInvRat, haInvPos, haInvEq⟩
    refine ⟨aInv, haInvRat, ?_⟩
    intro haInvMem
    rcases (mem_realInvPos_iff (V := V)).1 haInvMem with
      ⟨_, haInv0 | ⟨q, hqRat, hqNot, hqPos, hmulLt⟩⟩
    · have h0Inv : rationalLT (rationalOfNat (0 : V)) aInv :=
        (rationalPos_iff_zero_lt (V := V) haInvRat).1 haInvPos
      exact (rationalLT_asymm (V := V) haInv0) h0Inv
    · have haq : rationalLT a q :=
        rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha hqRat hqNot
      have h1lt : rationalLT (rationalOfNat (1 : V)) (rationalMul aInv q) := by
        have h := rationalLT_mul_left_of_pos (V := V) haInvPos haq
        rw [rationalMul_comm (V := V) haInvRat haRat, haInvEq] at h
        exact h
      exact (rationalLT_asymm (V := V) hmulLt) h1lt
  · intro p hp q hqRat hqp
    rcases (mem_realInvPos_iff (V := V)).1 hp with
      ⟨_, hp0 | ⟨a, haRat, hax, haPos, hpa⟩⟩
    · exact (mem_realInvPos_iff (V := V)).2
        ⟨hqRat, Or.inl (rationalLT_trans (V := V) hqp hp0)⟩
    · have hqa : rationalLT (rationalMul q a) (rationalMul p a) :=
        rationalLT_mul_right_of_pos (V := V) hqp haPos
      exact (mem_realInvPos_iff (V := V)).2
        ⟨hqRat, Or.inr ⟨a, haRat, hax, haPos, rationalLT_trans (V := V) hqa hpa⟩⟩
  · intro p hp
    rcases (mem_realInvPos_iff (V := V)).1 hp with
      ⟨hpRat, hp0 | ⟨a, haRat, hax, haPos, hpa⟩⟩
    · rcases exists_rational_between (V := V) hp0 with ⟨q, hqRat, hpq, hq0⟩
      exact ⟨q, (mem_realInvPos_iff (V := V)).2 ⟨hqRat, Or.inl hq0⟩, hpq⟩
    · rcases exists_rationalMul_inverse_of_pos (V := V) haPos with
        ⟨aInv, haInvRat, haInvPos, haInvEq⟩
      have hpInv : rationalLT p aInv := by
        have h :
            rationalLT (rationalMul (rationalMul p a) aInv)
              (rationalMul (rationalOfNat (1 : V)) aInv) :=
          rationalLT_mul_right_of_pos (V := V) hpa haInvPos
        rw [rationalMul_assoc (V := V) hpRat haRat haInvRat, haInvEq,
          rationalMul_one_right (V := V) hpRat,
          rationalMul_one_left (V := V) haInvRat] at h
        exact h
      let q : V := rationalMid p aInv
      have hqRat : q ∈ (rationals : V) := by
        dsimp [q]
        exact rationalMid_mem_rationals (V := V) hpRat haInvRat
      have hpq : rationalLT p q := by
        dsimp [q]
        exact (rationalMid_between (V := V) hpInv).1
      have hqaInv : rationalLT q aInv := by
        dsimp [q]
        exact (rationalMid_between (V := V) hpInv).2
      have hqa : rationalLT (rationalMul q a) (rationalOfNat (1 : V)) := by
        have h := rationalLT_mul_right_of_pos (V := V) hqaInv haPos
        rw [rationalMul_comm (V := V) haInvRat haRat, haInvEq] at h
        exact h
      exact ⟨q, (mem_realInvPos_iff (V := V)).2
        ⟨hqRat, Or.inr ⟨a, haRat, hax, haPos, hqa⟩⟩, hpq⟩

noncomputable def realInv (x : V) : V :=
  open Classical in if _hx0 : realLE realZero x then
    realInvPos x
  else
    realNeg (realInvPos (realNeg x))

instance realInv.definable : ℒₛₑₜ-function₁[V] realInv := by
  have hR : ℒₛₑₜ-relation[V] (fun z x : V ↦
      (realLE realZero x ∧ z = realInvPos x) ∨
        (¬ realLE realZero x ∧ z = realNeg (realInvPos (realNeg x)))) := by
    letI : ℒₛₑₜ-function₁[V] realInvPos := realInvPos.definable
    letI : ℒₛₑₜ-function₁[V] realNeg := realNeg.definable
    definability
  have hEq : (fun z x : V ↦ z = realInv x) =
      (fun z x : V ↦
        (realLE realZero x ∧ z = realInvPos x) ∨
          (¬ realLE realZero x ∧ z = realNeg (realInvPos (realNeg x)))) := by
    funext z x
    exact propext <| by
      by_cases hx0 : realLE realZero x
      · simp [realInv, hx0]
      · simp [realInv, hx0]
  show ℒₛₑₜ-relation[V] (fun z x ↦ z = realInv x)
  exact hEq ▸ hR

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realInv_eq_realInvPos_of_nonneg {x : V}
    (hx0 : realLE realZero x) :
    realInv x = realInvPos x := by
  simp [realInv, hx0]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realInv_eq_realNeg_realInvPos_neg {x : V}
    (hx0 : ¬ realLE realZero x) :
    realInv x = realNeg (realInvPos (realNeg x)) := by
  simp [realInv, hx0]

lemma realInv_mem_reals {x : V}
    (hx : x ∈ (reals : V)) (hxNe : x ≠ realZero) :
    realInv x ∈ (reals : V) := by
  by_cases hx0 : realLE realZero x
  · have hxPos : realLT realZero x :=
      realLT_of_realLE_of_ne (V := V) hx0 (by
        intro hEq
        exact hxNe hEq.symm)
    simpa [realInv, hx0] using realInvPos_mem_reals (V := V) hxPos
  · have hx0' : realLE x realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
    have h0negx : realLE realZero (realNeg x) :=
      realNeg_nonneg_of_nonpos (V := V) hx0'
    have hnegxNe : realNeg x ≠ realZero := by
      intro hEq
      apply hxNe
      have h := congrArg realNeg hEq
      simpa [realNeg_zero (V := V), realNeg_neg (V := V) hx] using h
    have hnegxPos : realLT realZero (realNeg x) :=
      realLT_of_realLE_of_ne (V := V) h0negx hnegxNe.symm
    simpa [realInv, hx0] using
      realNeg_mem_reals (V := V) (realInvPos_mem_reals (V := V) hnegxPos)

lemma realZero_le_realInvPos {x : V}
    (hxPos : realLT realZero x) :
    realLE realZero (realInvPos x) := by
  refine ⟨realZero_mem_reals, realInvPos_mem_reals (V := V) hxPos, ?_⟩
  intro p hp
  rcases (mem_realZero_iff (V := V)).1 hp with ⟨hpRat, hp0⟩
  exact (mem_realInvPos_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩

lemma realMulNonneg_invPos_right {x : V}
    (hxPos : realLT realZero x) :
    realMulNonneg x (realInvPos x) = realOne := by
  have hx : x ∈ (reals : V) := hxPos.2.1
  have hx0 : realLE realZero x := realLE_of_realLT (V := V) hxPos
  have hxNe : x ≠ realZero := by
    intro hEq
    exact ((ssubset_def (x := realZero) (y := x)).1 hxPos.2.2).2 hEq.symm
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have h1Rat : rationalOfNat (1 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) one_mem_ω
  have h01 : rationalLT (rationalOfNat (0 : V)) (rationalOfNat (1 : V)) :=
    (rationalPos_iff_zero_lt (V := V) h1Rat).1 (rationalOne_pos (V := V))
  ext p
  constructor
  · intro hp
    rcases (mem_realMulNonneg_iff (V := V)).1 hp with
      ⟨hpRat, hp0 | ⟨a, ha, haPos, b, hb, hbPos, hpab⟩⟩
    · exact (mem_realOne_iff (V := V)).2 ⟨hpRat, rationalLT_trans (V := V) hp0 h01⟩
    · have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
      rcases (mem_realInvPos_iff (V := V)).1 hb with
        ⟨hbRat, hb0 | ⟨q, hqRat, hqNot, hqPos, hbq⟩⟩
      · have h0b : rationalLT (rationalOfNat (0 : V)) b :=
          (rationalPos_iff_zero_lt (V := V) hbRat).1 hbPos
        exact False.elim <| (rationalLT_asymm (V := V) hb0) h0b
      · have haq : rationalLT a q :=
          rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha hqRat hqNot
        have habqb : rationalLT (rationalMul a b) (rationalMul q b) :=
          rationalLT_mul_right_of_pos (V := V) haq hbPos
        have hqb1 : rationalLT (rationalMul q b) (rationalOfNat (1 : V)) := by
          rw [rationalMul_comm (V := V) hqRat hbRat]
          exact hbq
        exact (mem_realOne_iff (V := V)).2 ⟨hpRat,
          rationalLT_trans (V := V) hpab <| rationalLT_trans (V := V) habqb hqb1⟩
  · intro hp
    rcases (mem_realOne_iff (V := V)).1 hp with ⟨hpRat, hp1⟩
    have hNonnegCase :
        rationalLE (rationalOfNat (0 : V)) p →
        p ∈ realMulNonneg x (realInvPos x) := by
      intro h0p
      rcases exists_mem_of_mem_reals (V := V) hx with ⟨b₀, hb₀⟩
      rcases exists_pos_gt_of_mem_of_nonneg_ne_zero (V := V) hx0 hxNe hb₀ with
        ⟨a₀, ha₀, ha₀Pos, _⟩
      have ha₀Rat : a₀ ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a₀ ha₀
      have h0a₀ : rationalLT (rationalOfNat (0 : V)) a₀ :=
        (rationalPos_iff_zero_lt (V := V) ha₀Rat).1 ha₀Pos
      let δ : V := rationalAdd (rationalOfNat (1 : V)) (rationalNeg p)
      have hnegpRat : rationalNeg p ∈ (rationals : V) := rationalNeg_mem_rationals (V := V) hpRat
      have hδRat : δ ∈ (rationals : V) := by
        dsimp [δ]
        exact rationalAdd_mem_rationals (V := V) h1Rat hnegpRat
      have hδPos : rationalPos δ := by
        dsimp [δ]
        have h1gtp : rationalGT (rationalOfNat (1 : V)) p := by
          simpa [rationalLT] using hp1
        exact (rationalGT_iff_pos_add_neg (V := V) h1Rat hpRat).1 h1gtp
      have hδa₀Rat : rationalMul δ a₀ ∈ (rationals : V) :=
        rationalMul_mem_rationals (V := V) hδRat ha₀Rat
      have hδa₀Pos : rationalPos (rationalMul δ a₀) :=
        rationalMul_pos (V := V) hδPos ha₀Pos
      have h0δa₀ : rationalLT (rationalOfNat (0 : V)) (rationalMul δ a₀) :=
        (rationalPos_iff_zero_lt (V := V) hδa₀Rat).1 hδa₀Pos
      let ε : V := rationalMid (rationalOfNat (0 : V)) (rationalMul δ a₀)
      have hεRat : ε ∈ (rationals : V) := by
        dsimp [ε]
        exact rationalMid_mem_rationals (V := V) h0Rat hδa₀Rat
      have hεPos : rationalPos ε := by
        dsimp [ε]
        exact rationalMid_pos_of_nonneg_lt (V := V)
          (rationalLE_refl (V := V) h0Rat) h0δa₀
      have hεδa₀ : rationalLT ε (rationalMul δ a₀) := by
        dsimp [ε]
        exact (rationalMid_between (V := V) h0δa₀).2
      rcases exists_not_mem_add_neg_of_pos (V := V) hx hεPos with ⟨q, hqRat, hqNot, hqSub⟩
      have ha₀q : rationalLT a₀ q :=
        rationalLT_of_mem_of_not_mem_of_mem_reals (V := V) hx ha₀ hqRat hqNot
      have hδa₀δq : rationalLT (rationalMul δ a₀) (rationalMul δ q) :=
        rationalLT_mul_left_of_pos (V := V) hδPos ha₀q
      have hεδq : rationalLT ε (rationalMul δ q) :=
        rationalLT_trans (V := V) hεδa₀ hδa₀δq
      have h0q : rationalLT (rationalOfNat (0 : V)) q :=
        rationalLT_trans (V := V) h0a₀ ha₀q
      have hqPos : rationalPos q := (rationalPos_iff_zero_lt (V := V) hqRat).2 h0q
      have h0qLe : rationalLE (rationalOfNat (0 : V)) q :=
        rationalLE_of_rationalLT (V := V) h0q
      let a : V := rationalAdd q (rationalNeg ε)
      have ha : a ∈ x := by
        dsimp [a]
        exact hqSub
      have haRat : a ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx a ha
      have hpqRat : rationalMul p q ∈ (rationals : V) :=
        rationalMul_mem_rationals (V := V) hpRat hqRat
      have h0pq : rationalLE (rationalOfNat (0 : V)) (rationalMul p q) :=
        rationalLE_zero_mul_nonneg (V := V) h0p h0qLe
      have hnegεRat : rationalNeg ε ∈ (rationals : V) :=
        rationalNeg_mem_rationals (V := V) hεRat
      have hnegpqRat : rationalNeg (rationalMul p q) ∈ (rationals : V) :=
        rationalNeg_mem_rationals (V := V) hpqRat
      have hδqEq : rationalMul δ q =
          rationalAdd q (rationalNeg (rationalMul p q)) := by
        dsimp [δ]
        calc
          rationalMul (rationalAdd (rationalOfNat (1 : V)) (rationalNeg p)) q
              = rationalAdd (rationalMul (rationalOfNat (1 : V)) q)
                  (rationalMul (rationalNeg p) q) := by
                    rw [rationalMul_distrib_right (V := V) h1Rat hnegpRat hqRat]
          _ = rationalAdd q (rationalMul (rationalNeg p) q) := by
                rw [rationalMul_one_left (V := V) hqRat]
          _ = rationalAdd q (rationalNeg (rationalMul p q)) := by
                rw [rationalMul_neg_left (V := V) hpRat hqRat]
      have hsumLt : rationalLT (rationalAdd ε (rationalMul p q)) q := by
        calc
          rationalLT (rationalAdd ε (rationalMul p q))
              (rationalAdd (rationalMul δ q) (rationalMul p q)) := by
                exact rationalLT_add_right (V := V) hεδq hpqRat
          _ = q := by
                rw [hδqEq]
                rw [rationalAdd_assoc (V := V) hqRat hnegpqRat hpqRat]
                rw [rationalAdd_left_neg (V := V) hpqRat]
                rw [rationalAdd_zero_right (V := V) hqRat]
      have hshiftLt :
          rationalLT (rationalAdd (rationalNeg ε) (rationalAdd ε (rationalMul p q)))
            (rationalAdd (rationalNeg ε) q) :=
        rationalLT_add_left (V := V) hnegεRat hsumLt
      have hpqLtA : rationalLT (rationalMul p q) a := by
        dsimp [a]
        calc
          rationalMul p q = rationalAdd (rationalOfNat (0 : V)) (rationalMul p q) := by
                symm
                exact rationalAdd_zero_left (V := V) hpqRat
          _ = rationalAdd (rationalAdd (rationalNeg ε) ε) (rationalMul p q) := by
                rw [rationalAdd_left_neg (V := V) hεRat]
          _ = rationalAdd (rationalNeg ε) (rationalAdd ε (rationalMul p q)) := by
                symm
                exact (rationalAdd_assoc (V := V) hnegεRat hεRat hpqRat).symm
          rationalLT _ (rationalAdd (rationalNeg ε) q) := hshiftLt
          _ = rationalAdd q (rationalNeg ε) := by
                rw [rationalAdd_comm (V := V) hnegεRat hqRat]
      have h0a : rationalLT (rationalOfNat (0 : V)) a :=
        rationalLT_of_rationalLE_of_rationalLT (V := V) h0pq hpqLtA
      have haPos : rationalPos a := (rationalPos_iff_zero_lt (V := V) haRat).2 h0a
      rcases exists_rationalMul_inverse_of_pos (V := V) haPos with
        ⟨aInv, haInvRat, haInvPos, haInvEq⟩
      have h0aInv : rationalLE (rationalOfNat (0 : V)) aInv :=
        rationalLE_of_rationalLT (V := V) <|
          (rationalPos_iff_zero_lt (V := V) haInvRat).1 haInvPos
      let s : V := rationalMul p aInv
      have hsRat : s ∈ (rationals : V) := by
        dsimp [s]
        exact rationalMul_mem_rationals (V := V) hpRat haInvRat
      have hs0 : rationalLE (rationalOfNat (0 : V)) s := by
        dsimp [s]
        exact rationalLE_zero_mul_nonneg (V := V) h0p h0aInv
      have hsqLt1 : rationalLT (rationalMul s q) (rationalOfNat (1 : V)) := by
        have h :
            rationalLT (rationalMul (rationalMul p q) aInv)
              (rationalMul a aInv) :=
          rationalLT_mul_right_of_pos (V := V) hpqLtA haInvPos
        have hsEq : rationalMul (rationalMul p q) aInv = rationalMul s q := by
          dsimp [s]
          calc
            rationalMul (rationalMul p q) aInv = rationalMul p (rationalMul q aInv) := by
                  rw [rationalMul_assoc (V := V) hpRat hqRat haInvRat]
            _ = rationalMul p (rationalMul aInv q) := by
                  rw [rationalMul_comm (V := V) hqRat haInvRat]
            _ = rationalMul (rationalMul p aInv) q := by
                  symm
                  rw [rationalMul_assoc (V := V) hpRat haInvRat hqRat]
        have hOne : rationalMul a aInv = rationalOfNat (1 : V) := by
          rw [haInvEq]
        simpa [hsEq, hOne] using h
      rcases exists_rationalMul_inverse_of_pos (V := V) hqPos with
        ⟨qInv, hqInvRat, hqInvPos, hqInvEq⟩
      let b : V := rationalMid s qInv
      have hbRat : b ∈ (rationals : V) := by
        dsimp [b]
        exact rationalMid_mem_rationals (V := V) hsRat hqInvRat
      have hsltqInv : rationalLT s qInv := by
        have hsqInv : rationalLT (rationalMul (rationalMul s q) qInv) qInv := by
          simpa [rationalMul_one_left (V := V) hqInvRat] using
            (rationalLT_mul_right_of_pos (V := V) hsqLt1 hqInvPos)
        have hsEq2 : rationalMul (rationalMul s q) qInv = s := by
          calc
            rationalMul (rationalMul s q) qInv = rationalMul s (rationalMul q qInv) := by
                  rw [rationalMul_assoc (V := V) hsRat hqRat hqInvRat]
            _ = rationalMul s (rationalOfNat (1 : V)) := by rw [hqInvEq]
            _ = s := by rw [rationalMul_one_right (V := V) hsRat]
        simpa [hsEq2] using hsqInv
      have hsltb : rationalLT s b := by
        dsimp [b]
        exact (rationalMid_between (V := V) hsltqInv).1
      have hbltqInv : rationalLT b qInv := by
        dsimp [b]
        exact (rationalMid_between (V := V) hsltqInv).2
      have hbPos : rationalPos b := by
        dsimp [b]
        exact rationalMid_pos_of_nonneg_lt (V := V) hs0 hsltqInv
      have hbqLt1 : rationalLT (rationalMul b q) (rationalOfNat (1 : V)) := by
        have h := rationalLT_mul_right_of_pos (V := V) hbltqInv hqPos
        simpa [rationalMul_comm (V := V) hqInvRat hqRat, hqInvEq] using h
      have hb : b ∈ realInvPos x := by
        exact (mem_realInvPos_iff (V := V)).2
          ⟨hbRat, Or.inr ⟨q, hqRat, hqNot, hqPos, hbqLt1⟩⟩
      have hasEq : rationalMul a s = p := by
        dsimp [s]
        calc
          rationalMul a (rationalMul p aInv) = rationalMul (rationalMul a p) aInv := by
                symm
                rw [rationalMul_assoc (V := V) haRat hpRat haInvRat]
          _ = rationalMul (rationalMul p a) aInv := by
                rw [rationalMul_comm (V := V) haRat hpRat]
          _ = rationalMul p (rationalMul a aInv) := by
                rw [rationalMul_assoc (V := V) hpRat haRat haInvRat]
          _ = rationalMul p (rationalOfNat (1 : V)) := by rw [haInvEq]
          _ = p := by rw [rationalMul_one_right (V := V) hpRat]
      have hltab : rationalLT p (rationalMul a b) := by
        have hsb : rationalLT (rationalMul a s) (rationalMul a b) :=
          rationalLT_mul_left_of_pos (V := V) haPos hsltb
        simpa [hasEq] using hsb
      exact (mem_realMulNonneg_iff (V := V)).2
        ⟨hpRat, Or.inr ⟨a, ha, haPos, b, hb, hbPos, hltab⟩⟩
    rcases rationalPos_zero_neg_trichotomy (V := V) hpRat with hpPos | hpZero | hpNeg
    · have h0p : rationalLE (rationalOfNat (0 : V)) p :=
        rationalLE_of_rationalLT (V := V)
          ((rationalPos_iff_zero_lt (V := V) hpRat).1 hpPos)
      exact hNonnegCase h0p
    · have h0p : rationalLE (rationalOfNat (0 : V)) p := ⟨h0Rat, hpRat, Or.inl hpZero.symm⟩
      exact hNonnegCase h0p
    · have hnegRat : rationalNeg p ∈ (rationals : V) :=
          rationalNeg_mem_rationals (V := V) hpRat
      have h0neg : rationalLT (rationalOfNat (0 : V)) (rationalNeg p) :=
        (rationalPos_iff_zero_lt (V := V) hnegRat).1 hpNeg
      have hp0 : rationalLT p (rationalOfNat (0 : V)) := by
        simpa [rationalNeg_zero (V := V), rationalNeg_neg (V := V) hpRat] using
          (rationalLT_neg_neg (V := V) h0neg)
      exact (mem_realMulNonneg_iff (V := V)).2 ⟨hpRat, Or.inl hp0⟩

lemma realMulNonneg_invPos_left {x : V}
    (hxPos : realLT realZero x) :
    realMulNonneg (realInvPos x) x = realOne := by
  rw [realMulNonneg_comm (V := V) (x := realInvPos x) (y := x)]
  exact realMulNonneg_invPos_right (V := V) hxPos

lemma realMul_inv_right {x : V}
    (hx : x ∈ (reals : V)) (hxNe : x ≠ realZero) :
    realMul x (realInv x) = realOne := by
  by_cases hx0 : realLE realZero x
  · have hxPos : realLT realZero x :=
      realLT_of_realLE_of_ne (V := V) hx0 (by
        intro hEq
        exact hxNe hEq.symm)
    rw [realInv_eq_realInvPos_of_nonneg (V := V) hx0]
    rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0
      (realZero_le_realInvPos (V := V) hxPos)]
    exact realMulNonneg_invPos_right (V := V) hxPos
  · have hx0' : realLE x realZero :=
        realLE_realZero_of_not_realZeroLE (V := V) hx hx0
    have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
    have h0negx : realLE realZero (realNeg x) :=
      realNeg_nonneg_of_nonpos (V := V) hx0'
    have hnegxNe : realNeg x ≠ realZero := by
      intro hEq
      apply hxNe
      have h := congrArg realNeg hEq
      simpa [realNeg_zero (V := V), realNeg_neg (V := V) hx] using h
    have hnegxPos : realLT realZero (realNeg x) :=
      realLT_of_realLE_of_ne (V := V) h0negx hnegxNe.symm
    calc
      realMul x (realInv x)
          = realMul x (realNeg (realInvPos (realNeg x))) := by
              rw [realInv_eq_realNeg_realInvPos_neg (V := V) hx0]
      _ = realMul (realNeg (realNeg x)) (realNeg (realInvPos (realNeg x))) := by
            conv_lhs =>
              lhs
              rw [← realNeg_neg (V := V) hx]
      _ = realMul (realNeg x) (realInvPos (realNeg x)) := by
            rw [realMul_neg_neg (V := V) hnegx
              (realInvPos_mem_reals (V := V) hnegxPos)]
      _ = realOne := by
            rw [realMul_eq_realMulNonneg_of_nonneg (V := V) h0negx
              (realZero_le_realInvPos (V := V) hnegxPos)]
            exact realMulNonneg_invPos_right (V := V) hnegxPos

lemma realMul_inv_left {x : V}
    (hx : x ∈ (reals : V)) (hxNe : x ≠ realZero) :
    realMul (realInv x) x = realOne := by
  rw [realMul_comm (V := V) (realInv_mem_reals (V := V) hx hxNe) hx]
  exact realMul_inv_right (V := V) hx hxNe

lemma realMul_inverse_unique {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hxNe : x ≠ realZero)
    (hxy : realMul x y = realOne) :
    y = realInv x := by
  have hInv : realInv x ∈ (reals : V) := realInv_mem_reals (V := V) hx hxNe
  calc
    y = realMul realOne y := by
          symm
          exact realMul_one_left (V := V) hy
    _ = realMul (realMul (realInv x) x) y := by
          rw [realMul_inv_left (V := V) hx hxNe]
    _ = realMul (realInv x) (realMul x y) := by
          rw [realMul_assoc (V := V) hInv hx hy]
    _ = realMul (realInv x) realOne := by
          rw [hxy]
    _ = realInv x := by
          rw [realMul_one_right (V := V) hInv]

lemma realInv_realOfRational_of_pos {p q : V}
    (hpPos : rationalPos p) (hq : q ∈ (rationals : V))
    (hpq : rationalMul p q = rationalOfNat (1 : V)) :
    realInv (realOfRational p) = realOfRational q := by
  have hp : p ∈ (rationals : V) := rationalPos_mem_rationals (V := V) hpPos
  have h0Rat : rationalOfNat (0 : V) ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) zero_mem_ω
  have hpReal : realOfRational p ∈ (reals : V) :=
    realOfRational_mem_reals (V := V) hp
  have hqReal : realOfRational q ∈ (reals : V) :=
    realOfRational_mem_reals (V := V) hq
  have hpNeZero : realOfRational p ≠ realZero := by
    intro hpZero
    have hp0 : p = rationalOfNat (0 : V) :=
      (realOfRational_eq_iff (V := V) hp h0Rat).1 (by
        simpa [realZero] using hpZero)
    exact rationalPos_ne_zero (V := V) hpPos hp0
  have hmul : realMul (realOfRational p) (realOfRational q) = realOne := by
    rw [realMul_realOfRational (V := V) hp hq, hpq]
    rfl
  exact (realMul_inverse_unique (V := V) hpReal hqReal hpNeZero hmul).symm

lemma exists_inv_nat_real_lt_of_pos {x : V}
    (hxPos : realLT realZero x) :
    ∃ n ∈ (ω : V), n ≠ (0 : V) ∧ realLT (realInv (realOfNat n)) x := by
  have hx : x ∈ (reals : V) := hxPos.2.1
  have hx0 : realLE realZero x := realLE_of_realLT (V := V) hxPos
  have hxNe : x ≠ realZero := by
    intro hEq
    exact ((ssubset_def (x := realZero) (y := x)).1 hxPos.2.2).2 hEq.symm
  rcases exists_pos_mem_of_nonneg_ne_zero (V := V) hx0 hxNe with ⟨p, hp, hpPos⟩
  have hpRat : p ∈ (rationals : V) := subset_rationals_of_mem_reals (V := V) hx p hp
  rcases exists_rationalMul_inverse_of_pos (V := V) hpPos with
    ⟨pInv, hpInvRat, hpInvPos, hpInvEq⟩
  rcases exists_nat_real_gt (V := V) (realOfRational_mem_reals (V := V) hpInvRat) with
    ⟨n, hnω, hpInvLtNReal⟩
  have hnRat : rationalOfNat n ∈ (rationals : V) :=
    rationalOfNat_mem_rationals (V := V) hnω
  have hpInvLtN : rationalLT pInv (rationalOfNat n) := by
    simpa [realOfNat] using
      (realOfRational_lt_iff (V := V) hpInvRat hnRat).1 hpInvLtNReal
  have hn0 : n ≠ (0 : V) := by
    intro hn0
    have hpInvLt0 : rationalLT pInv (rationalOfNat (0 : V)) := by
      simpa [hn0] using hpInvLtN
    have h0pInv : rationalLT (rationalOfNat (0 : V)) pInv :=
      (rationalPos_iff_zero_lt (V := V) hpInvRat).1 hpInvPos
    exact (rationalLT_asymm (V := V) hpInvLt0) h0pInv
  have hnPos : rationalPos (rationalOfNat n) := by
    have h01 : rationalLT (rationalOfNat (0 : V)) (rationalOfNat (1 : V)) :=
      by simpa using rationalOfNat_lt_succ (V := V) zero_mem_ω
    have h1n : rationalLE (rationalOfNat (1 : V)) (rationalOfNat n) := by
      exact (rationalOfNat_le_iff (V := V) one_mem_ω hnω).2
        (one_subset_of_ne_zero_mem_ω (V := V) hnω hn0)
    exact (rationalPos_iff_zero_lt (V := V) hnRat).2
      (rationalLT_of_rationalLT_of_rationalLE (V := V) h01 h1n)
  rcases exists_rationalMul_inverse_of_pos (V := V) hnPos with
    ⟨nInv, hnInvRat, hnInvPos, hnInvEq⟩
  have h1np : rationalLT (rationalOfNat (1 : V)) (rationalMul (rationalOfNat n) p) := by
    have h := rationalLT_mul_right_of_pos (V := V) hpInvLtN hpPos
    have hleft : rationalMul pInv p = rationalOfNat (1 : V) := by
      rw [rationalMul_comm (V := V) hpInvRat hpRat]
      exact hpInvEq
    simpa [hleft] using h
  have hnInvLtP : rationalLT nInv p := by
    have h := rationalLT_mul_right_of_pos (V := V) h1np hnInvPos
    have hleft : rationalMul (rationalOfNat (1 : V)) nInv = nInv := by
      rw [rationalMul_one_left (V := V) hnInvRat]
    have hright : rationalMul (rationalMul (rationalOfNat n) p) nInv = p := by
      calc
        rationalMul (rationalMul (rationalOfNat n) p) nInv
            = rationalMul (rationalMul p (rationalOfNat n)) nInv := by
                rw [rationalMul_comm (V := V) hnRat hpRat]
        _ = rationalMul p (rationalMul (rationalOfNat n) nInv) := by
              rw [rationalMul_assoc (V := V) hpRat hnRat hnInvRat]
        _ = rationalMul p (rationalOfNat (1 : V)) := by
              rw [hnInvEq]
        _ = p := by
              rw [rationalMul_one_right (V := V) hpRat]
    simpa [hleft, hright] using h
  have hInvLtX : realLT (realOfRational nInv) x := by
    have hsubset : realOfRational nInv ⊆ x := by
      intro r hr
      rcases (mem_realOfRational_iff (V := V)).1 hr with ⟨hrRat, hrInv⟩
      exact (mem_reals_iff (V := V)).1 hx |>.lower hp hrRat
        (rationalLT_trans (V := V) hrInv hnInvLtP)
    have hpNot : p ∉ realOfRational nInv := by
      intro hpInvCut
      have hpnInv : rationalLT p nInv :=
        (mem_realOfRational_iff (V := V)).1 hpInvCut |>.2
      exact (rationalLT_asymm (V := V) hnInvLtP) hpnInv
    refine ⟨realOfRational_mem_reals (V := V) hnInvRat, hx, ?_⟩
    exact SSubset.of_subset_of_not_mem_of_mem hsubset hpNot hp
  refine ⟨n, hnω, hn0, ?_⟩
  rw [realOfNat]
  rw [realInv_realOfRational_of_pos (V := V) hnPos hnInvRat hnInvEq]
  exact hInvLtX

lemma exists_realMul_inverse {x : V}
    (hx : x ∈ (reals : V)) (hxNe : x ≠ realZero) :
    ∃ y ∈ (reals : V), realMul x y = realOne := by
  exact ⟨realInv x, realInv_mem_reals (V := V) hx hxNe,
    realMul_inv_right (V := V) hx hxNe⟩

lemma realLT_iff_realZero_LT_add_neg {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLT x y ↔ realLT realZero (realAdd y (realNeg x)) := by
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have hyx : realAdd y (realNeg x) ∈ (reals : V) := realAdd_mem_reals (V := V) hy hnegx
  constructor
  · intro hxy
    have h : realLT (realAdd x (realNeg x)) (realAdd y (realNeg x)) :=
      realLT_add_right (V := V) hxy hnegx
    simpa [realAdd_right_neg (V := V) hx, realAdd_zero_left (V := V) hyx] using h
  · intro hxy
    have h : realLT (realAdd realZero x) (realAdd (realAdd y (realNeg x)) x) :=
      realLT_add_right (V := V) hxy hx
    have hEq : realAdd (realAdd y (realNeg x)) x = y := by
      calc
        realAdd (realAdd y (realNeg x)) x = realAdd y (realAdd (realNeg x) x) := by
          rw [realAdd_assoc (V := V) hy hnegx hx]
        _ = realAdd y realZero := by
          rw [realAdd_left_neg (V := V) hx]
        _ = y := by
          rw [realAdd_zero_right (V := V) hy]
    simpa [realAdd_zero_left (V := V) hx, hEq] using h

lemma realMul_pos {x y : V}
    (hxPos : realLT realZero x) (hyPos : realLT realZero y) :
    realLT realZero (realMul x y) := by
  have hx0 : realLE realZero x := realLE_of_realLT (V := V) hxPos
  have hy0 : realLE realZero y := realLE_of_realLT (V := V) hyPos
  have hxNe : x ≠ realZero := by
    intro hEq
    exact ((ssubset_def (x := realZero) (y := x)).1 hxPos.2.2).2 hEq.symm
  have hyNe : y ≠ realZero := by
    intro hEq
    exact ((ssubset_def (x := realZero) (y := y)).1 hyPos.2.2).2 hEq.symm
  have hxy0 : realLE realZero (realMul x y) := by
    rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hy0]
    exact realZero_le_realMulNonneg (V := V) hx0 hy0
  have hxyNe : realMul x y ≠ realZero := by
    rw [realMul_eq_realMulNonneg_of_nonneg (V := V) hx0 hy0]
    exact realMulNonneg_ne_zero_of_nonneg_ne_zero (V := V) hx0 hy0 hxNe hyNe
  exact realLT_of_realLE_of_ne (V := V) hxy0 (by
    intro hEq
    exact hxyNe hEq.symm)

lemma realLT_mul_right_of_pos {x y z : V}
    (hxy : realLT x y) (hzPos : realLT realZero z) :
    realLT (realMul x z) (realMul y z) := by
  have hx : x ∈ (reals : V) := hxy.1
  have hy : y ∈ (reals : V) := hxy.2.1
  have hz : z ∈ (reals : V) := hzPos.2.1
  have hnegx : realNeg x ∈ (reals : V) := realNeg_mem_reals (V := V) hx
  have hDiffPos : realLT realZero (realAdd y (realNeg x)) :=
    (realLT_iff_realZero_LT_add_neg (V := V) hx hy).1 hxy
  have hMulPos : realLT realZero (realMul (realAdd y (realNeg x)) z) :=
    realMul_pos (V := V) hDiffPos hzPos
  have hEq : realMul (realAdd y (realNeg x)) z =
      realAdd (realMul y z) (realNeg (realMul x z)) := by
    calc
      realMul (realAdd y (realNeg x)) z
          = realAdd (realMul y z) (realMul (realNeg x) z) := by
              rw [realMul_distrib_left (V := V) hy hnegx hz]
      _ = realAdd (realMul y z) (realNeg (realMul x z)) := by
            rw [realMul_neg_left (V := V) hx hz]
  rw [hEq] at hMulPos
  exact (realLT_iff_realZero_LT_add_neg (V := V)
    (realMul_mem_reals (V := V) hx hz)
    (realMul_mem_reals (V := V) hy hz)).2 hMulPos

lemma realLT_mul_left_of_pos {x y z : V}
    (hzPos : realLT realZero z) (hxy : realLT x y) :
    realLT (realMul z x) (realMul z y) := by
  rw [realMul_comm (V := V) hzPos.2.1 hxy.1,
    realMul_comm (V := V) hzPos.2.1 hxy.2.1]
  exact realLT_mul_right_of_pos (V := V) hxy hzPos

lemma realLE_mul_right_of_pos {x y z : V}
    (hxy : realLE x y) (hzPos : realLT realZero z) :
    realLE (realMul x z) (realMul y z) := by
  by_cases hEq : x = y
  · subst hEq
    exact realLE_refl (V := V) (realMul_mem_reals (V := V) hxy.1 hzPos.2.1)
  · exact realLE_of_realLT (V := V)
      (realLT_mul_right_of_pos (V := V)
        (realLT_of_realLE_of_ne (V := V) hxy hEq) hzPos)

lemma realLE_mul_left_of_pos {x y z : V}
    (hzPos : realLT realZero z) (hxy : realLE x y) :
    realLE (realMul z x) (realMul z y) := by
  rw [realMul_comm (V := V) hzPos.2.1 hxy.1,
    realMul_comm (V := V) hzPos.2.1 hxy.2.1]
  exact realLE_mul_right_of_pos (V := V) hxy hzPos

def IsUpperBound (A u : V) : Prop :=
  u ∈ (reals : V) ∧ ∀ x : V, x ∈ A → realLE x u

def IsLeastUpperBound (A s : V) : Prop :=
  IsUpperBound A s ∧ ∀ u : V, IsUpperBound A u → realLE s u

def IsBoundedAbove (A : V) : Prop :=
  ∃ u : V, IsUpperBound A u

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsUpperBound.mem_reals {A u : V} (hu : IsUpperBound A u) :
    u ∈ (reals : V) := hu.1

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsUpperBound.realLE {A u x : V} (hu : IsUpperBound A u) (hxA : x ∈ A) :
    realLE x u := hu.2 x hxA

omit [V ⊧ₘ* 𝗭𝗙] in
lemma sUnion_mem_reals_of_exists_mem_of_isUpperBound {A u : V}
    (hA : ∃ x : V, x ∈ A) (hu : IsUpperBound A u) :
    ⋃ˢ A ∈ (reals : V) := by
  rw [mem_reals_iff (V := V)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_sUnion_iff.mp hp with ⟨x, hxA, hpx⟩
    exact subset_rationals_of_mem_reals (V := V)
      (hu.realLE hxA).1 p hpx
  · rcases hA with ⟨x, hxA⟩
    rcases exists_mem_of_mem_reals (V := V) (hu.realLE hxA).1 with ⟨p, hp⟩
    exact ⟨p, mem_sUnion_iff.mpr ⟨x, hxA, hp⟩⟩
  · rcases exists_not_mem_of_mem_reals (V := V) hu.mem_reals with ⟨q, hqRat, hqNot⟩
    refine ⟨q, hqRat, ?_⟩
    intro hq
    rcases mem_sUnion_iff.mp hq with ⟨x, hxA, hqx⟩
    exact hqNot ((hu.realLE hxA).2.2 q hqx)
  · intro p hp q hqRat hqp
    rcases mem_sUnion_iff.mp hp with ⟨x, hxA, hpx⟩
    exact mem_sUnion_iff.mpr ⟨x, hxA,
      (mem_reals_iff (V := V)).1 (hu.realLE hxA).1 |>.lower hpx hqRat hqp⟩
  · intro p hp
    rcases mem_sUnion_iff.mp hp with ⟨x, hxA, hpx⟩
    rcases (mem_reals_iff (V := V)).1 (hu.realLE hxA).1 |>.noMax hpx with ⟨q, hqx, hpq⟩
    exact ⟨q, mem_sUnion_iff.mpr ⟨x, hxA, hqx⟩, hpq⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma realLE_sUnion_of_mem {A u x : V}
    (hA : ∃ y : V, y ∈ A) (hu : IsUpperBound A u) (hxA : x ∈ A) :
    realLE x (⋃ˢ A) := by
  refine ⟨(hu.realLE hxA).1,
    sUnion_mem_reals_of_exists_mem_of_isUpperBound (V := V) hA hu,
    subset_sUnion_of_mem hxA⟩

omit [V ⊧ₘ* 𝗭𝗙] in
lemma sUnion_realLE_of_isUpperBound {A u : V}
    (hA : ∃ x : V, x ∈ A) (hu : IsUpperBound A u) :
    realLE (⋃ˢ A) u := by
  refine ⟨sUnion_mem_reals_of_exists_mem_of_isUpperBound (V := V) hA hu,
    hu.mem_reals, ?_⟩
  intro p hp
  rcases mem_sUnion_iff.mp hp with ⟨x, hxA, hpx⟩
  exact (hu.realLE hxA).2.2 p hpx

omit [V ⊧ₘ* 𝗭𝗙] in
lemma sUnion_isLeastUpperBound_of_exists_mem_of_boundedAbove {A : V}
    (hA : ∃ x : V, x ∈ A) (hBound : IsBoundedAbove A) :
    IsLeastUpperBound A (⋃ˢ A) := by
  rcases hBound with ⟨u, hu⟩
  refine ⟨?_, ?_⟩
  · refine ⟨sUnion_mem_reals_of_exists_mem_of_isUpperBound (V := V) hA hu, ?_⟩
    intro x hxA
    exact realLE_sUnion_of_mem (V := V) hA hu hxA
  · intro y hy
    exact sUnion_realLE_of_isUpperBound (V := V) hA hy

omit [V ⊧ₘ* 𝗭𝗙] in
lemma exists_isLeastUpperBound_of_exists_mem_of_boundedAbove {A : V}
    (hA : ∃ x : V, x ∈ A) (hBound : IsBoundedAbove A) :
    ∃ s : V, IsLeastUpperBound A s := by
  exact ⟨⋃ˢ A, sUnion_isLeastUpperBound_of_exists_mem_of_boundedAbove (V := V) hA hBound⟩

end LO.FirstOrder.SetTheory
