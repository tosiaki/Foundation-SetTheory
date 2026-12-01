module

public import Foundation.FirstOrder.SetTheory.BooleanOpenDense
public import Foundation.FirstOrder.SetTheory.BooleanCompletionExistence
public import Foundation.FirstOrder.SetTheory.BooleanIsomorphismCompleteness

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Separative Posets and Complete Boolean Algebra Embeddings via Regular Cuts

We formalize in pure `Z` (choice-free):
1. **Dense subsets of Boolean algebras are separative** (`IsDenseBooleanSubset.exists_incompatible_below`,
   `IsDenseBooleanSubset.isSeparativePartialOrderOn`): if `D` is a dense subset of a Boolean
   algebra `B` (`z ∉ D` and every nonzero `b ∈ B` lies above some `d ∈ D`), then whenever
   `p, q ∈ D` satisfy `p ≰_B q`, there exists `r ∈ D` with `r ≤_B p` having no common nonzero
   lower bound with `q` in `B` (and hence no common lower bound with `q` in `D`).
2. **Separativity characterizes regularity of principal cuts**
   (`IsPartialOrderOn.principalCut_regular_iff_separative`): for a partial order `(P, R)`, every
   principal downward cut `principalCut P R q = {x ∈ P ; ⟨x, q⟩ₖ ∈ R}` is regular iff `(P, R)` is
   separative.
3. **Boolean completion of any nonempty separative poset as a literal dense subset**
   (`IsSeparativePartialOrderOn.exists_regularCut_embedding`,
   `IsSeparativePartialOrderOn.exists_completeBooleanAlgebra_dense_superset`):
   - First, `p ↦ principalCut P R p` densely order-embeds `(P, R)` into the complete Boolean
     algebra `regularCuts P R`.
   - Second, transporting `regularCuts P R` along the choice-free bijection
     `Q ≃ P ∪ ((Q \ range f) ×ˢ {P})` (using Foundation `⟨U, P⟩ₖ ∉ P` for disjointness) yields a
     complete Boolean algebra `(B, J, M, C, z, o)` such that literally `P ⊆ B`,
     `booleanOrder B M C z ∩ (P ×ˢ P) = R`, and `IsDenseBooleanSubset P B M C z`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-! ### Separative Partial Orders -/

/-- The separativity condition on an internal order `(P, R)`: whenever `p ≰ q`, there is `r ≤ p`
incompatible with `q` (having no common lower bound with `q` in `P`). -/
def IsSeparativeOrderOn (R P : V) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∉ R →
    ∃ r ∈ P, ⟨r, p⟩ₖ ∈ R ∧ ¬ ∃ s ∈ P, ⟨s, r⟩ₖ ∈ R ∧ ⟨s, q⟩ₖ ∈ R

instance IsSeparativeOrderOn.definable : ℒₛₑₜ-relation[V] IsSeparativeOrderOn := by
  unfold IsSeparativeOrderOn
  definability

/-- A separative partially ordered set `(P, R)`. -/
def IsSeparativePartialOrderOn (R P : V) : Prop :=
  IsPartialOrderOn R P ∧ IsSeparativeOrderOn R P

instance IsSeparativePartialOrderOn.definable : ℒₛₑₜ-relation[V] IsSeparativePartialOrderOn := by
  unfold IsSeparativePartialOrderOn
  definability

/-! ### Part 1: Dense Subsets of a Boolean Algebra Are Separative -/

/-- If `D` is a dense subset of a Boolean algebra `B` and `p, q ∈ D` satisfy `p ≰_B q`, then there
is `r ∈ D` with `r ≤_B p` that shares no common nonzero lower bound with `q` in `B`. -/
theorem IsDenseBooleanSubset.exists_incompatible_below
    {B j m c z o D p q : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsDenseBooleanSubset D B m c z)
    (hp : p ∈ D) (hq : q ∈ D) (hNotLE : ⟨p, q⟩ₖ ∉ booleanOrder B m c z) :
    ∃ r ∈ D, ⟨r, p⟩ₖ ∈ booleanOrder B m c z ∧
      ¬ ∃ w ∈ B, w ≠ z ∧ ⟨w, r⟩ₖ ∈ booleanOrder B m c z ∧ ⟨w, q⟩ₖ ∈ booleanOrder B m c z := by
  have hpB : p ∈ B := hD.1 p hp
  have hqB : q ∈ B := hD.1 q hq
  have hDiffNe : booleanDifference m c p q ≠ z :=
    fun hZero ↦ hNotLE (mem_booleanOrder.mpr ⟨hpB, hqB, hZero⟩)
  obtain ⟨r, hrD, hrDiff⟩ := hD.2.2 (booleanDifference m c p q) (hB.difference_mem hpB hqB) hDiffNe
  have hrB : r ∈ B := hD.1 r hrD
  have hrp : ⟨r, p⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hrB (hB.difference_mem hpB hqB) hpB hrDiff
      (hB.meet_le_left hpB (hB.compl_mem hqB))
  have hrcq : ⟨r, c ‘ q⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hrB (hB.difference_mem hpB hqB) (hB.compl_mem hqB) hrDiff
      (hB.meet_le_right hpB (hB.compl_mem hqB))
  refine ⟨r, hrD, hrp, ?_⟩
  rintro ⟨w, hwB, hwNe, hwr, hwq⟩
  have hwcq : ⟨w, c ‘ q⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hwB hrB (hB.compl_mem hqB) hwr hrcq
  exact hwNe (hB.eq_zero_of_below_complements hwB hqB hwq hwcq)

/-- Every dense subset `D` of a Boolean algebra `B`, equipped with the restricted Boolean order
`booleanOrder B m c z ∩ (D ×ˢ D)`, is a separative partial order. -/
theorem IsDenseBooleanSubset.isSeparativePartialOrderOn
    {B j m c z o D : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsDenseBooleanSubset D B m c z) :
    IsSeparativePartialOrderOn (booleanOrder B m c z ∩ (D ×ˢ D)) D := by
  have hPO : IsPartialOrderOn (booleanOrder B m c z ∩ (D ×ˢ D)) D := by
    refine ⟨fun p hp ↦ (mem_inter_iff.mp hp).2, ?_, ?_, ?_⟩
    · intro x hx
      exact mem_inter_iff.mpr ⟨hB.order_refl (hD.1 x hx), kpair_mem_iff.mpr ⟨hx, hx⟩⟩
    · intro x hx y hy hxy hyx
      exact hB.order_antisymm (hD.1 x hx) (hD.1 y hy)
        (mem_inter_iff.mp hxy).1 (mem_inter_iff.mp hyx).1
    · intro x hx y hy t ht hxy hyt
      exact mem_inter_iff.mpr
        ⟨hB.order_trans (hD.1 x hx) (hD.1 y hy) (hD.1 t ht)
          (mem_inter_iff.mp hxy).1 (mem_inter_iff.mp hyt).1,
         kpair_mem_iff.mpr ⟨hx, ht⟩⟩
  refine ⟨hPO, ?_⟩
  intro p hp q hq hNotLE
  have hNotLEB : ⟨p, q⟩ₖ ∉ booleanOrder B m c z :=
    fun h ↦ hNotLE (mem_inter_iff.mpr ⟨h, kpair_mem_iff.mpr ⟨hp, hq⟩⟩)
  obtain ⟨r, hrD, hrp, hIncomp⟩ := hD.exists_incompatible_below hB hp hq hNotLEB
  refine ⟨r, hrD, mem_inter_iff.mpr ⟨hrp, kpair_mem_iff.mpr ⟨hrD, hp⟩⟩, ?_⟩
  rintro ⟨s, hsD, hsr, hsq⟩
  have hsNe : s ≠ z := fun hEq ↦ hD.2.1 (hEq ▸ hsD)
  exact hIncomp ⟨s, hD.1 s hsD, hsNe, (mem_inter_iff.mp hsr).1, (mem_inter_iff.mp hsq).1⟩

/-! ### Part 2: Regularity of Principal Cuts for Separative Partial Orders -/

theorem IsPartialOrderOn.toCutPreorderOn {R P : V} (h : IsPartialOrderOn R P) :
    IsCutPreorderOn P R :=
  ⟨h.2.1, h.2.2.2⟩

theorem IsPartialOrderOn.principalCut_isDownwardCut {R P q : V}
    (h : IsPartialOrderOn R P) (hq : q ∈ P) :
    IsDownwardCut P R (principalCut P R q) := by
  refine ⟨sep_subset, ?_⟩
  intro x hx y hy hyx
  obtain ⟨hxP, hxq⟩ := mem_principalCut.mp hx
  exact mem_principalCut.mpr ⟨hy, h.2.2.2 y hy x hxP q hq hyx hxq⟩

/-- In a partially ordered set `(P, R)`, every principal cut `principalCut P R q` is regular if and
only if `(P, R)` is separative. -/
theorem IsPartialOrderOn.principalCut_regular_iff_separative {R P : V}
    (h : IsPartialOrderOn R P) :
    (∀ q ∈ P, IsRegularCut P R (principalCut P R q)) ↔ IsSeparativeOrderOn R P := by
  have hPre := h.toCutPreorderOn
  constructor
  · intro hReg p hp q hq hNotLE
    have hpNotCut : p ∉ principalCut P R q :=
      fun hpC ↦ hNotLE (mem_principalCut.mp hpC).2
    obtain ⟨r, hrP, hrp, hrNeg⟩ :=
      (hPre.regular_iff_witness (h.principalCut_isDownwardCut hq)).mp (hReg q hq) p hp hpNotCut
    refine ⟨r, hrP, hrp, ?_⟩
    rintro ⟨s, hsP, hsr, hsq⟩
    exact (mem_cutNeg.mp hrNeg).2 s hsP hsr (mem_principalCut.mpr ⟨hsP, hsq⟩)
  · intro hSep q hq
    apply (hPre.regular_iff_witness (h.principalCut_isDownwardCut hq)).mpr
    intro p hp hpNotCut
    have hNotLE : ⟨p, q⟩ₖ ∉ R := fun hLE ↦ hpNotCut (mem_principalCut.mpr ⟨hp, hLE⟩)
    obtain ⟨r, hrP, hrp, hIncomp⟩ := hSep p hp q hq hNotLE
    refine ⟨r, hrP, hrp, mem_cutNeg.mpr ⟨hrP, ?_⟩⟩
    intro s hsP hsr hsqCut
    exact hIncomp ⟨s, hsP, hsr, (mem_principalCut.mp hsqCut).2⟩

theorem IsSeparativePartialOrderOn.principalCut_regular {R P q : V}
    (h : IsSeparativePartialOrderOn R P) (hq : q ∈ P) :
    IsRegularCut P R (principalCut P R q) :=
  (h.1.principalCut_regular_iff_separative.mpr h.2) q hq

theorem IsPartialOrderOn.principalCut_subset_iff {R P p q : V}
    (h : IsPartialOrderOn R P) (hp : p ∈ P) (hq : q ∈ P) :
    principalCut P R p ⊆ principalCut P R q ↔ ⟨p, q⟩ₖ ∈ R := by
  constructor
  · intro hSub
    exact (mem_principalCut.mp (hSub p (mem_principalCut.mpr ⟨hp, h.2.1 p hp⟩))).2
  · intro hpq x hx
    obtain ⟨hxP, hxp⟩ := mem_principalCut.mp hx
    exact mem_principalCut.mpr ⟨hxP, h.2.2.2 x hxP p hp q hq hxp hpq⟩

theorem IsPartialOrderOn.principalCut_injective {R P p q : V}
    (h : IsPartialOrderOn R P) (hp : p ∈ P) (hq : q ∈ P)
    (hEq : principalCut P R p = principalCut P R q) : p = q :=
  h.2.2.1 p hp q hq
    ((h.principalCut_subset_iff hp hq).mp (hEq ▸ subset_refl _))
    ((h.principalCut_subset_iff hq hp).mp (hEq.symm ▸ subset_refl _))

theorem IsPartialOrderOn.principalCut_ne_empty {R P p : V}
    (h : IsPartialOrderOn R P) (hp : p ∈ P) : principalCut P R p ≠ ∅ :=
  ne_empty_iff_isNonempty.mpr ⟨p, mem_principalCut.mpr ⟨hp, h.2.1 p hp⟩⟩

/-- Every nonempty separative partial order `(P, R)` embeds densely and order-isomorphically into
the complete Boolean algebra `regularCuts P R` via `p ↦ principalCut P R p`. -/
theorem IsSeparativePartialOrderOn.exists_regularCut_embedding
    {R P : V} (h : IsSeparativePartialOrderOn R P) (hNe : IsNonempty P) :
    let Q := regularCuts P R
    ∃ J M C f : V,
      IsCompleteBooleanAlgebraOn Q J M C ∅ P ∧
      f ∈ Q ^ P ∧ Injective f ∧
      (∀ p ∈ P, f ‘ p = principalCut P R p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨f ‘ p, f ‘ q⟩ₖ ∈ booleanOrder Q M C ∅) ∧
      IsDenseBooleanSubset (range f) Q M C ∅ := by
  let Q := regularCuts P R
  have hPre := h.1.toCutPreorderOn
  obtain ⟨J, M, C, hBA, _hJv, hMv, _hCv⟩ := hPre.regularCuts_algebra hNe
  have hComp := hPre.regularCuts_complete hBA hMv
  have hPr : ∀ p ∈ P, principalCut P R p ∈ Q :=
    fun p hp ↦ mem_regularCuts.mpr (h.principalCut_regular hp)
  obtain ⟨f, hf, hfg⟩ :=
    graph_exists_mem_function_of_definableFunction P Q (principalCut P R) (by definability) hPr
  have hfv : ∀ p ∈ P, f ‘ p = principalCut P R p :=
    fun p hp ↦ value_eq_of_kpair_mem hf ((hfg p hp _).mpr rfl)
  have hInj : Injective f := by
    intro p q U hpU hqU
    have hp := (mem_of_mem_functions hf hpU).1
    have hq := (mem_of_mem_functions hf hqU).1
    apply h.1.principalCut_injective hp hq
    rw [← hfv p hp, ← hfv q hq]
    exact (value_eq_of_kpair_mem hf hpU).trans (value_eq_of_kpair_mem hf hqU).symm
  have hOrd : ∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨f ‘ p, f ‘ q⟩ₖ ∈ booleanOrder Q M C ∅ := by
    intro p hp q hq
    rw [hfv p hp, hfv q hq, regularCut_order_iff hBA hMv (hPr p hp) (hPr q hq)]
    exact (h.1.principalCut_subset_iff hp hq).symm
  have hDense : IsDenseBooleanSubset (range f) Q M C ∅ := by
    refine ⟨range_subset_of_mem_function hf, ?_, ?_⟩
    · intro hEmpty
      obtain ⟨p, hpP, hpEq⟩ := function_range_preimage hf hEmpty
      exact h.1.principalCut_ne_empty hpP ((hfv p hpP).symm.trans hpEq)
    · intro U hUQ hUNe
      obtain ⟨p, hpU⟩ := ne_empty_iff_isNonempty.mp hUNe
      have hUReg := mem_regularCuts.mp hUQ
      have hpP : p ∈ P := hUReg.1.1 p hpU
      have hSub : principalCut P R p ⊆ U :=
        fun x hx ↦ hUReg.1.2 p hpU x (mem_principalCut.mp hx).1 (mem_principalCut.mp hx).2
      refine ⟨f ‘ p, value_mem_range hf hpP, ?_⟩
      rw [hfv p hpP]
      exact (regularCut_order_iff hBA hMv (hPr p hpP) hUQ).mpr hSub
  exact ⟨J, M, C, f, hComp, hf, hInj, hfv, hOrd, hDense⟩

/-! ### Part 3: Transporting a Complete Boolean Algebra to Make `P` a Literal Dense Subset -/

/-- By Foundation, no Kuratowski pair `⟨U, P⟩ₖ` can belong to `P`. -/
theorem kpair_right_not_mem (U P : V) : (⟨U, P⟩ₖ : V) ∉ P := by
  intro hMem
  let S : V := SetTheory.insert P (SetTheory.doubleton (SetTheory.doubleton U P) (⟨U, P⟩ₖ : V))
  have hP_S : P ∈ S := mem_insert.mpr (Or.inl rfl)
  have hDbl_S : SetTheory.doubleton U P ∈ S :=
    mem_insert.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inl rfl)))
  have hPair_S : (⟨U, P⟩ₖ : V) ∈ S :=
    mem_insert.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inr rfl)))
  letI : IsNonempty S := ⟨P, hP_S⟩
  obtain ⟨y, hyS, hMin⟩ := foundation S
  rcases mem_insert.mp hyS with hEq | hyDbl
  · exact hMin (⟨U, P⟩ₖ : V) hPair_S (hEq.symm ▸ hMem)
  · rcases mem_doubleton_iff.mp hyDbl with hEq | hEq
    · exact hMin P hP_S (hEq.symm ▸ mem_doubleton_iff.mpr (Or.inr rfl))
    · exact hMin (SetTheory.doubleton U P) hDbl_S
        (hEq.symm ▸ (by simp [SetTheory.kpair, pair_eq_doubleton]))

/-- Transporting a complete Boolean algebra `(Q, J, M, C, Z, O)` along an internal bijection
`π : Q ≃ B` produces an isomorphic complete Boolean algebra `(B, J', M', C', π ‘ Z, π ‘ O)`. -/
theorem IsCompleteBooleanAlgebraOn.transport_along_bijection
    {Q J M C Z O B π : V}
    (hQ : IsCompleteBooleanAlgebraOn Q J M C Z O)
    (hπ : Bijective π Q B) :
    ∃ J' M' C' : V,
      IsCompleteBooleanAlgebraOn B J' M' C' (π ‘ Z) (π ‘ O) ∧
      IsBooleanIsomorphism π Q B J M C Z O J' M' C' (π ‘ Z) (π ‘ O) := by
  let πInv : V := inverse π
  have hπInv : Bijective πInv B Q := hπ.symm
  have hInvLeft : ∀ u ∈ Q, πInv ‘ (π ‘ u) = u := by
    intro u hu
    obtain ⟨b, _, hub⟩ := exists_of_mem_function hπ.mem_function u hu
    have hVal : π ‘ u = b := value_eq_of_kpair_mem hπ.mem_function hub
    rw [hVal]
    exact value_eq_of_kpair_mem hπInv.mem_function (kpair_mem_inverse_iff.mpr hub)
  have hInvRight : ∀ x ∈ B, π ‘ (πInv ‘ x) = x := by
    intro x hx
    obtain ⟨u, _, hxu⟩ := exists_of_mem_function hπInv.mem_function x hx
    have hVal : πInv ‘ x = u := value_eq_of_kpair_mem hπInv.mem_function hxu
    rw [hVal]
    exact value_eq_of_kpair_mem hπ.mem_function (kpair_mem_inverse_iff.mp hxu)
  have hπMem : ∀ u ∈ Q, π ‘ u ∈ B :=
    fun u hu ↦ range_subset_of_mem_function hπ.mem_function _ (value_mem_range hπ.mem_function hu)
  have hπInvMem : ∀ x ∈ B, πInv ‘ x ∈ Q :=
    fun x hx ↦ range_subset_of_mem_function hπInv.mem_function _
      (value_mem_range hπInv.mem_function hx)
  obtain ⟨J', hJ'Fun, hJ'Val⟩ := exists_binaryOperation_on B
    (fun x y ↦ π ‘ (J ‘ ⟨πInv ‘ x, πInv ‘ y⟩ₖ)) (by definability)
    (fun x hx y hy ↦ hπMem _ (hQ.1.join_mem (hπInvMem x hx) (hπInvMem y hy)))
  obtain ⟨M', hM'Fun, hM'Val⟩ := exists_binaryOperation_on B
    (fun x y ↦ π ‘ (M ‘ ⟨πInv ‘ x, πInv ‘ y⟩ₖ)) (by definability)
    (fun x hx y hy ↦ hπMem _ (hQ.1.meet_mem (hπInvMem x hx) (hπInvMem y hy)))
  obtain ⟨C', hC'Fun, hC'Graph⟩ := graph_exists_mem_function_of_definableFunction B B
    (fun x ↦ π ‘ (C ‘ (πInv ‘ x))) (by definability)
    (fun x hx ↦ hπMem _ (hQ.1.compl_mem (hπInvMem x hx)))
  have hC'Val : ∀ x ∈ B, C' ‘ x = π ‘ (C ‘ (πInv ‘ x)) :=
    fun x hx ↦ value_eq_of_kpair_mem hC'Fun ((hC'Graph x hx _).mpr rfl)
  have hBA' : IsBooleanAlgebraOn B J' M' C' (π ‘ Z) (π ‘ O) := by
    refine ⟨hJ'Fun, hM'Fun, hC'Fun, hπMem Z hQ.1.zero_mem, hπMem O hQ.1.one_mem, ?_, ?_, ?_, ?_⟩
    · intro hEq
      exact hQ.1.zero_ne_one
        (function_injective_value hπ.mem_function hπ.injective hQ.1.zero_mem hQ.1.one_mem hEq)
    · intro x hx y hy
      have hx' := hπInvMem x hx
      have hy' := hπInvMem y hy
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hJ'Val x hx y hy, hJ'Val y hy x hx, hQ.1.join_comm hx' hy']
      · rw [hM'Val x hx y hy, hM'Val y hy x hx, hQ.1.meet_comm hx' hy']
      · rw [hM'Val x hx y hy, hJ'Val x hx _ (hπMem _ (hQ.1.meet_mem hx' hy')),
          hInvLeft _ (hQ.1.meet_mem hx' hy'), hQ.1.join_absorb hx' hy', hInvRight x hx]
      · rw [hJ'Val x hx y hy, hM'Val x hx _ (hπMem _ (hQ.1.join_mem hx' hy')),
          hInvLeft _ (hQ.1.join_mem hx' hy'), hQ.1.meet_absorb hx' hy', hInvRight x hx]
    · intro x hx y hy t ht
      have hx' := hπInvMem x hx
      have hy' := hπInvMem y hy
      have ht' := hπInvMem t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hJ'Val x hx y hy, hJ'Val _ (hπMem _ (hQ.1.join_mem hx' hy')) t ht,
          hInvLeft _ (hQ.1.join_mem hx' hy'), hJ'Val y hy t ht,
          hJ'Val x hx _ (hπMem _ (hQ.1.join_mem hy' ht')),
          hInvLeft _ (hQ.1.join_mem hy' ht'), hQ.1.join_assoc hx' hy' ht']
      · rw [hM'Val x hx y hy, hM'Val _ (hπMem _ (hQ.1.meet_mem hx' hy')) t ht,
          hInvLeft _ (hQ.1.meet_mem hx' hy'), hM'Val y hy t ht,
          hM'Val x hx _ (hπMem _ (hQ.1.meet_mem hy' ht')),
          hInvLeft _ (hQ.1.meet_mem hy' ht'), hQ.1.meet_assoc hx' hy' ht']
      · rw [hM'Val y hy t ht, hJ'Val x hx _ (hπMem _ (hQ.1.meet_mem hy' ht')),
          hInvLeft _ (hQ.1.meet_mem hy' ht'), hJ'Val x hx y hy, hJ'Val x hx t ht,
          hM'Val _ (hπMem _ (hQ.1.join_mem hx' hy')) _ (hπMem _ (hQ.1.join_mem hx' ht')),
          hInvLeft _ (hQ.1.join_mem hx' hy'), hInvLeft _ (hQ.1.join_mem hx' ht'),
          hQ.1.join_distrib hx' hy' ht']
      · rw [hJ'Val y hy t ht, hM'Val x hx _ (hπMem _ (hQ.1.join_mem hy' ht')),
          hInvLeft _ (hQ.1.join_mem hy' ht'), hM'Val x hx y hy, hM'Val x hx t ht,
          hJ'Val _ (hπMem _ (hQ.1.meet_mem hx' hy')) _ (hπMem _ (hQ.1.meet_mem hx' ht')),
          hInvLeft _ (hQ.1.meet_mem hx' hy'), hInvLeft _ (hQ.1.meet_mem hx' ht'),
          hQ.1.meet_distrib hx' hy' ht']
    · intro x hx
      have hx' := hπInvMem x hx
      have hcx' := hQ.1.compl_mem hx'
      refine ⟨?_, ?_⟩
      · rw [hC'Val x hx, hJ'Val x hx _ (hπMem _ hcx'), hInvLeft _ hcx', hQ.1.join_compl hx']
      · rw [hC'Val x hx, hM'Val x hx _ (hπMem _ hcx'), hInvLeft _ hcx', hQ.1.meet_compl hx']
  have hIso : IsBooleanIsomorphism π Q B J M C Z O J' M' C' (π ‘ Z) (π ‘ O) := by
    refine ⟨⟨⟨hπ.mem_function, rfl, rfl, ?_, ?_, ?_⟩, hπ.injective⟩, hπ.range_eq⟩
    · intro u hu w hw
      rw [hJ'Val _ (hπMem u hu) _ (hπMem w hw), hInvLeft u hu, hInvLeft w hw]
    · intro u hu w hw
      rw [hM'Val _ (hπMem u hu) _ (hπMem w hw), hInvLeft u hu, hInvLeft w hw]
    · intro u hu
      rw [hC'Val _ (hπMem u hu), hInvLeft u hu]
  exact ⟨J', M', C', hIso.complete_of_source hQ hBA', hIso⟩

/-- **Main Theorem (Boolean Completion of a Separative Poset as a Literal Dense Superset):**
For every nonempty separative partially ordered set `(P, R)`, there exists a complete Boolean
algebra `(B, J, M, C, z, o)` such that:
1. `P ⊆ B` literally,
2. the Boolean order on `B` restricts to `R` on `P` (`∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨p, q⟩ₖ ∈ booleanOrder B M C z`,
   equivalently `booleanOrder B M C z ∩ (P ×ˢ P) = R`), and
3. `P` is a dense subset of `(B, J, M, C, z, o)` (`IsDenseBooleanSubset P B M C z`). -/
theorem IsSeparativePartialOrderOn.exists_completeBooleanAlgebra_dense_superset
    {R P : V} (h : IsSeparativePartialOrderOn R P) (hNe : IsNonempty P) :
    ∃ B J M C z o : V,
      IsCompleteBooleanAlgebraOn B J M C z o ∧
      P ⊆ B ∧
      (∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨p, q⟩ₖ ∈ booleanOrder B M C z) ∧
      booleanOrder B M C z ∩ (P ×ˢ P) = R ∧
      IsDenseBooleanSubset P B M C z := by
  let Q := regularCuts P R
  obtain ⟨JQ, MQ, CQ, f, hQComp, hfFun, hfInj, hfv, hfOrd, hDenseRan⟩ :=
    h.exists_regularCut_embedding hNe
  let A : V := range f
  let B : V := P ∪ ((Q \ A) ×ˢ ({P} : V))
  have hPSubB : P ⊆ B := subset_union_left _ _
  have hfInvFun : inverse f ∈ P ^ A :=
    (Bijective.symm ⟨mem_function_range_of_mem_function hfFun, hfInj, rfl⟩).mem_function
  let π : V := {q ∈ Q ×ˢ B ;
    (kpair.π₁ q ∈ A ∧ kpair.π₂ q = (inverse f) ‘ (kpair.π₁ q)) ∨
    (kpair.π₁ q ∉ A ∧ kpair.π₂ q = ⟨kpair.π₁ q, P⟩ₖ)}
  have hKpairπ (U b : V) : ⟨U, b⟩ₖ ∈ π ↔
      U ∈ Q ∧ b ∈ B ∧
      ((U ∈ A ∧ b = (inverse f) ‘ U) ∨ (U ∉ A ∧ b = ⟨U, P⟩ₖ)) := by
    simp only [π, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hπFun : π ∈ B ^ Q := by
    apply mem_function.intro sep_subset
    intro U hUQ
    by_cases hUA : U ∈ A
    · have hInvMem : (inverse f) ‘ U ∈ P :=
        range_subset_of_mem_function hfInvFun _ (value_mem_range hfInvFun hUA)
      refine ExistsUnique.intro ((inverse f) ‘ U) ?_ ?_
      · exact (hKpairπ U _).mpr ⟨hUQ, hPSubB _ hInvMem, Or.inl ⟨hUA, rfl⟩⟩
      · intro b hb
        rcases ((hKpairπ U b).mp hb).2.2 with ⟨_, hEq⟩ | ⟨hNot, _⟩
        · exact hEq
        · exact (hNot hUA).elim
    · have hFresh : (⟨U, P⟩ₖ : V) ∈ B :=
        mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr
          ⟨mem_sdiff_iff.mpr ⟨hUQ, hUA⟩, mem_singleton_iff.mpr rfl⟩))
      refine ExistsUnique.intro (⟨U, P⟩ₖ : V) ?_ ?_
      · exact (hKpairπ U _).mpr ⟨hUQ, hFresh, Or.inr ⟨hUA, rfl⟩⟩
      · intro b hb
        rcases ((hKpairπ U b).mp hb).2.2 with ⟨hIn, _⟩ | ⟨_, hEq⟩
        · exact (hUA hIn).elim
        · exact hEq
  have hπOnA : ∀ p ∈ P, π ‘ (f ‘ p) = p := by
    intro p hp
    have hfpQ : f ‘ p ∈ Q :=
      range_subset_of_mem_function hfFun _ (value_mem_range hfFun hp)
    have hfpA : f ‘ p ∈ A := value_mem_range hfFun hp
    have hInvVal : (inverse f) ‘ (f ‘ p) = p := by
      obtain ⟨U, _, hpU⟩ := exists_of_mem_function hfFun p hp
      have hEq : f ‘ p = U := value_eq_of_kpair_mem hfFun hpU
      rw [hEq]
      exact value_eq_of_kpair_mem hfInvFun (kpair_mem_inverse_iff.mpr hpU)
    apply value_eq_of_kpair_mem hπFun
    exact (hKpairπ (f ‘ p) p).mpr ⟨hfpQ, hPSubB p hp, Or.inl ⟨hfpA, hInvVal.symm⟩⟩
  have hπOffA : ∀ U ∈ Q, U ∉ A → π ‘ U = ⟨U, P⟩ₖ := by
    intro U hUQ hUA
    have hFresh : (⟨U, P⟩ₖ : V) ∈ B :=
      mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr
        ⟨mem_sdiff_iff.mpr ⟨hUQ, hUA⟩, mem_singleton_iff.mpr rfl⟩))
    apply value_eq_of_kpair_mem hπFun
    exact (hKpairπ U _).mpr ⟨hUQ, hFresh, Or.inr ⟨hUA, rfl⟩⟩
  have hπInj : Injective π := by
    intro U₁ U₂ b h₁ h₂
    have h₁' := (hKpairπ U₁ b).mp h₁
    have h₂' := (hKpairπ U₂ b).mp h₂
    rcases h₁'.2.2 with ⟨hU₁A, rfl⟩ | ⟨hU₁Not, rfl⟩
    · have hbP : (inverse f) ‘ U₁ ∈ P :=
        range_subset_of_mem_function hfInvFun _ (value_mem_range hfInvFun hU₁A)
      rcases h₂'.2.2 with ⟨hU₂A, hEq⟩ | ⟨_, hEq⟩
      · obtain ⟨p₁, hp₁, hp₁Eq⟩ := function_range_preimage hfFun hU₁A
        obtain ⟨p₂, hp₂, hp₂Eq⟩ := function_range_preimage hfFun hU₂A
        have h1 : (inverse f) ‘ U₁ = p₁ := by
          rw [← hp₁Eq]
          obtain ⟨W, _, hW⟩ := exists_of_mem_function hfFun p₁ hp₁
          rw [value_eq_of_kpair_mem hfFun hW]
          exact value_eq_of_kpair_mem hfInvFun (kpair_mem_inverse_iff.mpr hW)
        have h2 : (inverse f) ‘ U₂ = p₂ := by
          rw [← hp₂Eq]
          obtain ⟨W, _, hW⟩ := exists_of_mem_function hfFun p₂ hp₂
          rw [value_eq_of_kpair_mem hfFun hW]
          exact value_eq_of_kpair_mem hfInvFun (kpair_mem_inverse_iff.mpr hW)
        have hpEq : p₁ = p₂ := h1.symm.trans (hEq.trans h2)
        rw [← hp₁Eq, ← hp₂Eq, hpEq]
      · exact (kpair_right_not_mem U₂ P (hEq ▸ hbP)).elim
    · rcases h₂'.2.2 with ⟨hU₂A, hEq⟩ | ⟨_, hEq⟩
      · have hbP : (inverse f) ‘ U₂ ∈ P :=
          range_subset_of_mem_function hfInvFun _ (value_mem_range hfInvFun hU₂A)
        exact (kpair_right_not_mem U₁ P (hEq.symm ▸ hbP)).elim
      · exact (kpair_inj hEq).1
  have hπRange : range π = B := by
    apply subset_antisymm (range_subset_of_mem_function hπFun)
    intro b hb
    rcases mem_union_iff.mp hb with hbP | hbFresh
    · have hfpQ : f ‘ b ∈ Q :=
        range_subset_of_mem_function hfFun _ (value_mem_range hfFun hbP)
      rw [← hπOnA b hbP]
      exact value_mem_range hπFun hfpQ
    · obtain ⟨U, hU, x, hx, rfl⟩ := mem_prod_iff.mp hbFresh
      rw [mem_singleton_iff.mp hx]
      obtain ⟨hUQ, hUA⟩ := mem_sdiff_iff.mp hU
      rw [← hπOffA U hUQ hUA]
      exact value_mem_range hπFun hUQ
  have hπBij : Bijective π Q B := ⟨hπFun, hπInj, hπRange⟩
  obtain ⟨J, M, C, hBComp, hIso⟩ := hQComp.transport_along_bijection hπBij
  let z : V := π ‘ (∅ : V)
  let o : V := π ‘ P
  have hOrderIso : ∀ U ∈ Q, ∀ W ∈ Q,
      ⟨U, W⟩ₖ ∈ booleanOrder Q MQ CQ ∅ ↔ ⟨π ‘ U, π ‘ W⟩ₖ ∈ booleanOrder B M C z :=
    fun U hU W hW ↦ (hIso.1.1.order_iff_of_injective hQComp.1 hBComp.1 hIso.1.2 hU hW).symm
  have hOrdP : ∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨p, q⟩ₖ ∈ booleanOrder B M C z := by
    intro p hp q hq
    have hfpQ : f ‘ p ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hp)
    have hfqQ : f ‘ q ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hq)
    rw [hfOrd p hp q hq, hOrderIso (f ‘ p) hfpQ (f ‘ q) hfqQ, hπOnA p hp, hπOnA q hq]
  have hRestrictEq : booleanOrder B M C z ∩ (P ×ˢ P) = R := by
    apply mem_ext
    intro t
    constructor
    · intro ht
      obtain ⟨htOrd, htProd⟩ := mem_inter_iff.mp ht
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod_iff.mp htProd
      exact (hOrdP p hp q hq).mpr htOrd
    · intro htR
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod_iff.mp (h.1.1 t htR)
      exact mem_inter_iff.mpr ⟨(hOrdP p hp q hq).mp htR, kpair_mem_iff.mpr ⟨hp, hq⟩⟩
  have hDenseP : IsDenseBooleanSubset P B M C z := by
    refine ⟨hPSubB, ?_, ?_⟩
    · intro hzP
      have hfpQ : f ‘ z ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hzP)
      have hEq : f ‘ z = (∅ : V) :=
        function_injective_value hπFun hπInj hfpQ hQComp.1.zero_mem (hπOnA z hzP)
      exact hDenseRan.2.1 (hEq ▸ value_mem_range hfFun hzP)
    · intro b hbB hbNe
      obtain ⟨U, hUQ, hUb⟩ := function_range_preimage hπFun (hπRange.symm ▸ hbB)
      have hUNe : U ≠ (∅ : V) := fun hEmpty ↦ hbNe (hUb.symm.trans (hEmpty ▸ rfl))
      obtain ⟨W, hWA, hWU⟩ := hDenseRan.2.2 U hUQ hUNe
      obtain ⟨p, hpP, hfpW⟩ := function_range_preimage hfFun hWA
      have hfpQ : f ‘ p ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hpP)
      refine ⟨p, hpP, ?_⟩
      rw [← hπOnA p hpP, ← hUb]
      exact (hOrderIso (f ‘ p) hfpQ U hUQ).mp (hfpW ▸ hWU)
  exact ⟨B, J, M, C, z, o, hBComp, hPSubB, hOrdP, hRestrictEq, hDenseP⟩

end LO.FirstOrder.SetTheory
