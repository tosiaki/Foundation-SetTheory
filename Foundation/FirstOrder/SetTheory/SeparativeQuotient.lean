module

public import Foundation.FirstOrder.SetTheory.SeparativePosetCompletion

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Separative Quotient and Boolean Completions of Arbitrary Partial Orders

We formalize in pure `Z` (choice-free):
1. **Separative quotient of a partial order `(P, R)`**:
   - Compatibility `IsCompatibleIn P R p q` (`∃ s ∈ P, ⟨s, p⟩ₖ ∈ R ∧ ⟨s, q⟩ₖ ∈ R`),
   - Separative preorder `SeparativeLE P R p q` (`∀ r ∈ P, ⟨r, p⟩ₖ ∈ R → IsCompatibleIn P R r q`),
   - Separative equivalence `SeparativeEquiv P R p q` (having the same set of compatible elements,
     proved equivalent to `SeparativeLE P R p q ∧ SeparativeLE P R q p`),
   - Quotient partial order `(separativeQuotient P R, separativeQuotientOrder P R)`, proved to be
     well-defined on equivalence classes, a partial order
     (`IsPartialOrderOn.separativeQuotient_isPartialOrder`), compatibility-preserving
     (`IsPartialOrderOn.separativeQuotient_compatible_iff`), and separative
     (`IsPartialOrderOn.separativeQuotient_isSeparative`).
2. **Existence of Boolean completions for arbitrary nonempty partial orders**
   (`IsPartialOrderOn.exists_posetBooleanCompletion`): composing the quotient map with
   `IsSeparativePartialOrderOn.exists_completeBooleanAlgebra_dense_superset` yields a complete
   Boolean algebra `(B, J, M, C, z, o)` and a map `e : P → B \ {z}` that preserves the order,
   characterizes compatibility via `M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ≠ z`, and has dense range in `B`.
3. **Uniqueness up to Boolean isomorphism** (`IsPosetBooleanCompletion.existsUnique_isomorphism`,
   `IsPosetBooleanCompletion.exists_isomorphism`): any two complete Boolean algebras with such a
   map from `(P, R)` are canonically isomorphic via a unique commuting Boolean isomorphism
   `Φ : B₁ ≃ B₂` (`Φ ‘ (e₁ ‘ p) = e₂ ‘ p`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-! ### Compatibility, Separative Preorder, and Separative Equivalence -/

/-- Two elements `p, q` are compatible in `(P, R)` if they share a common lower bound in `P`. -/
def IsCompatibleIn (P R p q : V) : Prop :=
  ∃ s ∈ P, ⟨s, p⟩ₖ ∈ R ∧ ⟨s, q⟩ₖ ∈ R

instance IsCompatibleIn.definable : ℒₛₑₜ-relation₄[V] IsCompatibleIn := by
  unfold IsCompatibleIn
  definability

/-- The separative preorder on `(P, R)`: every element `r ≤ p` in `P` is compatible with `q`. -/
def SeparativeLE (P R p q : V) : Prop :=
  p ∈ P ∧ q ∈ P ∧ ∀ r ∈ P, ⟨r, p⟩ₖ ∈ R → IsCompatibleIn P R r q

instance SeparativeLE.definable : ℒₛₑₜ-relation₄[V] SeparativeLE := by
  unfold SeparativeLE
  definability

/-- The separative equivalence relation on `(P, R)`: `p` and `q` have the same compatible
elements in `P`. -/
def SeparativeEquiv (P R p q : V) : Prop :=
  p ∈ P ∧ q ∈ P ∧ ∀ t ∈ P, IsCompatibleIn P R t p ↔ IsCompatibleIn P R t q

instance SeparativeEquiv.definable : ℒₛₑₜ-relation₄[V] SeparativeEquiv := by
  unfold SeparativeEquiv
  definability

/-- The equivalence class `[p]` of `p` under `SeparativeEquiv P R`. -/
noncomputable def separativeClass (P R p : V) : V :=
  {x ∈ P ; SeparativeEquiv P R p x}

@[simp] theorem mem_separativeClass {P R p x : V} :
    x ∈ separativeClass P R p ↔ x ∈ P ∧ SeparativeEquiv P R p x := mem_sep_iff

instance separativeClass.definable : ℒₛₑₜ-function₃[V] separativeClass := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C P R p : V ↦ ∀ x, x ∈ C ↔ x ∈ P ∧ SeparativeEquiv P R p x) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = separativeClass (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_separativeClass]

/-- The set `P / ~` of separative equivalence classes. -/
noncomputable def separativeQuotient (P R : V) : V :=
  {C ∈ ℘ P ; ∃ p ∈ P, C = separativeClass P R p}

@[simp] theorem mem_separativeQuotient {P R C : V} :
    C ∈ separativeQuotient P R ↔ ∃ p ∈ P, C = separativeClass P R p := by
  simp only [separativeQuotient, mem_sep_iff, mem_power_iff]
  constructor
  · exact And.right
  · rintro ⟨p, hp, rfl⟩
    exact ⟨sep_subset, p, hp, rfl⟩

instance separativeQuotient.definable : ℒₛₑₜ-function₂[V] separativeQuotient := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Q P R : V ↦ ∀ C, C ∈ Q ↔ ∃ p ∈ P, C = separativeClass P R p) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = separativeQuotient (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_separativeQuotient]

/-- The induced relation on separative equivalence classes: `[p] ≤* [q]` iff `SeparativeLE P R p q`. -/
noncomputable def separativeQuotientOrder (P R : V) : V :=
  {w ∈ separativeQuotient P R ×ˢ separativeQuotient P R ;
    ∃ p ∈ P, ∃ q ∈ P, w = ⟨separativeClass P R p, separativeClass P R q⟩ₖ ∧ SeparativeLE P R p q}

instance separativeQuotientOrder.definable : ℒₛₑₜ-function₂[V] separativeQuotientOrder := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S P R : V ↦ ∀ w, w ∈ S ↔
      w ∈ separativeQuotient P R ×ˢ separativeQuotient P R ∧
      ∃ p ∈ P, ∃ q ∈ P, w = ⟨separativeClass P R p, separativeClass P R q⟩ₖ ∧
        SeparativeLE P R p q) := by definability
  apply hd.of_iff
  intro v
  change v 0 = separativeQuotientOrder (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, separativeQuotientOrder, mem_sep_iff]

theorem compatible_symm {P R p q : V} (hc : IsCompatibleIn P R p q) : IsCompatibleIn P R q p := by
  obtain ⟨s, hs, hsp, hsq⟩ := hc
  exact ⟨s, hs, hsq, hsp⟩

theorem separativeEquiv_refl {P R p : V} (hp : p ∈ P) : SeparativeEquiv P R p p :=
  ⟨hp, hp, fun _ _ ↦ Iff.rfl⟩

theorem separativeEquiv_symm {P R p q : V} (heq : SeparativeEquiv P R p q) :
    SeparativeEquiv P R q p :=
  ⟨heq.2.1, heq.1, fun t ht ↦ (heq.2.2 t ht).symm⟩

theorem separativeEquiv_trans {P R p q w : V}
    (hpq : SeparativeEquiv P R p q) (hqw : SeparativeEquiv P R q w) :
    SeparativeEquiv P R p w :=
  ⟨hpq.1, hqw.2.1, fun t ht ↦ (hpq.2.2 t ht).trans (hqw.2.2 t ht)⟩

theorem mem_separativeClass_self {P R p : V} (hp : p ∈ P) : p ∈ separativeClass P R p :=
  mem_separativeClass.mpr ⟨hp, separativeEquiv_refl hp⟩

theorem separativeClass_mem_quotient {P R p : V} (hp : p ∈ P) :
    separativeClass P R p ∈ separativeQuotient P R :=
  mem_separativeQuotient.mpr ⟨p, hp, rfl⟩

theorem separativeClass_eq_iff {P R p q : V} (hq : q ∈ P) :
    separativeClass P R p = separativeClass P R q ↔ SeparativeEquiv P R p q := by
  constructor
  · intro hEq
    have hqMem : q ∈ separativeClass P R p := hEq ▸ mem_separativeClass_self hq
    exact (mem_separativeClass.mp hqMem).2
  · intro heq
    apply mem_ext
    intro x
    simp only [mem_separativeClass]
    exact and_congr_right fun _ ↦
      ⟨fun hpx ↦ separativeEquiv_trans (separativeEquiv_symm heq) hpx,
       fun hqx ↦ separativeEquiv_trans heq hqx⟩

namespace IsPartialOrderOn
variable {R P : V} (h : IsPartialOrderOn R P)
include h

theorem compatible_self {p : V} (hp : p ∈ P) : IsCompatibleIn P R p p :=
  ⟨p, hp, h.2.1 p hp, h.2.1 p hp⟩

theorem separativeLE_of_mem_order {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : ⟨p, q⟩ₖ ∈ R) :
    SeparativeLE P R p q :=
  ⟨hp, hq, fun r hr hrp ↦ ⟨r, hr, h.2.1 r hr, h.2.2.2 r hr p hp q hq hrp hpq⟩⟩

theorem separativeLE_refl {p : V} (hp : p ∈ P) : SeparativeLE P R p p :=
  h.separativeLE_of_mem_order hp hp (h.2.1 p hp)

theorem separativeLE_trans {p q w : V}
    (hpq : SeparativeLE P R p q) (hqw : SeparativeLE P R q w) :
    SeparativeLE P R p w := by
  refine ⟨hpq.1, hqw.2.1, fun r hr hrp ↦ ?_⟩
  obtain ⟨s, hs, hsr, hsq⟩ := hpq.2.2 r hr hrp
  obtain ⟨u, hu, hus, huw⟩ := hqw.2.2 s hs hsq
  exact ⟨u, hu, h.2.2.2 u hu s hs r hr hus hsr, huw⟩

/-- Two elements have the same compatible elements if and only if they are mutually below each
other in the separative preorder `SeparativeLE`. -/
theorem separativeEquiv_iff_separativeLE_and {p q : V} :
    SeparativeEquiv P R p q ↔ SeparativeLE P R p q ∧ SeparativeLE P R q p := by
  constructor
  · intro heq
    refine ⟨⟨heq.1, heq.2.1, fun r hr hrp ↦ ?_⟩, ⟨heq.2.1, heq.1, fun r hr hrq ↦ ?_⟩⟩
    · exact (heq.2.2 r hr).mp ⟨r, hr, h.2.1 r hr, hrp⟩
    · exact (heq.2.2 r hr).mpr ⟨r, hr, h.2.1 r hr, hrq⟩
  · rintro ⟨hpq, hqp⟩
    refine ⟨hpq.1, hpq.2.1, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨r, hr, hrt, hrp⟩
      obtain ⟨s, hs, hsr, hsq⟩ := hpq.2.2 r hr hrp
      exact ⟨s, hs, h.2.2.2 s hs r hr t ht hsr hrt, hsq⟩
    · rintro ⟨r, hr, hrt, hrq⟩
      obtain ⟨s, hs, hsr, hsp⟩ := hqp.2.2 r hr hrq
      exact ⟨s, hs, h.2.2.2 s hs r hr t ht hsr hrt, hsp⟩

/-- `SeparativeLE` respects `SeparativeEquiv`, so `separativeQuotientOrder` is well-defined on
equivalence classes. -/
theorem kpair_mem_separativeQuotientOrder {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    ⟨separativeClass P R p, separativeClass P R q⟩ₖ ∈ separativeQuotientOrder P R ↔
      SeparativeLE P R p q := by
  simp only [separativeQuotientOrder, mem_sep_iff, kpair_mem_iff, kpair_iff]
  constructor
  · rintro ⟨_, p', hp', q', hq', ⟨hEqP, hEqQ⟩, hLE⟩
    have hpEquiv : SeparativeEquiv P R p p' := (separativeClass_eq_iff hp').mp hEqP
    have hqEquiv : SeparativeEquiv P R q' q := (separativeClass_eq_iff hq).mp hEqQ.symm
    exact h.separativeLE_trans
      ((h.separativeEquiv_iff_separativeLE_and.mp hpEquiv).1)
      (h.separativeLE_trans hLE (h.separativeEquiv_iff_separativeLE_and.mp hqEquiv).1)
  · intro hLE
    exact ⟨⟨separativeClass_mem_quotient hp, separativeClass_mem_quotient hq⟩,
      p, hp, q, hq, ⟨rfl, rfl⟩, hLE⟩

/-- The separative quotient `(separativeQuotient P R, separativeQuotientOrder P R)` is a partial
order. -/
theorem separativeQuotient_isPartialOrder :
    IsPartialOrderOn (separativeQuotientOrder P R) (separativeQuotient P R) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
    exact (h.kpair_mem_separativeQuotientOrder hp hp).mpr (h.separativeLE_refl hp)
  · intro C hC D hD hCD hDC
    obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
    obtain ⟨q, hq, rfl⟩ := mem_separativeQuotient.mp hD
    exact (separativeClass_eq_iff hq).mpr
      (h.separativeEquiv_iff_separativeLE_and.mpr
        ⟨(h.kpair_mem_separativeQuotientOrder hp hq).mp hCD,
         (h.kpair_mem_separativeQuotientOrder hq hp).mp hDC⟩)
  · intro C hC D hD E hE hCD hDE
    obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
    obtain ⟨q, hq, rfl⟩ := mem_separativeQuotient.mp hD
    obtain ⟨w, hw, rfl⟩ := mem_separativeQuotient.mp hE
    exact (h.kpair_mem_separativeQuotientOrder hp hw).mpr
      (h.separativeLE_trans
        ((h.kpair_mem_separativeQuotientOrder hp hq).mp hCD)
        ((h.kpair_mem_separativeQuotientOrder hq hw).mp hDE))

/-- Compatibility in the separative quotient coincides with compatibility in `(P, R)`. -/
theorem separativeQuotient_compatible_iff {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    IsCompatibleIn (separativeQuotient P R) (separativeQuotientOrder P R)
      (separativeClass P R p) (separativeClass P R q) ↔ IsCompatibleIn P R p q := by
  constructor
  · rintro ⟨S, hSQ, hSp, hSq⟩
    obtain ⟨s, hs, rfl⟩ := mem_separativeQuotient.mp hSQ
    have hsp : SeparativeLE P R s p := (h.kpair_mem_separativeQuotientOrder hs hp).mp hSp
    have hsq : SeparativeLE P R s q := (h.kpair_mem_separativeQuotientOrder hs hq).mp hSq
    obtain ⟨u, hu, hus, hup⟩ := hsp.2.2 s hs (h.2.1 s hs)
    obtain ⟨v, hv, hvu, hvq⟩ := hsq.2.2 u hu hus
    exact ⟨v, hv, h.2.2.2 v hv u hu p hp hvu hup, hvq⟩
  · rintro ⟨s, hs, hsp, hsq⟩
    exact ⟨separativeClass P R s, separativeClass_mem_quotient hs,
      (h.kpair_mem_separativeQuotientOrder hs hp).mpr (h.separativeLE_of_mem_order hs hp hsp),
      (h.kpair_mem_separativeQuotientOrder hs hq).mpr (h.separativeLE_of_mem_order hs hq hsq)⟩

/-- The separative quotient `(separativeQuotient P R, separativeQuotientOrder P R)` is a
separative partial order. -/
theorem separativeQuotient_isSeparative :
    IsSeparativePartialOrderOn (separativeQuotientOrder P R) (separativeQuotient P R) := by
  refine ⟨h.separativeQuotient_isPartialOrder, ?_⟩
  intro C hC D hD hNotLE
  obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
  obtain ⟨q, hq, rfl⟩ := mem_separativeQuotient.mp hD
  have hNotSep : ¬ SeparativeLE P R p q :=
    fun hLE ↦ hNotLE ((h.kpair_mem_separativeQuotientOrder hp hq).mpr hLE)
  have hWitness : ∃ r ∈ P, ⟨r, p⟩ₖ ∈ R ∧ ¬ IsCompatibleIn P R r q := by
    by_contra hAll
    apply hNotSep
    refine ⟨hp, hq, fun r hr hrp ↦ ?_⟩
    by_contra hNotComp
    exact hAll ⟨r, hr, hrp, hNotComp⟩
  obtain ⟨r, hr, hrp, hNotComp⟩ := hWitness
  refine ⟨separativeClass P R r, separativeClass_mem_quotient hr,
    (h.kpair_mem_separativeQuotientOrder hr hp).mpr (h.separativeLE_of_mem_order hr hp hrp), ?_⟩
  intro hCompQ
  exact hNotComp ((h.separativeQuotient_compatible_iff hr hq).mp hCompQ)

end IsPartialOrderOn

/-! ### Boolean Completions of Arbitrary Partial Orders: Existence -/

/-- A complete Boolean algebra `(B, J, M, C, z, o)` together with a map `e : P → B \ {z}` that
preserves `R`, characterizes compatibility in `(P, R)` by nonzero meet in `B`, and has dense
image in `B`. -/
def IsPosetBooleanCompletion (e P R B J M C z o : V) : Prop :=
  IsCompleteBooleanAlgebraOn B J M C z o ∧
    e ∈ (booleanPositive B z) ^ P ∧
    (∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R → ⟨e ‘ p, e ‘ q⟩ₖ ∈ booleanOrder B M C z) ∧
    (∀ p ∈ P, ∀ q ∈ P, IsCompatibleIn P R p q ↔ M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ≠ z) ∧
    IsDenseBooleanSubset (range e) B M C z

/-- **Existence of Boolean completions for arbitrary nonempty partial orders**: every nonempty
partial order `(P, R)` admits a complete Boolean algebra `(B, J, M, C, z, o)` and a dense
order-preserving, compatibility-characterizing map `e : P → B \ {z}`. -/
theorem IsPartialOrderOn.exists_posetBooleanCompletion
    {R P : V} (h : IsPartialOrderOn R P) (hNe : IsNonempty P) :
    ∃ B J M C z o e : V, IsPosetBooleanCompletion e P R B J M C z o := by
  have hSep := h.separativeQuotient_isSeparative
  have hQNe : IsNonempty (separativeQuotient P R) := by
    obtain ⟨p₀, hp₀⟩ := hNe
    exact ⟨separativeClass P R p₀, separativeClass_mem_quotient hp₀⟩
  obtain ⟨B, J, M, C, z, o, hBComp, hQSubB, hOrdQ, _, hDenseQ⟩ :=
    hSep.exists_completeBooleanAlgebra_dense_superset hQNe
  have hMapMem : ∀ p ∈ P, separativeClass P R p ∈ booleanPositive B z := by
    intro p hp
    have hpQ : separativeClass P R p ∈ separativeQuotient P R := separativeClass_mem_quotient hp
    exact mem_booleanPositive.mpr ⟨hQSubB _ hpQ, fun hEq ↦ hDenseQ.2.1 (hEq ▸ hpQ)⟩
  obtain ⟨e, heFun, heGraph⟩ := graph_exists_mem_function_of_definableFunction
    P (booleanPositive B z) (separativeClass P R) (by definability) hMapMem
  have heVal : ∀ p ∈ P, e ‘ p = separativeClass P R p :=
    fun p hp ↦ value_eq_of_kpair_mem heFun ((heGraph p hp _).mpr rfl)
  have heRan : range e = separativeQuotient P R := by
    apply mem_ext
    intro U
    rw [mem_separativeQuotient]
    constructor
    · intro hU
      obtain ⟨p, hpP, hpEq⟩ := function_range_preimage heFun hU
      exact ⟨p, hpP, hpEq.symm.trans (heVal p hpP)⟩
    · rintro ⟨p, hpP, rfl⟩
      rw [← heVal p hpP]
      exact value_mem_range heFun hpP
  refine ⟨B, J, M, C, z, o, e, hBComp, heFun, ?_, ?_, heRan.symm ▸ hDenseQ⟩
  · intro p hp q hq hpq
    rw [heVal p hp, heVal q hq]
    exact (hOrdQ _ (separativeClass_mem_quotient hp) _ (separativeClass_mem_quotient hq)).mp
      ((h.kpair_mem_separativeQuotientOrder hp hq).mpr (h.separativeLE_of_mem_order hp hq hpq))
  · intro p hp q hq
    rw [heVal p hp, heVal q hq]
    have hpQ : separativeClass P R p ∈ separativeQuotient P R := separativeClass_mem_quotient hp
    have hqQ : separativeClass P R q ∈ separativeQuotient P R := separativeClass_mem_quotient hq
    have hpB := hQSubB _ hpQ
    have hqB := hQSubB _ hqQ
    constructor
    · rintro ⟨s, hs, hsp, hsq⟩
      have hsQ : separativeClass P R s ∈ separativeQuotient P R := separativeClass_mem_quotient hs
      have hsB := hQSubB _ hsQ
      have hspB : ⟨separativeClass P R s, separativeClass P R p⟩ₖ ∈ booleanOrder B M C z :=
        (hOrdQ _ hsQ _ hpQ).mp
          ((h.kpair_mem_separativeQuotientOrder hs hp).mpr (h.separativeLE_of_mem_order hs hp hsp))
      have hsqB : ⟨separativeClass P R s, separativeClass P R q⟩ₖ ∈ booleanOrder B M C z :=
        (hOrdQ _ hsQ _ hqQ).mp
          ((h.kpair_mem_separativeQuotientOrder hs hq).mpr (h.separativeLE_of_mem_order hs hq hsq))
      have hsMeet : ⟨separativeClass P R s, M ‘ ⟨separativeClass P R p, separativeClass P R q⟩ₖ⟩ₖ ∈
          booleanOrder B M C z := hBComp.1.le_meet hpB hqB hsB hspB hsqB
      intro hMeetZero
      rw [hMeetZero] at hsMeet
      exact hDenseQ.2.1
        ((hBComp.1.order_antisymm hsB hBComp.1.zero_mem hsMeet (hBComp.1.zero_le hsB)) ▸ hsQ)
    · intro hMeetNe
      obtain ⟨S, hSQ, hSMeet⟩ := hDenseQ.2.2 _ (hBComp.1.meet_mem hpB hqB) hMeetNe
      have hSB := hQSubB _ hSQ
      have hSpB : ⟨S, separativeClass P R p⟩ₖ ∈ booleanOrder B M C z :=
        hBComp.1.order_trans hSB (hBComp.1.meet_mem hpB hqB) hpB hSMeet
          (hBComp.1.meet_le_left hpB hqB)
      have hSqB : ⟨S, separativeClass P R q⟩ₖ ∈ booleanOrder B M C z :=
        hBComp.1.order_trans hSB (hBComp.1.meet_mem hpB hqB) hqB hSMeet
          (hBComp.1.meet_le_right hpB hqB)
      exact (h.separativeQuotient_compatible_iff hp hq).mp
        ⟨S, hSQ, (hOrdQ _ hSQ _ hpQ).mpr hSpB, (hOrdQ _ hSQ _ hqQ).mpr hSqB⟩

/-! ### Boolean Completions of Arbitrary Partial Orders: Uniqueness up to Isomorphism -/

/-- Order on a Boolean algebra is completely detected by any dense subset `D`. -/
theorem IsDenseBooleanSubset.order_iff
    {B j m c z o D x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsDenseBooleanSubset D B m c z)
    (hx : x ∈ B) (hy : y ∈ B) :
    ⟨x, y⟩ₖ ∈ booleanOrder B m c z ↔
      ∀ d ∈ D, ⟨d, x⟩ₖ ∈ booleanOrder B m c z → ⟨d, y⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro hxy d hd hdx
    exact hB.order_trans (hD.1 d hd) hx hy hdx hxy
  · intro hTest
    by_contra hNot
    have hDiffNe : booleanDifference m c x y ≠ z :=
      fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hx, hy, hZero⟩)
    obtain ⟨d, hdD, hdDiff⟩ := hD.2.2 (booleanDifference m c x y) (hB.difference_mem hx hy) hDiffNe
    have hdB := hD.1 d hdD
    have hdx : ⟨d, x⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.difference_mem hx hy) hx hdDiff (hB.meet_le_left hx (hB.compl_mem hy))
    have hdc : ⟨d, c ‘ y⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.difference_mem hx hy) (hB.compl_mem hy) hdDiff
        (hB.meet_le_right hx (hB.compl_mem hy))
    have hdy : ⟨d, y⟩ₖ ∈ booleanOrder B m c z := hTest d hdD hdx
    exact hD.2.1 ((hB.eq_zero_of_below_complements hdB hy hdy hdc) ▸ hdD)

namespace IsPosetBooleanCompletion
variable {e P R B J M C z o : V}

theorem mem_carrier (hc : IsPosetBooleanCompletion e P R B J M C z o) {p : V} (hp : p ∈ P) :
    e ‘ p ∈ B :=
  (mem_booleanPositive.mp (range_subset_of_mem_function hc.2.1 _ (value_mem_range hc.2.1 hp))).1

theorem ne_zero (hc : IsPosetBooleanCompletion e P R B J M C z o) {p : V} (hp : p ∈ P) :
    e ‘ p ≠ z :=
  (mem_booleanPositive.mp (range_subset_of_mem_function hc.2.1 _ (value_mem_range hc.2.1 hp))).2

theorem mem_function_carrier (hc : IsPosetBooleanCompletion e P R B J M C z o) : e ∈ B ^ P :=
  mem_function_of_mem_function_of_subset hc.2.1 (fun _ ha ↦ (mem_booleanPositive.mp ha).1)

/-- In any Boolean completion of a partial order `(P, R)`, the induced Boolean order on `e ‘ p`
and `e ‘ q` coincides with the separative preorder `SeparativeLE P R p q`. -/
theorem order_iff_separativeLE (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o) {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    ⟨e ‘ p, e ‘ q⟩ₖ ∈ booleanOrder B M C z ↔ SeparativeLE P R p q := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  have hqB := hc.mem_carrier hq
  constructor
  · intro hpqB
    refine ⟨hp, hq, fun r hr hrp ↦ ?_⟩
    have hrB := hc.mem_carrier hr
    have hrqB : ⟨e ‘ r, e ‘ q⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hrB hpB hqB (hc.2.2.1 r hr p hp hrp) hpqB
    have hMeet : M ‘ ⟨e ‘ r, e ‘ q⟩ₖ = e ‘ r := (hB.order_iff_meet_eq hrB hqB).mp hrqB
    exact (hc.2.2.2.1 r hr q hq).mpr (hMeet.symm ▸ hc.ne_zero hr)
  · intro hSep
    by_contra hNot
    have hDiffNe : booleanDifference M C (e ‘ p) (e ‘ q) ≠ z :=
      fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hpB, hqB, hZero⟩)
    obtain ⟨d, hdRan, hdDiff⟩ := hc.2.2.2.2.2.2 _ (hB.difference_mem hpB hqB) hDiffNe
    obtain ⟨r, hrP, hre⟩ := function_range_preimage hc.2.1 hdRan
    have hrB := hc.mem_carrier hrP
    have hrDiff : ⟨e ‘ r, booleanDifference M C (e ‘ p) (e ‘ q)⟩ₖ ∈ booleanOrder B M C z :=
      hre.symm ▸ hdDiff
    have hrpB : ⟨e ‘ r, e ‘ p⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hrB (hB.difference_mem hpB hqB) hpB hrDiff
        (hB.meet_le_left hpB (hB.compl_mem hqB))
    have hrcqB : ⟨e ‘ r, C ‘ (e ‘ q)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hrB (hB.difference_mem hpB hqB) (hB.compl_mem hqB) hrDiff
        (hB.meet_le_right hpB (hB.compl_mem hqB))
    have hrpMeet : M ‘ ⟨e ‘ r, e ‘ p⟩ₖ ≠ z := by
      rw [(hB.order_iff_meet_eq hrB hpB).mp hrpB]
      exact hc.ne_zero hrP
    obtain ⟨r', hr'P, hr'r, hr'p⟩ := (hc.2.2.2.1 r hrP p hp).mpr hrpMeet
    obtain ⟨s, hsP, hsr', hsq⟩ := hSep.2.2 r' hr'P hr'p
    have hsr : ⟨s, r⟩ₖ ∈ R := hPO.2.2.2 s hsP r' hr'P r hrP hsr' hr'r
    have hsB := hc.mem_carrier hsP
    have hscqB : ⟨e ‘ s, C ‘ (e ‘ q)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hsB hrB (hB.compl_mem hqB) (hc.2.2.1 s hsP r hrP hsr) hrcqB
    have hsqB : ⟨e ‘ s, e ‘ q⟩ₖ ∈ booleanOrder B M C z := hc.2.2.1 s hsP q hq hsq
    exact hc.ne_zero hsP (hB.eq_zero_of_below_complements hsB hqB hsqB hscqB)

/-- The downward cut in `P` whose `e`-images lie below `b` with respect to an order relation `O`. -/
noncomputable def posetCutBelow (e P O b : V) : V :=
  {p ∈ P ; ⟨e ‘ p, b⟩ₖ ∈ O}

@[simp] theorem mem_posetCutBelow {e P O b p : V} :
    p ∈ posetCutBelow e P O b ↔ p ∈ P ∧ ⟨e ‘ p, b⟩ₖ ∈ O := by
  simp [posetCutBelow]

private def posetCutUpperBound (B₂ e₁ e₂ P O₁ O₂ b d : V) : Prop :=
  d ∈ B₂ ∧ ∀ p ∈ P, ∀ a : V, ⟨e₁ ‘ p, b⟩ₖ ∈ O₁ → ⟨p, a⟩ₖ ∈ e₂ → ⟨a, d⟩ₖ ∈ O₂

private instance posetCutUpperBound.definable (B₂ e₁ e₂ P O₁ O₂ : V) :
    ℒₛₑₜ-relation[V] (posetCutUpperBound B₂ e₁ e₂ P O₁ O₂) := by
  unfold posetCutUpperBound
  definability

private def posetCutJoin (B₂ e₁ e₂ P O₁ O₂ b c : V) : Prop :=
  posetCutUpperBound B₂ e₁ e₂ P O₁ O₂ b c ∧
    ∀ d : V, posetCutUpperBound B₂ e₁ e₂ P O₁ O₂ b d → ⟨c, d⟩ₖ ∈ O₂

private instance posetCutJoin.definable (B₂ e₁ e₂ P O₁ O₂ : V) :
    ℒₛₑₜ-relation[V] (posetCutJoin B₂ e₁ e₂ P O₁ O₂) := by
  unfold posetCutJoin
  definability

private theorem isBooleanJoin_image_posetCutBelow_definable
    (B₂ M₂ C₂ z₂ e₁ e₂ P O₁ O₂ : V) (hO₂ : O₂ = booleanOrder B₂ M₂ C₂ z₂) :
    ℒₛₑₜ-predicate[V] (fun w : V ↦
      IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (posetCutBelow e₁ P O₁ (kpair.π₁ w))) (kpair.π₂ w)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun w : V ↦
      posetCutJoin B₂ e₁ e₂ P O₁ O₂ (kpair.π₁ w) (kpair.π₂ w)) := by definability
  apply hd.of_iff
  intro v
  have hUB (d : V) :
      BooleanUpperBound B₂ M₂ C₂ z₂ (e₂ “ (posetCutBelow e₁ P O₁ (kpair.π₁ v))) d ↔
      posetCutUpperBound B₂ e₁ e₂ P O₁ O₂ (kpair.π₁ v) d := by
    simp only [BooleanUpperBound, posetCutUpperBound, ← hO₂]
    apply and_congr_right
    intro _
    constructor
    · intro h p hp a hO₁ hpa
      exact h a (mem_image_iff.mpr ⟨p, mem_posetCutBelow.mpr ⟨hp, hO₁⟩, hpa⟩)
    · intro h a ha
      obtain ⟨p, hpCut, hpa⟩ := mem_image_iff.mp ha
      obtain ⟨hp, hO₁⟩ := mem_posetCutBelow.mp hpCut
      exact h p hp a hO₁ hpa
  simp only [IsBooleanJoin, posetCutJoin, hUB, ← hO₂]

/-- Every element `b ∈ B` is the Boolean join of `{e ‘ p | p ∈ P ∧ e ‘ p ≤_B b}`. -/
theorem join_below (hc : IsPosetBooleanCompletion e P R B J M C z o) {b : V} (hb : b ∈ B) :
    IsBooleanJoin B M C z (e “ (posetCutBelow e P (booleanOrder B M C z) b)) b := by
  have hB := hc.1.1
  have heB := hc.mem_function_carrier
  refine ⟨⟨hb, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := mem_image_iff.mp hx
    have hVal : e ‘ p = x := value_eq_of_kpair_mem heB hpx
    exact hVal ▸ (mem_posetCutBelow.mp hp).2
  · intro d hd
    apply (hc.2.2.2.2.order_iff hB hb hd.1).mpr
    intro x hxRan hxb
    obtain ⟨p, hpP, hpx⟩ := function_range_preimage heB hxRan
    have hMemImg : x ∈ e “ (posetCutBelow e P (booleanOrder B M C z) b) := by
      obtain ⟨y, _, hpy⟩ := exists_of_mem_function heB p hpP
      have hyx : y = x := (value_eq_of_kpair_mem heB hpy).symm.trans hpx
      exact mem_image_iff.mpr ⟨p, mem_posetCutBelow.mpr ⟨hpP, hpx.symm ▸ hxb⟩, hyx ▸ hpy⟩
    exact hd.2 x hMemImg

/-- **Uniqueness of Boolean completions of a partial order**: any two complete Boolean algebras
`(B₁, e₁)` and `(B₂, e₂)` completing `(P, R)` admit a unique Boolean isomorphism `Φ : B₁ ≃ B₂`
commuting with `e₁` and `e₂` (`∀ p ∈ P, Φ ‘ (e₁ ‘ p) = e₂ ‘ p`). -/
theorem existsUnique_isomorphism
    {e₁ e₂ B₁ J₁ M₁ C₁ z₁ o₁ B₂ J₂ M₂ C₂ z₂ o₂ : V}
    (hPO : IsPartialOrderOn R P)
    (h₁ : IsPosetBooleanCompletion e₁ P R B₁ J₁ M₁ C₁ z₁ o₁)
    (h₂ : IsPosetBooleanCompletion e₂ P R B₂ J₂ M₂ C₂ z₂ o₂) :
    ∃! Φ : V,
      IsBooleanIsomorphism Φ B₁ B₂ J₁ M₁ C₁ z₁ o₁ J₂ M₂ C₂ z₂ o₂ ∧
      ∀ p ∈ P, Φ ‘ (e₁ ‘ p) = e₂ ‘ p := by
  have hB₁ := h₁.1.1
  have hB₂ := h₂.1.1
  have he₁B := h₁.mem_function_carrier
  have he₂B := h₂.mem_function_carrier
  -- Helper: order and compatibility coincide on `P` between `B₁` and `B₂`.
  have hOrd12 (p q : V) (hp : p ∈ P) (hq : q ∈ P) :
      ⟨e₁ ‘ p, e₁ ‘ q⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔
      ⟨e₂ ‘ p, e₂ ‘ q⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
    (h₁.order_iff_separativeLE hPO hp hq).trans (h₂.order_iff_separativeLE hPO hp hq).symm
  have hDisj12 (p q : V) (hp : p ∈ P) (hq : q ∈ P) :
      M₁ ‘ ⟨e₁ ‘ p, e₁ ‘ q⟩ₖ = z₁ ↔ M₂ ‘ ⟨e₂ ‘ p, e₂ ‘ q⟩ₖ = z₂ :=
    not_iff_not.mp ((h₁.2.2.2.1 p hp q hq).symm.trans (h₂.2.2.2.1 p hp q hq))
  -- Construct the canonical map `Φ : B₁ → B₂` via `Φ(b) = ⋁^{B₂} {e₂ ‘ p | p ∈ P, e₁ ‘ p ≤_{B₁} b}`.
  let cut₁ (b : V) : V := posetCutBelow e₁ P (booleanOrder B₁ M₁ C₁ z₁) b
  have hJoinUnique₂ (H c₁ c₂ : V) (hc₁ : IsBooleanJoin B₂ M₂ C₂ z₂ H c₁)
      (hc₂ : IsBooleanJoin B₂ M₂ C₂ z₂ H c₂) : c₁ = c₂ :=
    hB₂.order_antisymm hc₁.1.1 hc₂.1.1 (hc₁.2 c₂ hc₂.1) (hc₂.2 c₁ hc₁.1)
  have hPhiRelDef : ℒₛₑₜ-predicate[V] (fun w : V ↦
      IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ (kpair.π₁ w))) (kpair.π₂ w)) :=
    isBooleanJoin_image_posetCutBelow_definable
      B₂ M₂ C₂ z₂ e₁ e₂ P (booleanOrder B₁ M₁ C₁ z₁) (booleanOrder B₂ M₂ C₂ z₂) rfl
  let Φ : V := sep (B₁ ×ˢ B₂)
    (fun w ↦ IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ (kpair.π₁ w))) (kpair.π₂ w)) hPhiRelDef
  have hKpairΦ (b c : V) : ⟨b, c⟩ₖ ∈ Φ ↔
      b ∈ B₁ ∧ c ∈ B₂ ∧ IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ b)) c := by
    simp only [Φ, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hΦFun : Φ ∈ B₂ ^ B₁ := by
    apply mem_function.intro sep_subset
    intro b hb
    have hImgSub : e₂ “ (cut₁ b) ⊆ B₂ := image_subset_of_mem_function he₂B
    obtain ⟨c, hcJoin⟩ := (h₂.1.2 (e₂ “ (cut₁ b)) hImgSub).1
    refine ExistsUnique.intro c ((hKpairΦ b c).mpr ⟨hb, hcJoin.1.1, hcJoin⟩) ?_
    intro c' hc'
    exact hJoinUnique₂ (e₂ “ (cut₁ b)) c' c ((hKpairΦ b c').mp hc').2.2 hcJoin
  have hΦJoin (b : V) (hb : b ∈ B₁) :
      IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ b)) (Φ ‘ b) := by
    obtain ⟨c, _, hbc⟩ := exists_of_mem_function hΦFun b hb
    have hEq : Φ ‘ b = c := value_eq_of_kpair_mem hΦFun hbc
    exact hEq.symm ▸ ((hKpairΦ b c).mp hbc).2.2
  have hΦMem (b : V) (hb : b ∈ B₁) : Φ ‘ b ∈ B₂ := (hΦJoin b hb).1.1
  -- Key characterization: `e₂ ‘ q ≤_{B₂} Φ ‘ b ↔ e₁ ‘ q ≤_{B₁} b`.
  have hKey (b : V) (hb : b ∈ B₁) (q : V) (hq : q ∈ P) :
      ⟨e₂ ‘ q, Φ ‘ b⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ ↔
      ⟨e₁ ‘ q, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ := by
    constructor
    · intro hqΦ
      by_contra hNot
      have hqB₁ := h₁.mem_carrier hq
      have hDiffNe : booleanDifference M₁ C₁ (e₁ ‘ q) b ≠ z₁ :=
        fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hqB₁, hb, hZero⟩)
      obtain ⟨d, hdRan, hdDiff⟩ := h₁.2.2.2.2.2.2 _ (hB₁.difference_mem hqB₁ hb) hDiffNe
      obtain ⟨r, hrP, hre⟩ := function_range_preimage he₁B hdRan
      have hrB₁ := h₁.mem_carrier hrP
      have hrB₂ := h₂.mem_carrier hrP
      have hrDiff : ⟨e₁ ‘ r, booleanDifference M₁ C₁ (e₁ ‘ q) b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
        hre.symm ▸ hdDiff
      have hrq₁ : ⟨e₁ ‘ r, e₁ ‘ q⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
        hB₁.order_trans hrB₁ (hB₁.difference_mem hqB₁ hb) hqB₁ hrDiff
          (hB₁.meet_le_left hqB₁ (hB₁.compl_mem hb))
      have hrcb₁ : ⟨e₁ ‘ r, C₁ ‘ b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
        hB₁.order_trans hrB₁ (hB₁.difference_mem hqB₁ hb) (hB₁.compl_mem hb) hrDiff
          (hB₁.meet_le_right hqB₁ (hB₁.compl_mem hb))
      have hrΦ : ⟨e₂ ‘ r, Φ ‘ b⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
        hB₂.order_trans hrB₂ (h₂.mem_carrier hq) (hΦMem b hb)
          ((hOrd12 r q hrP hq).mp hrq₁) hqΦ
      have hUB : BooleanUpperBound B₂ M₂ C₂ z₂ (e₂ “ (cut₁ b)) (C₂ ‘ (e₂ ‘ r)) := by
        refine ⟨hB₂.compl_mem hrB₂, ?_⟩
        intro y hy
        obtain ⟨p, hpCut, hpy⟩ := mem_image_iff.mp hy
        obtain ⟨hpP, hpb₁⟩ := mem_posetCutBelow.mp hpCut
        have hVal : e₂ ‘ p = y := value_eq_of_kpair_mem he₂B hpy
        have hpB₁ := h₁.mem_carrier hpP
        have hpB₂ := h₂.mem_carrier hpP
        have hMeet₁ : M₁ ‘ ⟨e₁ ‘ r, e₁ ‘ p⟩ₖ = z₁ := by
          have hm := hB₁.meet_mem hrB₁ hpB₁
          have hm_b : ⟨M₁ ‘ ⟨e₁ ‘ r, e₁ ‘ p⟩ₖ, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
            hB₁.order_trans hm hpB₁ hb (hB₁.meet_le_right hrB₁ hpB₁) hpb₁
          have hm_cb : ⟨M₁ ‘ ⟨e₁ ‘ r, e₁ ‘ p⟩ₖ, C₁ ‘ b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
            hB₁.order_trans hm hrB₁ (hB₁.compl_mem hb) (hB₁.meet_le_left hrB₁ hpB₁) hrcb₁
          exact hB₁.eq_zero_of_below_complements hm hb hm_b hm_cb
        have hMeet₂ : M₂ ‘ ⟨e₂ ‘ p, e₂ ‘ r⟩ₖ = z₂ := by
          rw [hB₂.meet_comm hpB₂ hrB₂]
          exact (hDisj12 r p hrP hpP).mp hMeet₁
        rw [← hVal]
        refine mem_booleanOrder.mpr ⟨hpB₂, hB₂.compl_mem hrB₂, ?_⟩
        unfold booleanDifference
        rw [hB₂.compl_involutive hrB₂]
        exact hMeet₂
      have hΦle : ⟨Φ ‘ b, C₂ ‘ (e₂ ‘ r)⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ := (hΦJoin b hb).2 _ hUB
      have hrleC : ⟨e₂ ‘ r, C₂ ‘ (e₂ ‘ r)⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
        hB₂.order_trans hrB₂ (hΦMem b hb) (hB₂.compl_mem hrB₂) hrΦ hΦle
      exact h₂.ne_zero hrP
        (hB₂.eq_zero_of_below_complements hrB₂ hrB₂ (hB₂.order_refl hrB₂) hrleC)
    · intro hqb
      obtain ⟨y, _, hqy⟩ := exists_of_mem_function he₂B q hq
      have hVal : e₂ ‘ q = y := value_eq_of_kpair_mem he₂B hqy
      have hyImg : e₂ ‘ q ∈ e₂ “ (cut₁ b) :=
        mem_image_iff.mpr ⟨q, mem_posetCutBelow.mpr ⟨hq, hqb⟩, hVal.symm ▸ hqy⟩
      exact (hΦJoin b hb).1.2 _ hyImg
  -- Order isomorphism property of `Φ`.
  have hΦOrder (a : V) (ha : a ∈ B₁) (b : V) (hb : b ∈ B₁) :
      ⟨a, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔ ⟨Φ ‘ a, Φ ‘ b⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ := by
    rw [h₁.2.2.2.2.order_iff hB₁ ha hb, h₂.2.2.2.2.order_iff hB₂ (hΦMem a ha) (hΦMem b hb)]
    constructor
    · intro hAll d hdRan hdΦa
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΦa ⊢
      exact (hKey b hb q hqP).mpr (hAll (e₁ ‘ q) (value_mem_range he₁B hqP)
        ((hKey a ha q hqP).mp hdΦa))
    · intro hAll d hdRan hda
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₁B hdRan
      rw [← hqe] at hda ⊢
      exact (hKey b hb q hqP).mp (hAll (e₂ ‘ q) (value_mem_range he₂B hqP)
        ((hKey a ha q hqP).mpr hda))
  have hΦInj : Injective Φ := by
    intro a b y hay hby
    have ha := (mem_of_mem_functions hΦFun hay).1
    have hb := (mem_of_mem_functions hΦFun hby).1
    have hEq : Φ ‘ a = Φ ‘ b :=
      (value_eq_of_kpair_mem hΦFun hay).trans (value_eq_of_kpair_mem hΦFun hby).symm
    apply hB₁.order_antisymm ha hb
    · exact (hΦOrder a ha b hb).mpr (by rw [hEq]; exact hB₂.order_refl (hΦMem b hb))
    · exact (hΦOrder b hb a ha).mpr (by rw [hEq]; exact hB₂.order_refl (hΦMem b hb))
  -- Surjectivity of `Φ` via the symmetric join in `B₁`.
  have hΦRange : range Φ = B₂ := by
    apply subset_antisymm (range_subset_of_mem_function hΦFun)
    intro c hc
    let cut₂c : V := posetCutBelow e₂ P (booleanOrder B₂ M₂ C₂ z₂) c
    obtain ⟨b, hbJoin⟩ := (h₁.1.2 (e₁ “ cut₂c) (image_subset_of_mem_function he₁B)).1
    have hbB₁ : b ∈ B₁ := hbJoin.1.1
    -- Show `e₁ ‘ q ≤_{B₁} b ↔ e₂ ‘ q ≤_{B₂} c` for all `q ∈ P`, just as in `hKey`.
    have hBack (q : V) (hq : q ∈ P) :
        ⟨e₁ ‘ q, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔
        ⟨e₂ ‘ q, c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ := by
      constructor
      · intro hqb
        by_contra hNot
        have hqB₂ := h₂.mem_carrier hq
        have hDiffNe : booleanDifference M₂ C₂ (e₂ ‘ q) c ≠ z₂ :=
          fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hqB₂, hc, hZero⟩)
        obtain ⟨d, hdRan, hdDiff⟩ := h₂.2.2.2.2.2.2 _ (hB₂.difference_mem hqB₂ hc) hDiffNe
        obtain ⟨r, hrP, hre⟩ := function_range_preimage he₂B hdRan
        have hrB₁ := h₁.mem_carrier hrP
        have hrB₂ := h₂.mem_carrier hrP
        have hrDiff : ⟨e₂ ‘ r, booleanDifference M₂ C₂ (e₂ ‘ q) c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
          hre.symm ▸ hdDiff
        have hrq₂ : ⟨e₂ ‘ r, e₂ ‘ q⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
          hB₂.order_trans hrB₂ (hB₂.difference_mem hqB₂ hc) hqB₂ hrDiff
            (hB₂.meet_le_left hqB₂ (hB₂.compl_mem hc))
        have hrcc₂ : ⟨e₂ ‘ r, C₂ ‘ c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
          hB₂.order_trans hrB₂ (hB₂.difference_mem hqB₂ hc) (hB₂.compl_mem hc) hrDiff
            (hB₂.meet_le_right hqB₂ (hB₂.compl_mem hc))
        have hrb₁ : ⟨e₁ ‘ r, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
          hB₁.order_trans hrB₁ (h₁.mem_carrier hq) hbB₁ ((hOrd12 r q hrP hq).mpr hrq₂) hqb
        have hUB : BooleanUpperBound B₁ M₁ C₁ z₁ (e₁ “ cut₂c) (C₁ ‘ (e₁ ‘ r)) := by
          refine ⟨hB₁.compl_mem hrB₁, ?_⟩
          intro y hy
          obtain ⟨p, hpCut, hpy⟩ := mem_image_iff.mp hy
          obtain ⟨hpP, hpc₂⟩ := mem_posetCutBelow.mp hpCut
          have hVal : e₁ ‘ p = y := value_eq_of_kpair_mem he₁B hpy
          have hpB₁ := h₁.mem_carrier hpP
          have hpB₂ := h₂.mem_carrier hpP
          have hMeet₂ : M₂ ‘ ⟨e₂ ‘ r, e₂ ‘ p⟩ₖ = z₂ := by
            have hm := hB₂.meet_mem hrB₂ hpB₂
            have hm_c : ⟨M₂ ‘ ⟨e₂ ‘ r, e₂ ‘ p⟩ₖ, c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
              hB₂.order_trans hm hpB₂ hc (hB₂.meet_le_right hrB₂ hpB₂) hpc₂
            have hm_cc : ⟨M₂ ‘ ⟨e₂ ‘ r, e₂ ‘ p⟩ₖ, C₂ ‘ c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
              hB₂.order_trans hm hrB₂ (hB₂.compl_mem hc) (hB₂.meet_le_left hrB₂ hpB₂) hrcc₂
            exact hB₂.eq_zero_of_below_complements hm hc hm_c hm_cc
          have hMeet₁ : M₁ ‘ ⟨e₁ ‘ p, e₁ ‘ r⟩ₖ = z₁ := by
            rw [hB₁.meet_comm hpB₁ hrB₁]
            exact (hDisj12 r p hrP hpP).mpr hMeet₂
          rw [← hVal]
          refine mem_booleanOrder.mpr ⟨hpB₁, hB₁.compl_mem hrB₁, ?_⟩
          unfold booleanDifference
          rw [hB₁.compl_involutive hrB₁]
          exact hMeet₁
        have hble : ⟨b, C₁ ‘ (e₁ ‘ r)⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ := hbJoin.2 _ hUB
        have hrleC : ⟨e₁ ‘ r, C₁ ‘ (e₁ ‘ r)⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
          hB₁.order_trans hrB₁ hbB₁ (hB₁.compl_mem hrB₁) hrb₁ hble
        exact h₁.ne_zero hrP
          (hB₁.eq_zero_of_below_complements hrB₁ hrB₁ (hB₁.order_refl hrB₁) hrleC)
      · intro hqc
        obtain ⟨y, _, hqy⟩ := exists_of_mem_function he₁B q hq
        have hVal : e₁ ‘ q = y := value_eq_of_kpair_mem he₁B hqy
        have hyImg : e₁ ‘ q ∈ e₁ “ cut₂c :=
          mem_image_iff.mpr ⟨q, mem_posetCutBelow.mpr ⟨hq, hqc⟩, hVal.symm ▸ hqy⟩
        exact hbJoin.1.2 _ hyImg
    have hΦbEq : Φ ‘ b = c := by
      apply hB₂.order_antisymm (hΦMem b hbB₁) hc
      · apply (h₂.2.2.2.2.order_iff hB₂ (hΦMem b hbB₁) hc).mpr
        intro d hdRan hdΦ
        obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
        rw [← hqe] at hdΦ ⊢
        exact (hBack q hqP).mp ((hKey b hbB₁ q hqP).mp hdΦ)
      · apply (h₂.2.2.2.2.order_iff hB₂ hc (hΦMem b hbB₁)).mpr
        intro d hdRan hdc
        obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
        rw [← hqe] at hdc ⊢
        exact (hKey b hbB₁ q hqP).mpr ((hBack q hqP).mpr hdc)
    rw [← hΦbEq]
    exact value_mem_range hΦFun hbB₁
  have hΦOrderIso : IsOrderIso (booleanOrder B₁ M₁ C₁ z₁) B₁ (booleanOrder B₂ M₂ C₂ z₂) B₂ Φ :=
    ⟨hΦFun, hΦInj, hΦRange, hΦOrder⟩
  have hΦIso : IsBooleanIsomorphism Φ B₁ B₂ J₁ M₁ C₁ z₁ o₁ J₂ M₂ C₂ z₂ o₂ :=
    hΦOrderIso.isBooleanIsomorphism hB₁ hB₂
  have hΦComm : ∀ p ∈ P, Φ ‘ (e₁ ‘ p) = e₂ ‘ p := by
    intro p hp
    have hpB₁ := h₁.mem_carrier hp
    have hpB₂ := h₂.mem_carrier hp
    apply hB₂.order_antisymm (hΦMem _ hpB₁) hpB₂
    · apply (h₂.2.2.2.2.order_iff hB₂ (hΦMem _ hpB₁) hpB₂).mpr
      intro d hdRan hdΦ
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΦ ⊢
      exact (hOrd12 q p hqP hp).mp ((hKey (e₁ ‘ p) hpB₁ q hqP).mp hdΦ)
    · apply (h₂.2.2.2.2.order_iff hB₂ hpB₂ (hΦMem _ hpB₁)).mpr
      intro d hdRan hdp
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdp ⊢
      exact (hKey (e₁ ‘ p) hpB₁ q hqP).mpr ((hOrd12 q p hqP hp).mpr hdp)
  refine ExistsUnique.intro Φ ⟨hΦIso, hΦComm⟩ ?_
  -- Uniqueness: any Boolean isomorphism `Θ` with `Θ ‘ (e₁ ‘ p) = e₂ ‘ p` must agree with `Φ`.
  rintro Θ ⟨hΘIso, hΘComm⟩
  apply function_ext hΘIso.1.1.1 hΦFun
  intro b hb c _
  have hΘOrder : ∀ a ∈ B₁, ∀ b' ∈ B₁,
      ⟨a, b'⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔ ⟨Θ ‘ a, Θ ‘ b'⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
    (hΘIso.isOrderIso hB₁ hB₂).2.2.2
  have hΘMem : Θ ‘ b ∈ B₂ :=
    range_subset_of_mem_function hΘIso.1.1.1 _ (value_mem_range hΘIso.1.1.1 hb)
  have hEqVal : Θ ‘ b = Φ ‘ b := by
    apply hB₂.order_antisymm hΘMem (hΦMem b hb)
    · apply (h₂.2.2.2.2.order_iff hB₂ hΘMem (hΦMem b hb)).mpr
      intro d hdRan hdΘ
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΘ ⊢
      rw [← hΘComm q hqP] at hdΘ
      exact (hKey b hb q hqP).mpr ((hΘOrder (e₁ ‘ q) (h₁.mem_carrier hqP) b hb).mpr hdΘ)
    · apply (h₂.2.2.2.2.order_iff hB₂ (hΦMem b hb) hΘMem).mpr
      intro d hdRan hdΦ
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΦ ⊢
      rw [← hΘComm q hqP]
      exact (hΘOrder (e₁ ‘ q) (h₁.mem_carrier hqP) b hb).mp ((hKey b hb q hqP).mp hdΦ)
  intro hbc
  have hcb : c = Φ ‘ b := (value_eq_of_kpair_mem hΘIso.1.1.1 hbc).symm.trans hEqVal
  obtain ⟨w, _, hbw⟩ := exists_of_mem_function hΦFun b hb
  have hw : w = c := (value_eq_of_kpair_mem hΦFun hbw).symm.trans hcb.symm
  exact hw ▸ hbw

/-- Any two complete Boolean algebras completing the same partial order `(P, R)` are isomorphic. -/
theorem exists_isomorphism
    {e₁ e₂ B₁ J₁ M₁ C₁ z₁ o₁ B₂ J₂ M₂ C₂ z₂ o₂ : V}
    (hPO : IsPartialOrderOn R P)
    (h₁ : IsPosetBooleanCompletion e₁ P R B₁ J₁ M₁ C₁ z₁ o₁)
    (h₂ : IsPosetBooleanCompletion e₂ P R B₂ J₂ M₂ C₂ z₂ o₂) :
    ∃ Φ : V, IsBooleanIsomorphism Φ B₁ B₂ J₁ M₁ C₁ z₁ o₁ J₂ M₂ C₂ z₂ o₂ := by
  obtain ⟨Φ, ⟨hIso, _⟩, _⟩ := existsUnique_isomorphism hPO h₁ h₂
  exact ⟨Φ, hIso⟩

end IsPosetBooleanCompletion

end LO.FirstOrder.SetTheory
