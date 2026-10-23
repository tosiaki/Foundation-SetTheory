module

public import Foundation.FirstOrder.SetTheory.InternalSetTerms

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Simultaneous substitution of bound variables using b and free names
using f. The maps return term codes, rather than values in a structure. -/
noncomputable def internalSetTermSubst (b f t : V) : V := internalSetTermValue f b t

instance internalSetTermSubst.definable : ℒₛₑₜ-function₃[V] internalSetTermSubst := by
  unfold internalSetTermSubst
  definability

@[simp] theorem internalSetTermSubst_bvar (b f i : V) :
    internalSetTermSubst b f (internalSetBvar i) = b ‘ i :=
  internalSetTermValue_bvar f b i

@[simp] theorem internalSetTermSubst_fvar (b f x : V) :
    internalSetTermSubst b f (internalSetFvar x) = f ‘ x :=
  internalSetTermValue_fvar f b x

/-- A term-valued pair of native maps preserves the target grammar.
The source and target bound contexts are arbitrary internal naturals. -/
theorem IsInternalSetTerm.subst {X n Y m b f t : V}
    (ht : IsInternalSetTerm X n t)
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    IsInternalSetTerm Y m (internalSetTermSubst b f t) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermSubst_bvar]
    exact mem_internalSetTerms.mp
      (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  · rw [internalSetTermSubst_fvar]
    exact mem_internalSetTerms.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hx))

/-- Evaluate each term in a substitution map to obtain its pullback
assignment. Separation on a fixed product makes this a native set. -/
noncomputable def internalSetSubstitutionValues (A ε v s : V) : V :=
  {p ∈ domain s ×ˢ A;
    kpair.π₂ p = internalSetTermValue ε v (s ‘ (kpair.π₁ p))}

instance internalSetSubstitutionValues.definable :
    ℒₛₑₜ-function₄[V] internalSetSubstitutionValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun w A ε v s ↦ ∀ p,
      p ∈ w ↔ p ∈ domain s ×ˢ A ∧
        kpair.π₂ p = internalSetTermValue ε v (s ‘ (kpair.π₁ p))) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetSubstitutionValues, mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetSubstitutionValues {A ε v s x a : V} :
    ⟨x, a⟩ₖ ∈ internalSetSubstitutionValues A ε v s ↔
      (x ∈ domain s ∧ a ∈ A) ∧ a = internalSetTermValue ε v (s ‘ x) := by
  simp only [internalSetSubstitutionValues, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetSubstitutionValues_mem_function {A Y m ε v s D : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A m v) : internalSetSubstitutionValues A ε v s ∈ A ^ D := by
  have hDom := domain_eq_of_mem_function hs
  have hValue (x : V) (hx : x ∈ D) : internalSetTermValue ε v (s ‘ x) ∈ A :=
    (mem_internalSetTerms.mp
      (range_subset_of_mem_function hs _ (value_mem_range hs hx))).value_mem hε hv
  apply mem_function.intro
  · intro p hp
    have hBound : internalSetSubstitutionValues A ε v s ⊆ domain s ×ˢ A := sep_subset
    have h := hBound p hp
    simpa only [hDom] using h
  · intro x hx
    refine ⟨internalSetTermValue ε v (s ‘ x),
      kpair_mem_internalSetSubstitutionValues.mpr
        ⟨⟨hDom.symm ▸ hx, hValue x hx⟩, rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_internalSetSubstitutionValues.mp hy).2

theorem internalSetSubstitutionValues_value {A Y m ε v s D x : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A m v) (hx : x ∈ D) :
    (internalSetSubstitutionValues A ε v s) ‘ x = internalSetTermValue ε v (s ‘ x) := by
  have ha := (mem_internalSetTerms.mp
    (range_subset_of_mem_function hs _ (value_mem_range hs hx))).value_mem hε hv
  exact value_eq_of_kpair_mem (internalSetSubstitutionValues_mem_function hs hε hv)
    (kpair_mem_internalSetSubstitutionValues.mpr
      ⟨⟨(domain_eq_of_mem_function hs).symm ▸ hx, ha⟩, rfl⟩)

theorem internalSetSubstitutionValues_assignment {A Y m ε v s n : V}
    (hn : n ∈ (ω : V)) (hs : s ∈ internalSetTerms Y m ^ n)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) :
    IsInternalAssignment A n (internalSetSubstitutionValues A ε v s) :=
  ⟨hn, internalSetSubstitutionValues_mem_function hs hε hv⟩

/-- The native term-substitution lemma: substituting codes and evaluating
equals evaluation under the induced bound and free assignments. -/
theorem internalSetTermValue_subst {A X n Y m ε v b f t : V}
    (ht : IsInternalSetTerm X n t)
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) :
    internalSetTermValue ε v (internalSetTermSubst b f t) =
      internalSetTermValue (internalSetSubstitutionValues A ε v f)
        (internalSetSubstitutionValues A ε v b) t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermSubst_bvar, internalSetTermValue_bvar,
      internalSetSubstitutionValues_value hb hε hv hi]
  · rw [internalSetTermSubst_fvar, internalSetTermValue_fvar,
      internalSetSubstitutionValues_value hf hε hv hx]

end LO.FirstOrder.SetTheory
