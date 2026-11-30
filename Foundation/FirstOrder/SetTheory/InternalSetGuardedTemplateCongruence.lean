module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedTemplateBinder

@[expose] public section
namespace LO.FirstOrder.SetTheory.InternalSetFormulaTemplate
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A predicate occurrence may retain additional parameters after the m
bound variables of the template. The rigid leaves do not depend on them. -/
abbrev HoleFamily (n : ℕ) (V : Type*) := {m : ℕ} → (Fin n → Fin m) → V

noncomputable def guardedLayout {n : ℕ} (G : V) (H : HoleFamily n V) :
    {m : ℕ} → InternalSetFormulaTemplate n m → V
  | _, .rel r i j => internalSetRel (setRelCode 2 r) (internalSetBvar (i.val : V)) (internalSetBvar (j.val : V))
  | _, .hole σ => H σ
  | _, .neg z => internalSetNeg (guardedLayout G H z)
  | _, .and x y => internalSetAnd (guardedLayout G H x) (guardedLayout G H y)
  | _, .or x y => internalSetOr (guardedLayout G H x) (guardedLayout G H y)
  | _, .all z => internalSetAll (internalSetOr (internalSetNeg G) (guardedLayout G H z))
  | _, .exs z => internalSetExs (internalSetAnd G (guardedLayout G H z))

theorem layout_boundRename {n m : ℕ} (a : InternalSetFormulaTemplate n m) (G p : V) :
    guardedLayout G (fun σ ↦ internalSetBoundRename σ p) a = a.guardedValue G p := by
  induction a <;> simp_all only [guardedLayout,guardedValue]

/-- Type all leaves in their true ambient context, allowing d extra
outer parameters (for example: ε, rank marker, formula name). -/
theorem guardedLayout_formula {n m d : ℕ} (a : InternalSetFormulaTemplate n m) {D G : V} {H : HoleFamily n V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hH : ∀ {k : ℕ} (σ : Fin n → Fin k), IsInternalSetFormula D ((d+k : ℕ) : V) (H σ)) :
    IsInternalSetFormula D ((d+m : ℕ) : V) (guardedLayout G H a) := by
  have hg (k : ℕ) : IsInternalSetFormula D (succ ((d+k : ℕ) : V)) G := by
    letI := IsOrdinal.nat (ofNat_mem_ω (V := V) (d+k))
    apply (hG.mono_free (empty_subset D)).mono_bound (ω_succ_closed (ofNat_mem_ω _))
    intro t ht
    have he : t = (∅ : V) := by simpa only [one_def,mem_singleton_iff] using ht
    exact he ▸ IsOrdinal.empty_mem_iff_nonempty.mpr ⟨_,mem_succ_self _⟩
  induction a with
  | @rel m r i j =>
    apply isInternalSetFormula_rel_iff.mpr
    refine ⟨ofNat_mem_ω _,?_,?_,?_⟩
    · cases r <;> simp [setRelCode]
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω _,(natCode_mem_iff i.val (d+m)).mpr (by omega)⟩
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω _,(natCode_mem_iff j.val (d+m)).mpr (by omega)⟩
  | hole σ => exact hH σ
  | neg z ih => exact ih.neg
  | and x y ih jh => exact isInternalSetFormula_and_iff.mpr ⟨ih,jh⟩
  | or x y ih jh => exact isInternalSetFormula_or_iff.mpr ⟨ih,jh⟩
  | @all m z ih =>
    apply isInternalSetFormula_all_iff.mpr
    exact ⟨ofNat_mem_ω _,isInternalSetFormula_or_iff.mpr ⟨(hg m).neg,by simpa only [Nat.add_succ,num_succ_def] using ih⟩⟩
  | @exs m z ih =>
    apply isInternalSetFormula_exs_iff.mpr
    exact ⟨ofNat_mem_ω _,isInternalSetFormula_and_iff.mpr ⟨hg m,by simpa only [Nat.add_succ,num_succ_def] using ih⟩⟩

/-- Only actual predicate occurrences of a template generate proof
obligations. At a quantifier the sequent gains a fresh constructibility
assumption and all old free names shift, independently on each side. -/
def HoleComparisons {n : ℕ} (T G : V) (H K : HoleFamily n V) :
    {m : ℕ} → InternalSetFormulaTemplate n m → V → V → V → V → V → Prop
  | _, .rel .., _, _, _, _, _ => True
  | _, .hole σ, Γ,b,f,c,g => InternalSetSignedEquivalenceIn T Γ (internalSetSubst ω 0 b f (H σ)) (internalSetSubst ω 0 c g (K σ))
  | _, .neg x, Γ,b,f,c,g => HoleComparisons T G H K x Γ b f c g
  | _, .and x y, Γ,b,f,c,g | _, .or x y, Γ,b,f,c,g => HoleComparisons T G H K x Γ b f c g ∧ HoleComparisons T G H K y Γ b f c g
  | _, .all x, Γ,b,f,c,g | _, .exs x, Γ,b,f,c,g => HoleComparisons T G H K x
    (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
    (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) (internalSetOpenedBoundMap c) (internalSetOpenedFreeMap g)

private theorem eqIn_self {T Γ p : V} (hΓ : IsInternalSetSequent Γ) (hp : IsInternalSetOpenFormula p) :
    InternalSetSignedEquivalenceIn T Γ p p := by
  have h := internalSetTaitProvable_closed (T := T) (p := p) ((hΓ.insert hp).insert hp.neg) (by simp) (by simp)
  exact ⟨h,h⟩

theorem opened_agree {m d e : ℕ} {b c : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((d+m : ℕ) : V))
    (hc : c ∈ internalSetTerms (ω : V) 0 ^ ((e+m : ℕ) : V))
    (h : ∀ i : Fin m, b ‘ (i.val : V) = c ‘ (i.val : V)) (i : Fin (m+1)) :
    (internalSetOpenedBoundMap b) ‘ (i.val : V) = (internalSetOpenedBoundMap c) ‘ (i.val : V) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (internalSetOpenedBoundMap_zero (ofNat_mem_ω (d+m)) hb).trans (internalSetOpenedBoundMap_zero (ofNat_mem_ω (e+m)) hc).symm
  · simp only [Fin.val_succ,num_succ_def]
    rw [internalSetOpenedBoundMap_succ (i := (j.val : V)) (ofNat_mem_ω _) hb ((natCode_mem_iff j.val (d+m)).mpr (by omega)),
      internalSetOpenedBoundMap_succ (i := (j.val : V)) (ofNat_mem_ω _) hc ((natCode_mem_iff j.val (e+m)).mpr (by omega)),h j]

/-- Contextual signed congruence for the whole guarded schema template.
Extra source/target slots and both free substitutions may differ. -/
theorem signed_of_holes {n m d e : ℕ} (a : InternalSetFormulaTemplate n m)
    {T G X Y Γ b f c g : V} {H K : HoleFamily n V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hH : ∀ {k : ℕ} (σ : Fin n → Fin k), IsInternalSetFormula X ((d+k : ℕ) : V) (H σ))
    (hK : ∀ {k : ℕ} (σ : Fin n → Fin k), IsInternalSetFormula Y ((e+k : ℕ) : V) (K σ))
    (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((d+m : ℕ) : V)) (hc : c ∈ internalSetTerms (ω : V) 0 ^ ((e+m : ℕ) : V))
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ X) (hg : g ∈ internalSetTerms (ω : V) 0 ^ Y)
    (read : ∀ i : Fin m, b ‘ (i.val : V) = c ‘ (i.val : V)) (holes : HoleComparisons T G H K a Γ b f c g) :
    InternalSetSignedEquivalenceIn T Γ (internalSetSubst ω 0 b f (guardedLayout G H a))
      (internalSetSubst ω 0 c g (guardedLayout G K a)) := by
  induction a generalizing Γ b c f g with
  | @rel m r i j =>
    have hp := ((guardedLayout_formula (.rel (n := n) r i j) hG hH).subst zero_mem_ω hb hf)
    simp only [guardedLayout,internalSetSubst,internalSetSubstAt_rel zero_mem_ω,internalSetSubstBoundAt_zero,internalSetTermSubst_bvar] at hp ⊢
    rw [← read i,← read j]
    exact eqIn_self hΓ hp
  | hole σ => exact holes
  | neg a ih =>
    change InternalSetSignedEquivalenceIn T Γ (internalSetSubstAt _ _ b f 0 (internalSetNeg _)) (internalSetSubstAt _ _ c g 0 (internalSetNeg _))
    rw [internalSetSubstAt_neg (guardedLayout_formula a hG hH) zero_mem_ω,internalSetSubstAt_neg (guardedLayout_formula a hG hK) zero_mem_ω]
    exact (ih hΓ hb hc hf hg read holes).neg
  | and a y ih jh =>
    change InternalSetSignedEquivalenceIn T Γ (internalSetSubstAt _ _ b f 0 (internalSetAnd _ _)) (internalSetSubstAt _ _ c g 0 (internalSetAnd _ _))
    rw [internalSetSubstAt_and zero_mem_ω,internalSetSubstAt_and zero_mem_ω]
    exact (ih hΓ hb hc hf hg read holes.1).conj (jh hΓ hb hc hf hg read holes.2)
  | or a y ih jh =>
    change InternalSetSignedEquivalenceIn T Γ (internalSetSubstAt _ _ b f 0 (internalSetOr _ _)) (internalSetSubstAt _ _ c g 0 (internalSetOr _ _))
    rw [internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_or zero_mem_ω]
    exact (ih hΓ hb hc hf hg read holes.1).disj (jh hΓ hb hc hf hg read holes.2)
  | @all m a ih =>
    have h1 := guardedLayout_formula a hG hH
    have h2 := guardedLayout_formula a hG hK
    simp only [Nat.add_succ,num_succ_def] at h1 h2
    have hp := ih (hΓ.shift.insert (hG.mono_free (empty_subset _)).syntacticFree.neg)
      (by simpa only [Nat.add_succ,num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hb)
      (by simpa only [Nat.add_succ,num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hc)
      (internalSetOpenedFreeMap_mem_function hf) (internalSetOpenedFreeMap_mem_function hg) (opened_agree hb hc read) holes
    exact InternalSetSignedEquivalenceIn.guarded_binder_subst false (ofNat_mem_ω _) (ofNat_mem_ω _) hG h1 h2 hb hc hf hg hΓ hp
  | @exs m a ih =>
    have h1 := guardedLayout_formula a hG hH
    have h2 := guardedLayout_formula a hG hK
    simp only [Nat.add_succ,num_succ_def] at h1 h2
    have hp := ih (hΓ.shift.insert (hG.mono_free (empty_subset _)).syntacticFree.neg)
      (by simpa only [Nat.add_succ,num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hb)
      (by simpa only [Nat.add_succ,num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hc)
      (internalSetOpenedFreeMap_mem_function hf) (internalSetOpenedFreeMap_mem_function hg) (opened_agree hb hc read) holes
    exact InternalSetSignedEquivalenceIn.guarded_binder_subst true (ofNat_mem_ω _) (ofNat_mem_ω _) hG h1 h2 hb hc hf hg hΓ hp

end LO.FirstOrder.SetTheory.InternalSetFormulaTemplate
