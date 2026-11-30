module

public import Foundation.FirstOrder.SetTheory.ElementarySetCollapse

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

private theorem isoTerm_mem {ξ : Type*} {X : V} (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ X) (hε : ∀ i, ε i ∈ X) :
    t.valm V e ε ∈ X := by
  cases t with
  | bvar i => exact he i
  | fvar i => exact hε i
  | func f _ => exact Empty.elim f

private theorem isoTerm_map {ξ : Type*} (F : V → V) (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    t.valm V (F ∘ e) (F ∘ ε) = F (t.valm V e ε) := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

private theorem isoAtomic_eval {ξ : Type*} {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F)
    (r : (ℒₛₑₜ).Rel k) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ X) (hε : ∀ i, ε i ∈ X) :
    evalInSet X e ε (.rel r t) ↔ evalInSet Y (F ∘ e) (F ∘ ε) (.rel r t) := by
  rw [evalInSet_rel_iff,evalInSet_rel_iff]
  cases r with
  | eq =>
    change (t 0).valm V e ε = (t 1).valm V e ε ↔
      (t 0).valm V (F ∘ e) (F ∘ ε) = (t 1).valm V (F ∘ e) (F ∘ ε)
    rw [isoTerm_map,isoTerm_map]
    exact ⟨congrArg F,hF.injective _ (isoTerm_mem _ _ _ he hε) _
      (isoTerm_mem _ _ _ he hε)⟩
  | mem =>
    change (t 0).valm V e ε ∈ (t 1).valm V e ε ↔
      (t 0).valm V (F ∘ e) (F ∘ ε) ∈ (t 1).valm V (F ∘ e) (F ∘ ε)
    rw [isoTerm_map,isoTerm_map]
    exact hF.mem_iff _ (isoTerm_mem _ _ _ he hε) _ (isoTerm_mem _ _ _ he hε)

/-- A membership isomorphism between actual sets preserves every fixed
external formula, with arbitrary free-name types and all parameters in
the source. No definability, nonemptiness, or model axioms are required. -/
theorem IsClassMembershipIso.evalInSet_iff {ξ : Type*} {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F)
    (φ : Semiformula ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ X) (hε : ∀ i, ε i ∈ X) :
    evalInSet X e ε φ ↔ evalInSet Y (F ∘ e) (F ∘ ε) φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r t => exact isoAtomic_eval hF r t e ε he hε
  | nrel r t =>
    have h := isoAtomic_eval hF r t e ε he hε
    rw [evalInSet_rel_iff,evalInSet_rel_iff] at h
    exact (evalInSet_nrel_iff X e ε r t).trans
      ((not_congr h).trans (evalInSet_nrel_iff Y (F ∘ e) (F ∘ ε) r t).symm)
  | and φ ψ ihφ ihψ =>
    change (evalInSet X e ε φ ∧ evalInSet X e ε ψ) ↔
      (evalInSet Y (F ∘ e) (F ∘ ε) φ ∧ evalInSet Y (F ∘ e) (F ∘ ε) ψ)
    exact and_congr (ihφ e he) (ihψ e he)
  | or φ ψ ihφ ihψ =>
    change (evalInSet X e ε φ ∨ evalInSet X e ε ψ) ↔
      (evalInSet Y (F ∘ e) (F ∘ ε) φ ∨ evalInSet Y (F ∘ e) (F ∘ ε) ψ)
    exact or_congr (ihφ e he) (ihψ e he)
  | all φ ih =>
    change (∀ x : V, ¬x ∈ X ∨ evalInSet X (x :> e) ε φ) ↔
      ∀ y : V, ¬y ∈ Y ∨ evalInSet Y (y :> F ∘ e) (F ∘ ε) φ
    simp only [← imp_iff_not_or]
    constructor
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := hF.onto y hy
      simpa only [Matrix.comp_vecCons''] using
        (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mp (h x hx)
    · intro h x hx
      apply (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mpr
      simpa only [Matrix.comp_vecCons''] using h (F x) (hF.mapsTo x hx)
  | exs φ ih =>
    change (∃ x : V, x ∈ X ∧ evalInSet X (x :> e) ε φ) ↔
      ∃ y : V, y ∈ Y ∧ evalInSet Y (y :> F ∘ e) (F ∘ ε) φ
    constructor
    · rintro ⟨x,hx,hφ⟩
      refine ⟨F x,hF.mapsTo x hx,?_⟩
      simpa only [Matrix.comp_vecCons''] using
        (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mp hφ
    · rintro ⟨y,hy,hφ⟩
      obtain ⟨x,hx,rfl⟩ := hF.onto y hy
      refine ⟨x,hx,(ih (x :> e) (fun i ↦ Fin.cases hx he i)).mpr ?_⟩
      simpa only [Matrix.comp_vecCons''] using hφ

/-- In particular a set-membership isomorphism preserves fixed sentences,
including empty carriers, without imposing any theory on either set. -/
theorem IsClassMembershipIso.setModelsSentence_iff {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F) (σ : Sentence ℒₛₑₜ) :
    setModelsSentence X σ ↔ setModelsSentence Y σ := by
  simpa only [setModelsSentence,Matrix.empty_eq,Empty.eq_elim] using
    hF.evalInSet_iff σ ![] Empty.elim (fun i ↦ Fin.elim0 i) (fun i ↦ nomatch i)

theorem IsClassMembershipIso.setModelsTheory_iff {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F) (T : Theory ℒₛₑₜ) :
    setModelsTheory X T ↔ setModelsTheory Y T :=
  ⟨fun h σ hσ ↦ (hF.setModelsSentence_iff σ).mp (h σ hσ),
    fun h σ hσ ↦ (hF.setModelsSentence_iff σ).mpr (h σ hσ)⟩

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Fixed-formula elementary truth passes to the actual transitive
collapse, with each source parameter replaced by its collapse value. -/
theorem IsInternalSetElementarySubset.collapse_evalInSet_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ X) :
    evalInSet A e Empty.elim φ ↔ evalInSet (setMembershipCollapse X)
      (setMembershipCollapseMap X ∘ e) Empty.elim φ := by
  have hIso := hX.collapse_isClassMembershipIso hA
  simpa only [Empty.eq_elim] using (hX.evalInSet_iff φ e he).symm.trans
    (hIso.evalInSet_iff φ e Empty.elim he (fun i ↦ nomatch i))

theorem IsInternalSetElementarySubset.collapse_setModelsSentence_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (σ : Sentence ℒₛₑₜ) :
    setModelsSentence A σ ↔ setModelsSentence (setMembershipCollapse X) σ := by
  simpa only [setModelsSentence,Matrix.empty_eq] using
    hX.collapse_evalInSet_iff hA σ ![] (fun i ↦ Fin.elim0 i)

theorem IsInternalSetElementarySubset.collapse_setModelsTheory_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (T : Theory ℒₛₑₜ) :
    setModelsTheory A T ↔ setModelsTheory (setMembershipCollapse X) T :=
  ⟨fun h σ hσ ↦ (hX.collapse_setModelsSentence_iff hA σ).mp (h σ hσ),
    fun h σ hσ ↦ (hX.collapse_setModelsSentence_iff hA σ).mpr (h σ hσ)⟩

end LO.FirstOrder.SetTheory
