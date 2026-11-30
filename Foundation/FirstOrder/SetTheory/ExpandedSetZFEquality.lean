module

public import Foundation.FirstOrder.SetTheory.InternalSetExpandedSchemaReplay
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type} {M : Type*} [Nonempty M] [s : Structure (Language.setWithRelations E) M]
variable [H : M ⊧ₘ* (expandedSetZFAxioms E).toTheory]

theorem expandedSetZF_models_open {φ : SyntacticFormula (Language.setWithRelations E)}
    (hφ : ExpandedSetZFSchema E φ) (f : ℕ → M) : Semiformula.Evalf s f φ := by
  have h : M ⊧ₘ φ.univCl := ModelsTheory.models M (T := (expandedSetZFAxioms E).toTheory) ⟨φ,hφ,rfl⟩
  exact (Semiformula.eval_univCl (s := s) φ).mp h f

/-- The reduct is a ZF model even before identifying related elements. -/
theorem expandedSetZF_models_reduct : (s.lMap (Language.toSetWithRelations E)).toStruc ⊧* (𝗭𝗙 : Theory ℒₛₑₜ) := by
  constructor
  intro σ hσ
  let f : ℕ → M := fun _ ↦ Classical.ofNonempty
  have h := expandedSetZF_models_open (s := s) (ExpandedSetZFSchema.pure σ hσ) f
  have hr := Semiformula.eval_lMap.mp h
  simpa [models_iff] using hr

private theorem bvars_single {n : ℕ} (i : Fin n) :
    (fun x : Fin 1 ↦ (.bvar ((![i]) x) : SyntacticSemiterm (Language.setWithRelations E) n)) = ![#i] := by
  funext x
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) x

theorem separationTemplate_instantiateExpanded (φ : SyntacticSemiformula (Language.setWithRelations E) 1) :
    separationTemplate.instantiateExpanded φ = “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” := by
  simp only [separationTemplate,InternalSetFormulaTemplate.instantiateExpanded,InternalSetFormulaTemplate.iff,
    InternalSetFormulaTemplate.imp,bvars_single]
  rfl

/-- Separation for arbitrary formulas of the expanded language, in the
raw structure, with any assignment to parameters. -/
theorem expandedSetZF_separation (φ : SyntacticSemiformula (Language.setWithRelations E) 1) (f : ℕ → M) (X : M) :
    ∃ Y : M, ∀ z : M, s.rel (Sum.inl Language.Set.Rel.mem) ![z,Y] ↔
      s.rel (Sum.inl Language.Set.Rel.mem) ![z,X] ∧ Semiformula.Eval s ![z] f φ := by
  have h := expandedSetZF_models_open (ExpandedSetZFSchema.separation φ) f
  rw [separationTemplate_instantiateExpanded] at h
  have hAll : ∀ X : M, ∃ Y : M, ∀ z : M, s.rel (Sum.inl Language.Set.Rel.mem) ![z,Y] ↔
      s.rel (Sum.inl Language.Set.Rel.mem) ![z,X] ∧ Semiformula.Eval s ![z] f φ := by
    simpa [Semiformula.Evalf,Matrix.constant_eq_singleton] using h
  exact hAll X

/-- In a raw model, every unary definable predicate respects the possibly
nonliteral interpretation of equality. Separate inside a pair, then use
ordinary membership congruence on the resulting subset. -/
theorem expandedSetZF_unary_ext (φ : SyntacticSemiformula (Language.setWithRelations E) 1)
    (f : ℕ → M) {a b : M} (hab : s.rel (Sum.inl Language.Set.Rel.eq) ![a,b]) :
    Semiformula.Eval s ![a] f φ → Semiformula.Eval s ![b] f φ := by
  letI : Structure ℒₛₑₜ M := s.lMap (Language.toSetWithRelations E)
  letI : M ⊧ₘ* 𝗭𝗙 := expandedSetZF_models_reduct (s := s)
  letI : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) :=
    ⟨fun θ hθ ↦ ModelsTheory.models M (ZermeloFraenkel.axiom_of_equality θ hθ)⟩
  have hpair := ModelsTheory.models M ZermeloFraenkel.axiom_of_pairing
  have hp : ∀ x y : M, ∃ z : M, ∀ w : M, s.rel (Sum.inl Language.Set.Rel.mem) ![w,z] ↔
      (s.rel (Sum.inl Language.Set.Rel.eq) ![w,x] ∨ s.rel (Sum.inl Language.Set.Rel.eq) ![w,y]) := by
    simpa [models_iff,Axiom.pairing] using hpair
  obtain ⟨X,hX⟩ := hp a b
  obtain ⟨Y,hY⟩ := expandedSetZF_separation φ f X
  have haX := (hX a).mpr (Or.inl (Structure.Eq.eqv_refl (L := ℒₛₑₜ) a))
  have hYab : s.rel (Sum.inl Language.Set.Rel.mem) ![a,Y] ↔ s.rel (Sum.inl Language.Set.Rel.mem) ![b,Y] := by
    apply Structure.Eq.eqv_relExt (L := ℒₛₑₜ) Language.Set.Rel.mem (v := ![a,Y]) (w := ![b,Y])
    intro i
    fin_cases i
    · exact hab
    · exact Structure.Eq.eqv_refl (L := ℒₛₑₜ) Y
  exact fun ha ↦ ((hY b).mp (hYab.mp ((hY a).mpr ⟨haX,ha⟩))).2

/-- Changing one argument of any primitive relation to a related object
preserves its truth, because the corresponding section is unary definable. -/
private theorem expanded_rel_update {k : ℕ} (R : (Language.setWithRelations E).Rel k)
    (v : Fin k → M) (i : Fin k) (b : M) (h : s.rel (Sum.inl Language.Set.Rel.eq) ![v i,b]) :
    s.rel R v → s.rel R (Function.update v i b) := by
  let t (j : Fin k) : SyntacticSemiterm (Language.setWithRelations E) 1 := if j = i then #0 else &(j.val)
  let φ : SyntacticSemiformula (Language.setWithRelations E) 1 := .rel R t
  let f (n : ℕ) := if h : n < k then v ⟨n,h⟩ else b
  have ev (x : M) : Semiformula.Eval s ![x] f φ ↔ s.rel R (Function.update v i x) := by
    rw [show φ = .rel R t from rfl,Semiformula.eval_rel]
    have ha : (fun j ↦ Semiterm.val s ![x] f (t j)) = Function.update v i x := by
      funext j
      by_cases he : j = i
      · subst j; simp [t]
      · simp [t,he,f,j.isLt]
    rw [ha]
  intro hv
  apply (ev b).mp
  apply expandedSetZF_unary_ext φ f h
  exact (ev (v i)).mpr (by simpa using hv)

theorem expandedSetZF_rel_ext {k : ℕ} (R : (Language.setWithRelations E).Rel k)
    {v w : Fin k → M} (h : ∀ i, s.rel (Sum.inl Language.Set.Rel.eq) ![v i,w i]) :
    s.rel R v → s.rel R w := by
  intro hv
  have step (F : Finset (Fin k)) : s.rel R (fun i ↦ if i ∈ F then w i else v i) := by
    induction F using Finset.induction_on with
    | empty => simpa using hv
    | @insert i F hi ih =>
      let t (j : Fin k) := if j ∈ F then w j else v j
      have hiw : s.rel (Sum.inl Language.Set.Rel.eq) ![t i,w i] := by simpa only [t,if_neg hi] using h i
      have hh := expanded_rel_update R t i (w i) hiw ih
      have he : (fun j ↦ if j ∈ insert i F then w j else v j) = Function.update t i (w i) := by
        funext j
        by_cases e : j = i
        · subst j; simp
        · simp [e,t]
      exact he ▸ hh
  simpa using step Finset.univ

theorem expandedSetZF_models_equality : M ⊧ₘ* (𝗘𝗤 : Theory (Language.setWithRelations E)) := by
  letI : Structure ℒₛₑₜ M := s.lMap (Language.toSetWithRelations E)
  letI : M ⊧ₘ* 𝗭𝗙 := expandedSetZF_models_reduct (s := s)
  have hp {θ : Sentence ℒₛₑₜ} (hθ : θ ∈ (𝗘𝗤 : Theory ℒₛₑₜ)) : M ⊧ₘ θ :=
    ModelsTheory.models M (ZermeloFraenkel.axiom_of_equality _ hθ)
  constructor
  intro σ hσ
  cases hσ with
  | refl =>
    change M ⊧ₘ Theory.Eq.refl (Language.setWithRelations E)
    simpa [models_iff] using hp Theory.eqAxiom.refl
  | symm =>
    change M ⊧ₘ Theory.Eq.symm (Language.setWithRelations E)
    simpa [models_iff] using hp Theory.eqAxiom.symm
  | trans =>
    change M ⊧ₘ Theory.Eq.trans (Language.setWithRelations E)
    simpa [models_iff] using hp Theory.eqAxiom.trans
  | funcExt f => exact isEmptyElim f
  | @relExt k R =>
    have he : ∀ m : Fin (k+k) → M,
        (∀ i : Fin k, s.rel (Sum.inl Language.Set.Rel.eq) ![m (i.addCast k),m (i.addNat k)]) →
        s.rel R (fun i ↦ m (i.addCast k)) → s.rel R (fun i ↦ m (i.addNat k)) :=
      fun _ h ↦ expandedSetZF_rel_ext R h
    simpa [models_iff,Semiformula.eval_rel] using he

/-- No equality axioms for the new predicates need to be postulated.
Consequently proof by equality-normalized semantic completeness is valid
for the very same expanded theory used by native proof replay. -/
instance expandedSetZF_equality_subtheory (E : ℕ → Type) :
    (𝗘𝗤 : Theory (Language.setWithRelations E)) ⪯ (expandedSetZFAxioms E).toTheory := by
  apply Entailment.WeakerThan.ofAxm!
  intro σ hσ
  apply complete
  apply consequence_iff'.mpr
  intro M _ s hM
  letI : M ⊧ₘ* (𝗘𝗤 : Theory (Language.setWithRelations E)) := expandedSetZF_models_equality
  exact ModelsTheory.models M (T := (𝗘𝗤 : Theory (Language.setWithRelations E))) hσ

end LO.FirstOrder.SetTheory
