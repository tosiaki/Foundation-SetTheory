module

public import Foundation.FirstOrder.SetTheory.ExpandedSetZFEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
variable [s : Structure (Language.setWithRelations E) V] [V ⊧ₘ* (expandedSetZFAxioms E).toTheory]

private theorem two_slots {m : ℕ} (i j : Fin m) :
    (fun x : Fin 2 ↦ (.bvar ((![i,j]) x) : SyntacticSemiterm (Language.setWithRelations E) m)) = ![#i,#j] := by
  funext x
  exact Fin.cases rfl (fun y ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) y) x

theorem replacementTemplate_instantiateExpanded (φ : SyntacticSemiformula (Language.setWithRelations E) 2) :
    replacementTemplate.instantiateExpanded φ =
      “(∀ x, ∃! y, !φ x y) → ∀ X, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, !φ x y” := by
  have hId :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 1)) :
        SyntacticRew (Language.setWithRelations E) 2 2) = Rew.id := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  have hComp :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 2)) :
        SyntacticRew (Language.setWithRelations E) 2 3).comp (Rew.subst ![#1,#0]) = Rew.subst ![#2,#0] := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  simp only [replacementTemplate, InternalSetFormulaTemplate.instantiateExpanded,
    InternalSetFormulaTemplate.iff,InternalSetFormulaTemplate.imp,two_slots]
  unfold Semiformula.existsUnique Semiformula.bexsMem
  simp only [← TransitiveRewriting.comp_app,hId,Rew.id_comp,hComp]
  rfl

omit [Nonempty V] in
theorem setExpansion_standardMem (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V) :
    Structure.Mem (Language.setWithRelations E) V := by
  constructor
  intro a b
  change (s.lMap (Language.toSetWithRelations E)).rel Language.Set.Rel.mem ![a,b] ↔ a ∈ b
  rw [hred]
  rfl

omit [Nonempty V] in
theorem setExpansion_standardEq (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V) :
    Structure.Eq (Language.setWithRelations E) V := by
  constructor
  intro a b
  change (s.lMap (Language.toSetWithRelations E)).rel Language.Set.Rel.eq ![a,b] ↔ a = b
  rw [hred]
  rfl

/-- Separation for an arbitrary predicate definable with parameters in
the expansion. No pure set-language definition of the predicate is used. -/
theorem expandedSetZF_separation_definable (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (X : V) (P : V → Prop) (hP : (Language.setWithRelations E).DefinablePred P) :
    ∃ Y : V, ∀ z : V, z ∈ Y ↔ z ∈ X ∧ P z := by
  classical
  letI : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  letI : Structure.Mem (Language.setWithRelations E) V := setExpansion_standardMem hred
  obtain ⟨φ,hφ⟩ := hP
  let ψ := (Rew.rewriteMap φ.idxOfFVar) ▹ φ
  have hm (a b : V) : s.rel (Sum.inl Language.Set.Rel.mem) ![a,b] ↔ a ∈ b :=
    Structure.Mem.mem (L := Language.setWithRelations E) a b
  simpa [hm,ψ,Semiformula.eval_rewriteMap,Matrix.constant_eq_singleton,hφ.iff] using
    expandedSetZF_separation (s := s) ψ φ.enumarateFVar X

/-- Global-functionality form directly extracted from the open expansion
schema. Parameters, as well as interpretations of relation symbols, vary. -/
theorem expandedSetZF_replacement_definable_total (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : (Language.setWithRelations E).DefinableRel R) (hTotal : ∀ x : V, ∃! y : V, R x y)
    (X : V) : ∃ Y : V, ∀ y, y ∈ Y ↔ ∃ x ∈ X, R x y := by
  classical
  letI : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  letI : Structure.Eq (Language.setWithRelations E) V := setExpansion_standardEq hred
  letI : Structure.Mem (Language.setWithRelations E) V := setExpansion_standardMem hred
  obtain ⟨φ,hφ⟩ := hR
  let ψ := (Rew.rewriteMap φ.idxOfFVar) ▹ φ
  have h := expandedSetZF_models_open (s := s) (ExpandedSetZFSchema.replacement ψ) φ.enumarateFVar
  rw [replacementTemplate_instantiateExpanded] at h
  have hm : (∀ x : V, ∃! y : V, R x y) → ∀ D : V, ∃ Y : V, ∀ y, y ∈ Y ↔ ∃ x ∈ D, R x y := by
    simpa [Semiformula.Evalf,ψ,Semiformula.eval_rewriteMap,Matrix.constant_eq_singleton,Matrix.comp_vecCons',hφ.iff] using h
  exact hm hTotal X

/-- Replacement only needs uniqueness on the specified set X. Outside X
the defining relation is totalized by a single dummy value. -/
theorem expandedSetZF_replacement_definable (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (X : V) (R : V → V → Prop) (hR : (Language.setWithRelations E).DefinableRel R)
    (hUnique : ∀ x ∈ X, ∃! y : V, R x y) : ∃ Y : V, ∀ y, y ∈ Y ↔ ∃ x ∈ X, R x y := by
  classical
  letI : Structure.Eq (Language.setWithRelations E) V := setExpansion_standardEq hred
  letI : Structure.Mem (Language.setWithRelations E) V := setExpansion_standardMem hred
  let c : V := Classical.ofNonempty
  let S (x y : V) := (x ∈ X ∧ R x y) ∨ (x ∉ X ∧ y = c)
  have hS : (Language.setWithRelations E).DefinableRel S := by
    letI := hR
    unfold S
    definability
  have hTotal (x : V) : ∃! y, S x y := by
    by_cases hx : x ∈ X
    · simpa [S,hx] using hUnique x hx
    · simp [S,hx]
  obtain ⟨Y,hY⟩ := expandedSetZF_replacement_definable_total hred S hS hTotal X
  exact ⟨Y,fun y ↦ (hY y).trans (exists_congr fun x ↦ and_congr_right fun hx ↦ by simp [S,hx])⟩

end LO.FirstOrder.SetTheory
