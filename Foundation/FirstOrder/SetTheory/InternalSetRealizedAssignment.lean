module

public import Foundation.FirstOrder.SetTheory.ConstructibleNamedNodeReplay
public import Foundation.FirstOrder.SetTheory.ConstructibleRankMarkerContext
public import Foundation.FirstOrder.SetTheory.InternalSetBinderAssignmentReplay
public import Foundation.FirstOrder.SetTheory.InternalSetNamedTermReplay
public import Foundation.FirstOrder.SetTheory.InternalSetRankMarkerName

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

namespace RealizedAssignment

def readBody : Semisentence ℒₛₑₜ 3 := f“z x v. z ∈ !domain.dfn v ∧ !value.dfn x v z”

/-- A genuine universally quantified object-language certificate: an index name
may first become provable after this derivation is shifted or weakened. -/
def test (N : Semisentence L 1) : Semisentence L 2 :=
  ∀⁰ ((N ⇜ ![#0]) ➝ readBody.lMap ι)

def proj {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence L n) : Semisentence L m :=
  Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ

def guard : Semisentence L 5 := proj ![0,1,2,3] (nativeBinderAssignmentGuard.lMap ι)
def head : Semisentence L 5 := proj ![2,3] (test (isEmpty.lMap ι))
def old : Semisentence L 5 := proj ![4,1] (test rankMarkerNumeral)
def tail : Semisentence L 5 := proj ![4,3] (test rankMarkerCanonicalNumeralSucc)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

section Semantics
variable [s : Structure L V] (hr : s.lMap ι = standardStructure V)
include hr

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_test (N : Semisentence L 1) (e : Fin 2 → V) :
    Semiformula.Eval s e Empty.elim (test N) ↔
      ∀ z : V, Semiformula.Eval s ![z] Empty.elim N → z ∈ domain (e 1) ∧ e 0 = (e 1) ‘ z := by
  have hB (f : Fin 3 → V) : V ⊧/f readBody ↔ f 0 ∈ domain (f 2) ∧ f 1 = (f 2) ‘ (f 0) := by simp [readBody]
  simp [test,Semiformula.eval_lMap,hr,hB,Matrix.constant_eq_singleton]

end Semantics

theorem expanded_rules :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀⁰* (guard ➝ (head ⋏ (old ➝ tail))) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have hs (e : Fin 2 → M) : M ⊧/e isSucc ↔ e 0 = succ (e 1) := by
    rw [val_isSucc_iff]
    exact ⟨fun h ↦ mem_ext_iff.mpr fun x ↦ (h x).trans mem_succ_iff.symm,fun h x ↦ h ▸ mem_succ_iff⟩
  simp only [models_iff,Semiformula.eval_allClosure]
  intro e
  have projEval {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence L n) (w : Fin m → M) :
      Semiformula.Eval s w Empty.elim (proj σ φ) ↔ Semiformula.Eval s (w ∘ σ) Empty.elim φ :=
    Semiformula.eval_substs _ _
  have hG (f : Fin 4 → M) : M ⊧/f nativeBinderAssignmentGuard ↔
      f 0 ∈ (ω : M) ∧ f 1 ∈ range (f 1) ^ (f 0) ∧ f 3 = internalSetIntrinsicPrepend (f 2) (f 1) := by
    simp [nativeBinderAssignmentGuard]
  have hE (f : Fin 1 → M) : M ⊧/f isEmpty ↔ f 0 = ∅ := by simp [isEmpty_iff_eq_empty]
  simp [guard,head,old,tail,projEval,eval_test hr,Semiformula.eval_lMap,
    hr,hG,hE,eval_canonicalRankMarkerSucc hr,rankMarkerNumeralSucc,hs]
  intro hn hv hq
  let A := insert (e 2) (range (e 1))
  have ht : IsInternalAssignment A (e 0) (e 1) :=
    ⟨hn,mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  have hw : e 2 ∈ A := mem_insert.mpr (.inl rfl)
  rw [hq,internalSetIntrinsicPrepend_eq ht hw,domain_eq_of_mem_function (ht.prepend hw).2,
    domain_eq_of_mem_function hv]
  letI := IsOrdinal.nat hn
  constructor
  · exact ⟨IsOrdinal.empty_mem_iff_nonempty.mpr ⟨_,mem_succ_self _⟩,by simpa only [zero_def] using (assignmentPrepend_zero ht hw).symm⟩
  · intro h z a ha hz
    obtain ⟨hi,hv'⟩ := h a (by simpa only [Matrix.constant_eq_singleton] using ha)
    subst z
    letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
    exact ⟨mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi)),hv'.trans (assignmentPrepend_succ ht hw hi).symm⟩

/-- The raw uniform native matrix. Only the label name varies with the
internal index; no external coding/decoding of its numeral is involved. -/
noncomputable def matrix (name : V) : V :=
  internalSetAll (internalSetImp (internalSetClosedBoundRename (fun _ : Fin 1 ↦ (0 : Fin 3)) name)
    (quoteSetSemisentence readBody))

theorem value_test (P : {r : ℕ} → RankMarkerSlots r → V)
    (hP : ∀ {r} (i : RankMarkerSlots r), IsInternalSetFormula (∅ : V) (r : V) (P i))
    (N : Semisentence L 1) :
    let I := nativeSetExpansion P hP
    I.value (test N : SyntacticSemiformula L 2) = matrix (I.value (N : SyntacticSemiformula L 1)) := by
  let I := nativeSetExpansion P hP
  let u : Fin 1 → ClosedSemiterm L 3 := ![#0]
  have hU : I.value ((N ⇜ u : Semisentence L 3) : SyntacticSemiformula L 3) =
      internalSetClosedBoundRename (fun _ : Fin 1 ↦ (0 : Fin 3)) (I.value (N : SyntacticSemiformula L 1)) := by
    rw [I.value_closed_application]
    apply (congrArg (internalSetPredicateCall (ω : V) (3 : V) _) ?_).trans
      (internalSetPredicateCall_boundIndices (fun _ : Fin 1 ↦ (0 : Fin 3)) (I.value_semisentence_formula N))
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  let B := readBody.lMap ι
  have hB : I.value (Rew.emb ▹ B) = quoteSetSemisentence readBody := nativeSetExpansion_value_pure_closed P hP readBody
  change I.value (Rew.emb ▹ (∀⁰ ((N ⇜ u) ➝ B))) = _
  simp only [Rewriting.app_all,Rew.q_emb,LogicalConnective.HomClass.map_imply]
  change internalSetAll (internalSetOr (I.value (∼(Rew.emb ▹ (N ⇜ u)))) (I.value (Rew.emb ▹ B))) = _
  rw [I.value_neg,hU,hB]
  rfl

noncomputable def entry (i out v : V) : V :=
  internalSetSubst (ω : V) 0 (quoteNativeTuple ![out,v]) internalSetFreeIdentityMap (matrix (internalSetCodeName i))

instance matrix.definable : ℒₛₑₜ-function₁[V] matrix :=
  Language.DefinableFunction₁.comp (F := internalSetAll)
    (Language.DefinableFunction₂.comp (F := internalSetImp)
      (Language.DefinableFunction₁.comp (F := internalSetClosedBoundRename (fun _ : Fin 1 ↦ (0 : Fin 3))) (.projection 0))
      (.const (quoteSetSemisentence readBody)))

instance entry.definable : ℒₛₑₜ-function₃[V] entry := by
  refine Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const 0)
    ?_ (.const internalSetFreeIdentityMap)
    (Language.DefinableFunction₁.comp (F := matrix) (Language.DefinableFunction₁.comp (F := internalSetCodeName) (.projection 0)))
  exact quoteNativeTuple_function_definable _ (fun j ↦ Fin.cases (.projection 1)
    (fun k ↦ Fin.cases (.projection 2) (fun l ↦ l.elim0) k) j)

theorem ruleInstance_test (P : {r : ℕ} → RankMarkerSlots r → V)
    (hP : ∀ {r} (j : RankMarkerSlots r), IsInternalSetFormula (∅ : V) (r : V) (P j))
    (N : Semisentence L 1) {i out v : V}
    (hn : (nativeSetExpansion P hP).value (N : SyntacticSemiformula L 1) = internalSetCodeName i) :
    (nativeSetExpansion P hP).ruleInstance (quoteNativeTuple ![out,v]) (test N) = entry i out v := by
  unfold NativeSetRelationAssignment.ruleInstance entry
  rw [value_test P hP N,hn]

private noncomputable def dummy : V := quoteSetSemisentence (⊤ : Semisentence ℒₛₑₜ 2)

private theorem dummy_typed : IsInternalSetFormula (∅ : V) (2 : V) dummy :=
  isInternalSetFormula_quoteSetSemisentence _ (⊤ : Semisentence ℒₛₑₜ 2)

private noncomputable abbrev P (i : V) := @rankMarkerBodies V dummy dummy (internalSetCodeName i)

private theorem typed (i : V) {r : ℕ} (j : RankMarkerSlots r) :
    IsInternalSetFormula (∅ : V) (r : V) (P i j) :=
  rankMarkerBodies_typed dummy_typed dummy_typed (internalSetCodeName_formula i) j

private noncomputable abbrev interp (i : V) := nativeSetExpansion (P i) (typed i)

private theorem name_value (i : V) :
    (interp i).value (rankMarkerNumeral : SyntacticSemiformula L 1) = internalSetCodeName i := by
  change internalSetPredicateCall (ω : V) (1 : V) (internalSetCodeName i) _ = _
  apply (congrArg (internalSetPredicateCall (ω : V) (1 : V) _) ?_).trans
    (internalSetPredicateCall_boundIdentity (internalSetCodeName_formula i))
  funext a
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) a

private theorem project_tuple {n m : ℕ} (I : NativeSetRelationAssignment L V)
    (w : Fin m → V) (hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j)) (σ : Fin n → Fin m)
    (φ : Semisentence L n) :
    I.ruleInstance (quoteNativeTuple w) (proj σ φ) = I.ruleInstance (quoteNativeTuple (w ∘ σ)) φ := by
  apply I.ruleInstance_project σ φ (quoteNativeTuple_mem_function _ (fun j ↦ mem_internalSetTerms.mpr (hw j)))
    (quoteNativeTuple_mem_function _ (fun j ↦ mem_internalSetTerms.mpr (hw (σ j))))
  intro j
  rw [quoteNativeTuple_value,quoteNativeTuple_value]

private theorem replay {m : ℕ} (i : V) (φ : Semisentence L m)
    (hφ : (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀⁰* φ)
    (w : Fin m → V) (hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j)) {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert ((interp i).ruleInstance (quoteNativeTuple w) φ) Γ) := by
  have h := expandedSetZFTheory_replay (P i) (typed i) hφ
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  exact (interp i).apply_ruleInstance φ hc (quoteNativeTuple_mem_function _ (fun j ↦ mem_internalSetTerms.mpr (hw j)))

private theorem guard_entry_rules {i Γ : V} (hi : i ∈ (ω : V)) (w : Fin 5 → V)
    (hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![w 0,w 1,w 2,w 3]) nativeBinderAssignmentGuard) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry 0 (w 2) (w 3)) Γ) ∧
      (InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry i (w 4) (w 1)) Γ) →
        InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry (succ i) (w 4) (w 3)) Γ)) := by
  let I := interp i
  have hΓ := hg.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have h := replay i _ expanded_rules w hw hΓ
  change InternalSetTaitProvable _ (insert (I.ruleInstance _ (guard ➝ (head ⋏ (old ➝ tail)))) Γ) at h
  rw [I.ruleInstance_imp,I.ruleInstance_and,I.ruleInstance_imp] at h
  unfold guard head old tail at h
  rw [project_tuple I w hw,project_tuple I w hw,project_tuple I w hw,project_tuple I w hw] at h
  have hg' : w ∘ (![0,1,2,3] : Fin 4 → Fin 5) = ![w 0,w 1,w 2,w 3] := Matrix.fun_eq_vec_four
  have hh : w ∘ (![2,3] : Fin 2 → Fin 5) = ![w 2,w 3] := Matrix.fun_eq_vec_two
  have ho : w ∘ (![4,1] : Fin 2 → Fin 5) = ![w 4,w 1] := Matrix.fun_eq_vec_two
  have ht : w ∘ (![4,3] : Fin 2 → Fin 5) = ![w 4,w 3] := Matrix.fun_eq_vec_two
  have hzero : I.value (isEmpty.lMap ι : SyntacticSemiformula L 1) = internalSetCodeName 0 := by
    change I.value ((isEmpty.lMap ι : Semisentence L 1) : SyntacticSemiformula L 1) = internalSetCodeName (∅ : V)
    exact (nativeSetExpansion_value_pure_closed (P i) (typed i) isEmpty).trans internalSetCodeName_empty.symm
  have hsucc : I.value (rankMarkerCanonicalNumeralSucc : SyntacticSemiformula L 1) = internalSetCodeName (succ i) :=
    (rankMarker_value_canonicalNumeralSucc dummy_typed dummy_typed (internalSetCodeName_formula i)).trans (internalSetCodeName_succ hi).symm
  rw [hg',hh,ho,ht,nativeSetExpansion_ruleInstance_pure (P i) (typed i),
    ruleInstance_test (P i) (typed i) _ hzero,ruleInstance_test (P i) (typed i) _ (name_value i),
    ruleInstance_test (P i) (typed i) _ hsucc] at h
  have h' := h.modusPonens_context hg
  exact ⟨h'.and_elim_left_context,h'.and_elim_right_context.modusPonens_context⟩

def queried : Semisentence L 3 := .rel (.inr (.inr ⟨rfl⟩)) (fun _ ↦ #2)

private theorem expanded_lookup :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀⁰*
      (proj ![0,1] (test rankMarkerNumeral) ➝ (queried ➝ value.dfn.lMap ι)) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [models_iff,Semiformula.eval_allClosure]
  intro e
  have he (f : Fin 3 → M) : M ⊧/f value.dfn ↔ f 0 = (f 1) ‘ (f 2) := by simp
  have hpr : Semiformula.Eval s e Empty.elim (proj ![0,1] (test rankMarkerNumeral)) ↔
      Semiformula.Eval s (e ∘ ![0,1]) Empty.elim (test rankMarkerNumeral) := Semiformula.eval_substs _ _
  simp [hpr,eval_test hr,Semiformula.eval_lMap,hr,he]
  intro h hz
  apply (h (e 2) ?_).2
  simpa [queried,rankMarkerNumeral,Matrix.constant_eq_singleton] using hz

theorem lookup_hf {Γ i c out v z : V} (hi : i ∈ (ω : V)) (hc : internalSetHFDecode c = i)
    (hout : IsInternalSetTerm (ω : V) 0 out) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hz : IsInternalSetTerm (ω : V) 0 z)
    (hr : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry i out v) Γ))
    (hn : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst z (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![out,v,z] value.dfn) Γ) := by
  let I := interp i
  let w : Fin 3 → V := ![out,v,z]
  have hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j) := by simpa [w,Fin.forall_fin_succ] using And.intro hout (And.intro hv hz)
  have hΓ := hr.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have h := replay i _ expanded_lookup w hw hΓ
  change InternalSetTaitProvable _ (insert (I.ruleInstance _ (_ ➝ (queried ➝ _))) Γ) at h
  have hpr : w ∘ (![0,1] : Fin 2 → Fin 3) = ![out,v] := Matrix.fun_eq_vec_two
  have hq := I.ruleInstance_rel_projections (.inr (.inr ⟨rfl⟩) : (Language.setWithRelations RankMarkerSlots).Rel 1) (fun _ ↦ (2 : Fin 3)) w hw
  change I.ruleInstance (quoteNativeTuple w) queried = internalSetPredicateCall (ω : V) 0 (internalSetCodeName i) (fun _ : Fin 1 ↦ z) at hq
  rw [Matrix.constant_eq_singleton,internalSetPredicateCall_singleton_eq_syntacticSubst (internalSetCodeName_formula i) hz] at hq
  rw [I.ruleInstance_imp,I.ruleInstance_imp,project_tuple I w hw,hpr,ruleInstance_test (P i) (typed i) _ (name_value i),
    hq,nativeSetExpansion_ruleInstance_pure (P i) (typed i),quoteNativeTuple_eq_quoteInternalAssignment w (fun j ↦ mem_internalSetTerms.mpr (hw j))] at h
  exact (h.modusPonens_context hr).modusPonens_context ((internalSetZFNameImp_hfName_codeName_of_nat hi hc).of_instance hz hn)

theorem matrix_typed (i : V) : IsInternalSetFormula (∅ : V) (2 : V) (matrix (internalSetCodeName i)) := by
  have h := (interp i).value_semisentence_formula (test rankMarkerNumeral)
  rwa [value_test (P i) (typed i),name_value] at h

theorem shift_entry (i : V) {out v : V}
    (hout : IsInternalSetTerm (ω : V) 0 out) (hv : IsInternalSetTerm (ω : V) 0 v) :
    internalSetSyntacticShift (entry i out v) = entry i (internalSetTermFreeShift out) (internalSetTermFreeShift v) := by
  let w : Fin 2 → V := ![out,v]
  let w' : Fin 2 → V := ![internalSetTermFreeShift out,internalSetTermFreeShift v]
  have hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j) := by simpa [w,Fin.forall_fin_succ] using And.intro hout hv
  have hw' : ∀ j, IsInternalSetTerm (ω : V) 0 (w' j) := by simpa [w',Fin.forall_fin_succ] using And.intro hout.termFreeShift hv.termFreeShift
  have he : (fun j ↦ internalSetTermFreeShift (w j)) = w' := Matrix.fun_eq_vec_two
  unfold entry
  rw [quoteNativeTuple_eq_quoteInternalAssignment w (fun j ↦ mem_internalSetTerms.mpr (hw j)),
    quoteNativeTuple_eq_quoteInternalAssignment w' (fun j ↦ mem_internalSetTerms.mpr (hw' j)),
    internalSetSyntacticShift_subst_quote w (matrix_typed i) hw,he]

end RealizedAssignment

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The open term `v` realizes the actual native tuple `terms` in Γ.
Each named slot comes with a uniform proof, not an implication between
provability claims; in particular opening new index names is harmless. -/
def InternalSetRealizedAssignment (Γ n terms v : V) : Prop :=
  IsInternalSetSequent Γ ∧ n ∈ (ω : V) ∧ terms ∈ internalSetTerms (ω : V) (0 : V) ^ n ∧
    IsInternalSetTerm (ω : V) 0 v ∧ ∀ i ∈ n, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (RealizedAssignment.entry i (terms ‘ i) v) Γ)

namespace InternalSetRealizedAssignment
instance definable : ℒₛₑₜ-relation₄[V] InternalSetRealizedAssignment := by
  unfold InternalSetRealizedAssignment
  apply Language.Definable.and
  · exact Language.DefinablePred.comp (P := IsInternalSetSequent) (.projection 0)
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (P := IsInternalSetTerm) (.const (ω : V)) (.const 0) (.projection 3)
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  exact Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
    (Language.DefinableFunction₂.comp (F := insert)
      (Language.DefinableFunction₃.comp (F := RealizedAssignment.entry) (.projection 0)
        (Language.DefinableFunction₂.comp (F := value) (.projection 3) (.projection 0)) (.projection 4))
      (.projection 1))

variable {Γ Δ n b v : V}

theorem term (h : InternalSetRealizedAssignment Γ n b v) {i : V} (hi : i ∈ n) :
    IsInternalSetTerm (ω : V) 0 (b ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function h.2.2.1 _ (value_mem_range h.2.2.1 hi))

theorem empty (hΓ : IsInternalSetSequent Γ) (hv : IsInternalSetTerm (ω : V) 0 v) :
    InternalSetRealizedAssignment Γ 0 ∅ v :=
  ⟨hΓ,zero_mem_ω,(IsInternalAssignment.empty _).2,hv,fun _ h ↦ (not_mem_empty h).elim⟩

theorem weaken (h : InternalSetRealizedAssignment Γ n b v) (hΔ : IsInternalSetSequent Δ) (hsub : Γ ⊆ Δ) :
    InternalSetRealizedAssignment Δ n b v := by
  refine ⟨hΔ,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro i hi
  have H := h.2.2.2.2 i hi
  exact H.weaken (hΔ.insert (H.sequent.2 _ (by simp))) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (hsub x hx)))

theorem shift (h : InternalSetRealizedAssignment Γ n b v) :
    InternalSetRealizedAssignment (internalSetShiftSequent Γ) n (internalSetFreeShiftTuple b) (internalSetTermFreeShift v) := by
  refine ⟨h.1.shift,h.2.1,internalSetFreeShiftTuple_mem_function h.2.2.1,h.2.2.2.1.termFreeShift,?_⟩
  intro i hi
  have H := (h.2.2.2.2 i hi).shift
  rw [internalSetShiftSequent_insert,RealizedAssignment.shift_entry i (h.term hi) h.2.2.2.1] at H
  rwa [internalSetFreeShiftTuple_value h.2.2.1 hi]

theorem lookup_hf (h : InternalSetRealizedAssignment Γ n b v) {i c z : V} (hi : i ∈ n)
    (hc : internalSetHFDecode c = i) (hz : IsInternalSetTerm (ω : V) 0 z)
    (hn : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst z (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![b ‘ i,v,z] value.dfn) Γ) :=
  RealizedAssignment.lookup_hf (IsOrdinal.ω.transitive _ h.2.1 _ hi) hc (h.term hi) h.2.2.2.1 hz (h.2.2.2.2 i hi) hn

theorem prepend (h : InternalSetRealizedAssignment Γ n b v) {k w q : V}
    (hk : IsInternalSetTerm (ω : V) 0 k) (hw : IsInternalSetTerm (ω : V) 0 w) (hq : IsInternalSetTerm (ω : V) 0 q)
    (guard : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![k,v,w,q]) nativeBinderAssignmentGuard) Γ)) :
    InternalSetRealizedAssignment Γ (succ n) (internalSetBoundCons n w b) q := by
  refine ⟨h.1,ω_succ_closed h.2.1,internalSetBoundCons_mem_function h.2.1 h.2.2.1 hw,hq,?_⟩
  intro j hj
  rcases mem_ω_eq_zero_or_eq_succ (IsOrdinal.ω.transitive _ (ω_succ_closed h.2.1) _ hj) with rfl | ⟨i,hi,rfl⟩
  · rw [internalSetBoundCons_zero h.2.1 h.2.2.1 hw]
    have ht : ∀ t, IsInternalSetTerm (ω : V) 0 ((![k,v,w,q,w] : Fin 5 → V) t) := by
      simpa [Fin.forall_fin_succ] using And.intro hk ⟨h.2.2.2.1,hw,hq,hw⟩
    exact (RealizedAssignment.guard_entry_rules zero_mem_ω _ ht guard).1
  · have hin : i ∈ n := by
      rcases mem_succ_iff.mp hj with eq | lt
      · exact eq ▸ mem_succ_self i
      · exact (IsOrdinal.nat h.2.1).transitive _ lt _ (mem_succ_self i)
    rw [internalSetBoundCons_succ h.2.1 h.2.2.1 hw hin]
    have ht : ∀ t, IsInternalSetTerm (ω : V) 0 ((![k,v,w,q,b ‘ i] : Fin 5 → V) t) := by
      simpa [Fin.forall_fin_succ] using And.intro hk ⟨h.2.2.2.1,hw,hq,h.term hin⟩
    exact (RealizedAssignment.guard_entry_rules hi _ ht guard).2 (h.2.2.2.2 i hin)

/-- Standard eigenvariable convention: old free names are shifted, then the
fresh name zero is pushed before them. Extra side assumptions in Δ are allowed. -/
theorem eigen (h : InternalSetRealizedAssignment Γ n b v) (hΔ : IsInternalSetSequent Δ)
    (hsub : internalSetShiftSequent Γ ⊆ Δ) {k q : V}
    (hk : IsInternalSetTerm (ω : V) 0 k) (hq : IsInternalSetTerm (ω : V) 0 q)
    (guard : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![k,internalSetTermFreeShift v,internalSetFvar (0 : V),q]) nativeBinderAssignmentGuard) Δ)) :
    InternalSetRealizedAssignment Δ (succ n) (internalSetEigenTuple n b) q :=
  (h.shift.weaken hΔ hsub).prepend hk (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩) hq guard

end InternalSetRealizedAssignment
end LO.FirstOrder.SetTheory
