module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankMarkerCertificate
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContext
public import Foundation.FirstOrder.SetTheory.InternalSetHFCodeNameRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

/-- Applying an interpreted matrix to native open terms agrees literally with
the predicate-call convention (identity versus empty free-name environment). -/
theorem ruleInstance_quoteNativeTuple {n : ℕ} (φ : Semisentence L n) (b : Fin n → V)
    (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    I.ruleInstance (quoteNativeTuple b) φ = internalSetPredicateCall ω 0 (I.value (φ : SyntacticSemiformula L n)) b := by
  have ht i := mem_internalSetTerms.mpr (hb i)
  unfold ruleInstance internalSetPredicateCall
  rw [quoteNativeTuple_eq_quoteInternalAssignment b ht]
  exact internalSetSubst_eq_of_agree (I.value_semisentence_formula φ) zero_mem_ω zero_mem_ω
    (quoteInternalAssignment_valid b ht).2 (quoteInternalAssignment_valid b ht).2 internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty _).2 (empty_subset _) (subset_refl _) (fun _ _ ↦ rfl) (fun _ h ↦ (not_mem_empty h).elim)

/-- Instantiate any atomic slot on arbitrary projections of a supplied native
tuple. There is no need for its entries to quote external variable labels. -/
theorem ruleInstance_rel_projections {n k : ℕ} (a : L.Rel k) (j : Fin k → Fin n)
    (b : Fin n → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    I.ruleInstance (quoteNativeTuple b) (.rel a (fun i ↦ .bvar (j i))) =
      internalSetPredicateCall ω 0 (I.body a) (fun i ↦ b (j i)) := by
  let B := quoteNativeTuple b
  have ht i := mem_internalSetTerms.mpr (hb i)
  change internalSetSubstAt ω 0 B internalSetFreeIdentityMap 0 (internalSetPredicateCall ω (n : V)
    (I.body a) (fun i ↦ internalSetBvar ((j i).val : V))) = _
  apply internalSetSubstAt_predicateCall (I.typed a) (ofNat_mem_ω n) zero_mem_ω
    (by simp) zero_mem_ω (fun i ↦ isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n,(mem_natCast_iff_exists_fin n _).mpr ⟨j i,rfl⟩⟩)
    (fun i ↦ hb (j i))
  · simpa only [internalSetSubstBoundAt_zero,internalSetSubstContextAt_zero] using quoteNativeTuple_mem_function b ht
  · simpa only [internalSetSubstFreeAt_zero,internalSetSubstContextAt_zero] using (internalSetFreeIdentityMap_mem_function (V := V))
  · intro i
    simp only [internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,internalSetTermSubst_bvar]
    exact quoteNativeTuple_value b (j i)
end NativeSetRelationAssignment

theorem internalSetPredicateCall_singleton_eq_syntacticSubst {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) 0 t) :
    internalSetPredicateCall (ω : V) 0 p ![t] = internalSetSyntacticSubst t p := by
  have hv (i : Fin 1) : (![t] : Fin 1 → V) i ∈ internalSetTerms (ω : V) 0 := by simpa using mem_internalSetTerms.mpr ht
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω (quoteInternalAssignment_valid _ hv).2
    (internalSetBoundSingletonMap_mem_function ht) (IsInternalAssignment.empty _).2 internalSetFreeIdentityMap_mem_function
    (subset_refl _) (empty_subset _)
  · intro i hi
    obtain ⟨z,rfl⟩ := (mem_natCast_iff_exists_fin 1 i).mp hi
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact (quoteInternalAssignment_value _ hv (0 : Fin 1)).trans (internalSetBoundSingletonMap_value t).symm
  · exact fun _ h ↦ (not_mem_empty h).elim

local notation "Lₘ" => Language.setWithRelations RankMarkerSlots

/-- An agreement proof in the given sequent and a proof of the name at a
particular open term yield the marker at that very term in the same context.
The following-marker slot is unused and can have an arbitrary code. -/
theorem nativeRankMarkerAgree_context {T Γ M F N ε a : V}
    (hm : IsInternalSetFormula (∅ : V) (2 : V) M) (hf : IsInternalSetFormula (∅ : V) (2 : V) F)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) N)
    (hε : IsInternalSetTerm (ω : V) (0 : V) ε) (ha : IsInternalSetTerm (ω : V) (0 : V) a)
    (hAgree : InternalSetTaitProvable T (insert ((nativeSetExpansion (rankMarkerBodies M F N)
      (rankMarkerBodies_typed hm hf hn)).value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula Lₘ)) Γ))
    (hName : InternalSetTaitProvable T (insert (internalSetSyntacticSubst a N) Γ)) :
    InternalSetTaitProvable T (insert (internalSetPredicateCall ω 0 M ![ε,a]) Γ) := by
  let I := nativeSetExpansion (rankMarkerBodies M F N) (rankMarkerBodies_typed hm hf hn)
  let j : Fin 2 → Fin 2 := ![1,0]
  let l : Fin 1 → Fin 2 := ![0]
  let m : (Language.setWithRelations RankMarkerSlots).Rel 2 := .inr (.inl (.inl ⟨rfl⟩))
  let u : (Language.setWithRelations RankMarkerSlots).Rel 1 := .inr (.inr ⟨rfl⟩)
  let P : Semisentence Lₘ 2 := .rel m (fun i ↦ .bvar (j i))
  let Q : Semisentence Lₘ 2 := .rel u (fun i ↦ .bvar (l i))
  let b : Fin 2 → V := ![a,ε]
  have hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i) := by simpa [b,Fin.forall_fin_succ] using And.intro ha hε
  have H := I.apply_ruleInstance ((P ➝ Q) ⋏ (Q ➝ P)) (b := quoteNativeTuple b) (Γ := Γ) (T := T)
    hAgree (quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (hb i)))
  rw [I.ruleInstance_and] at H
  have hImp := H.and_elim_right_context
  rw [I.ruleInstance_imp] at hImp
  have hP := I.ruleInstance_rel_projections m j b hb
  have hQ := I.ruleInstance_rel_projections u l b hb
  have hJ : (fun i ↦ b (j i)) = ![ε,a] := Matrix.fun_eq_vec_two
  have hL : (fun i ↦ b (l i)) = ![a] := Matrix.fun_eq_vec_one
  change I.ruleInstance (quoteNativeTuple b) P = internalSetPredicateCall ω 0 M _ at hP
  change I.ruleInstance (quoteNativeTuple b) Q = internalSetPredicateCall ω 0 N _ at hQ
  rw [hJ] at hP
  rw [hL,internalSetPredicateCall_singleton_eq_syntacticSubst hn ha] at hQ
  rw [hP,hQ] at hImp
  exact hImp.modusPonens_context hName

theorem HasRankMarkerCertificate.context {R k Γ ε a : V} (h : HasRankMarkerCertificate R k)
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (ha : IsInternalSetTerm (ω : V) 0 a)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst a (internalSetCodeName k)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetPredicateCall ω 0
      (schematicPredicateStep rankTaggedRank R) ![ε,a]) Γ) := by
  have hm := schematicPredicateStep_typed rankTaggedRank hR
  have hs := (hasRankMarkerCertificate_iff hR hm).mp h
  have hΓ : IsInternalSetSequent Γ := hName.sequent.subset (by intro x hx; simp [hx])
  have hOpen := isInternalSetSequent_singleton_iff.mp hs.sequent
  have hc := hs.weaken (hΓ.insert hOpen) (by intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  exact nativeRankMarkerAgree_context hm hm (internalSetCodeName_formula k) hε ha hc hName

theorem HasRankMarkerCertificate.context_hf {R k Γ ε a c : V} (h : HasRankMarkerCertificate R k)
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (hk : k ∈ (ω : V)) (hc : internalSetHFDecode c = k)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (ha : IsInternalSetTerm (ω : V) 0 a)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst a (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetPredicateCall ω 0
      (schematicPredicateStep rankTaggedRank R) ![ε,a]) Γ) :=
  h.context hR hε ha ((internalSetZFNameImp_hfName_codeName_of_nat hk hc).of_instance ha hName)

theorem HasRankMarkerCertificate.ruleInstance_context_hf {R k Γ ε a c : V} (h : HasRankMarkerCertificate R k)
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (hk : k ∈ (ω : V)) (hc : internalSetHFDecode c = k)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (ha : IsInternalSetTerm (ω : V) 0 a)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst a (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple ![ε,a]) rankTaggedRank) Γ) := by
  rw [(nativeSetPredicateExpansion hR).ruleInstance_quoteNativeTuple _ _ (by simpa [Fin.forall_fin_succ] using And.intro hε ha)]
  simpa only [schematicPredicateStep_eq _ hR] using h.context_hf hR hk hc hε ha hName

end LO.FirstOrder.SetTheory
