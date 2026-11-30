module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicBodyReindexing
public import Foundation.FirstOrder.SetTheory.InternalGodelRelationalEnumerationTemplates
public import Foundation.FirstOrder.SetTheory.InternalGodelPermutationPresentations
public import Foundation.FirstOrder.SetTheory.InternalGodelProductPresentations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Identity on a fixed fresh prefix, not the reversed binary composition
map. The native tail is absent from this finite argument map. -/
noncomputable def internalSetComponentArgumentMap (r : ℕ) : V :=
  internalSetFiniteTupleMap (fun i : Fin r ↦ internalSetBvar (i.val : V))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetComponentArgumentMap_mem_function (r : ℕ) {X n : V}
    (hn : n ∈ (ω : V)) :
    internalSetComponentArgumentMap r ∈
      internalSetTerms X (internalSetNativeContext r n) ^ (r : V) := by
  apply (internalSetFiniteTupleMap_mem_function_iff _ _).mpr
  intro i
  exact mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega hn r,internalSetNativeContext_prefixIndex hn i⟩)

/-- Compile the supplied output body on the fresh components, then erase
those components from the continuation. No body is chosen from a semantic
existence theorem. Ordinary free names are left unchanged. -/
noncomputable def internalSetComponentBody (r : ℕ)
    (B : V → V → V → V → V) (X n p : V) : V :=
  B X (internalSetNativeContext r n) (internalSetComponentArgumentMap r)
    (internalSetBoundedBodyLift r X n p)

instance internalSetComponentBody.definable (r : ℕ)
    (B : V → V → V → V → V) [ℒₛₑₜ-function₄[V] B] :
    ℒₛₑₜ-function₃[V] (internalSetComponentBody r B) := by
  letI := internalSetNativeContext_function_definable (V := V) r
  letI := internalSetBoundedBodyLift_function_definable (V := V) r
  unfold internalSetComponentBody
  exact Language.DefinableFunction₄.comp (F := B) (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalSetNativeContext r) (.projection 1))
    (.const _) (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift r)
      (.projection 0) (.projection 1) (.projection 2))

theorem internalSetComponentBody_bounded {r : ℕ} {F : V → V}
    {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B) {X n p : V}
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext r n)
      (internalSetComponentBody r B X n p) :=
  hB.bounded (internalSetComponentArgumentMap_mem_function r hn)
    (internalSetBoundedBodyLift_bounded hn hp r)

theorem eval_internalSetComponentBody {r : ℕ} {F : V → V}
    {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B)
    {M X n p ε v : V} (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (w : Fin r → V) (hw : ∀ i, w i ∈ M) :
    InternalSetEval M X ε (internalAssignmentPrefix M n w v)
      (internalSetComponentBody r B X n p) ↔
      InternalSetEval M X ε (assignmentPrepend M n (F (quoteNativeTuple w)) v) p := by
  have ht := internalSetComponentArgumentMap_mem_function (X := X) r hv.1
  have hLift := internalSetBoundedBodyLift_bounded hv.1 hp r
  have hPref := internalAssignmentPrefix_valid hv hw
  have h := hB.eval ht hLift hM hC hε hPref
  have hTerms : ∀ i : Fin r,
      IsInternalSetTerm X (internalSetNativeContext r n) (internalSetBvar (i.val : V)) :=
    fun i ↦ isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hv.1 r,internalSetNativeContext_prefixIndex hv.1 i⟩
  have he : internalSetSubstitutionValues M ε (internalAssignmentPrefix M n w v)
      (internalSetComponentArgumentMap r) = quoteNativeTuple w := by
    change internalSetSubstitutionValues M ε (internalAssignmentPrefix M n w v)
      (quoteNativeTuple (fun i : Fin r ↦ internalSetBvar (i.val : V))) = _
    rw [internalSetSubstitutionValues_quoteNativeTuple _ hTerms hε hPref]
    congr 1
    funext i
    rw [internalSetTermValue_bvar,internalAssignmentPrefix_value hv hw]
  rw [he] at h
  have hz := hB.value_mem M _ hM hC (quoteNativeTuple_mem_function w hw)
  exact h.trans (internalSetEval_boundedBodyLift hp.formula hε hv hz hw)

private theorem component_pair_eval {g : V → V → V}
    {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ g (w ‘ (0 : V)) (w ‘ (1 : V))) B)
    {M X n p ε v x y : V} (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) (hx : x ∈ M) (hy : y ∈ M) :
    InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y] v)
      (internalSetComponentBody 2 B X n p) ↔
      InternalSetEval M X ε (assignmentPrepend M n (g x y) v) p := by
  have hw : ∀ i : Fin 2, (![x,y] : Fin 2 → V) i ∈ M :=
    Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))
  have h := eval_internalSetComponentBody hB hp hM hC hε hv ![x,y] hw
  have h0 : (quoteNativeTuple ![x,y]) ‘ (0 : V) = x := quoteNativeTuple_value ![x,y] 0
  have h1 : (quoteNativeTuple ![x,y]) ‘ (1 : V) = y := quoteNativeTuple_value ![x,y] 1
  simpa only [h0,h1] using h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem component_closed_pair {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x,y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x,y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton,pair_eq_doubleton]
    rfl
  exact he ▸ h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem component_pair_members {M x y : V}
    (hM : IsTransitive M) (hxy : (⟨x,y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hd : doubleton x y ∈ (⟨x,y⟩ₖ : V) := by simp [kpair,← pair_eq_doubleton]
  have hD := hM.transitive _ hxy _ hd
  exact ⟨hM.transitive _ hD _ (by simp),hM.transitive _ hD _ (by simp)⟩

/-- ProductRows already presents [x,y]. The ordinary pair body is used,
not the swapped pair body and not the reversed composition argument map. -/
noncomputable def internalGodelProdEnumeration (X n t p : V) : V :=
  internalGodelProductRowsEnumeration X n t
    (internalSetComponentBody 2 internalGodelKPairBody X n p)

instance internalGodelProdEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelProdEnumeration := by
  unfold internalGodelProdEnumeration
  exact Language.DefinableFunction₄.comp (F := internalGodelProductRowsEnumeration)
    (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₃.comp (F := internalSetComponentBody 2 internalGodelKPairBody)
      (.projection 0) (.projection 1) (.projection 3))

theorem internalGodelProdEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ (w ‘ (0 : V)) ×ˢ (w ‘ (1 : V))) internalGodelProdEnumeration := by
  refine ⟨internalGodelProdPresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
    exact internalGodelProductRowsEnumeration_bounded ht
      (internalSetComponentBody_bounded internalGodelKPairBody_deterministic ht0.1 hp)
  · intro X n t p ht hp M ε v hM hC hε hv
    have hb := internalSetComponentBody_bounded internalGodelKPairBody_deterministic hv.1 hp
    unfold internalGodelProdEnumeration
    rw [eval_internalGodelProductRowsEnumeration ht hb hε hv]
    constructor
    · rintro ⟨x,hx,hxt,y,hy,hyt,hp'⟩
      exact ⟨⟨x,y⟩ₖ,component_closed_pair hC hx hy,kpair_mem_iff.mpr ⟨hxt,hyt⟩,
        (component_pair_eval internalGodelKPairBody_deterministic hp hM hC hε hv hx hy).mp hp'⟩
    · rintro ⟨a,_ha,ha,hpa⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ha
      have hw := internalSetSubstitutionValues_mem_function ht hε hv
      have hxM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V)))) _ hx
      have hyM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V)))) _ hy
      exact ⟨x,hxM,hx,y,hyM,hy,
        (component_pair_eval internalGodelKPairBody_deterministic hp hM hC hε hv hxM hyM).mpr hpa⟩

/-- Only genuine input pairs are enumerated. Reversal occurs once, in
the supplied swapped-pair output body. -/
noncomputable def internalGodelInverseEnumeration (X n t p : V) : V :=
  internalSetPairRowsEnumeration X n (t ‘ (0 : V))
    (internalSetComponentBody 2 internalGodelSwappedPairBody X n p)

instance internalGodelInverseEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelInverseEnumeration := by
  unfold internalGodelInverseEnumeration
  exact Language.DefinableFunction₄.comp (F := internalSetPairRowsEnumeration)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₃.comp (F := internalSetComponentBody 2 internalGodelSwappedPairBody)
      (.projection 0) (.projection 1) (.projection 3))

theorem internalGodelInverseEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ inverse (w ‘ (0 : V))) internalGodelInverseEnumeration := by
  refine ⟨internalGodelInversePresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    exact internalSetPairRowsEnumeration_bounded ht0
      (internalSetComponentBody_bounded internalGodelSwappedPairBody_deterministic ht0.1 hp)
  · intro X n t p ht hp M ε v hM hC hε hv
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    have hb := internalSetComponentBody_bounded internalGodelSwappedPairBody_deterministic hv.1 hp
    unfold internalGodelInverseEnumeration
    rw [eval_internalSetPairRowsEnumeration ht0 hb hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈ inverse ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨x,hx,y,hy,hxy,hp'⟩
      exact ⟨⟨y,x⟩ₖ,component_closed_pair hC hy hx,mem_inverse_iff.mpr ⟨x,y,hxy,rfl⟩,
        (component_pair_eval (g := fun x y : V ↦ (⟨y,x⟩ₖ : V))
          (B := internalGodelSwappedPairBody) internalGodelSwappedPairBody_deterministic hp hM hC hε hv hx hy).mp hp'⟩
    · rintro ⟨a,_ha,ha,hpa⟩
      obtain ⟨x,y,hxy,rfl⟩ := mem_inverse_iff.mp ha
      obtain ⟨hx,hy⟩ := component_pair_members hM (hM.transitive _ (ht0.value_mem hε hv) _ hxy)
      exact ⟨x,hx,y,hy,hxy,
        (component_pair_eval (g := fun x y : V ↦ (⟨y,x⟩ₖ : V))
          (B := internalGodelSwappedPairBody) internalGodelSwappedPairBody_deterministic hp hM hC hε hv hx hy).mpr hpa⟩

private noncomputable def componentTripleOutput (cycle : Bool) (x y z : V) : V :=
  if cycle then ⟨⟨z,x⟩ₖ,y⟩ₖ else ⟨⟨x,z⟩ₖ,y⟩ₖ

noncomputable def internalGodelTriplePermutationBody (cycle : Bool) : V → V → V → V → V :=
  if cycle then internalGodelTripleCycleBody else internalGodelTripleSwapBody

private theorem componentTripleBody_deterministic (cycle : Bool) :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ componentTripleOutput cycle (w ‘ (0 : V)) (w ‘ (1 : V)) (w ‘ (2 : V)))
      (internalGodelTriplePermutationBody cycle) := by
  cases cycle
  · exact internalGodelTripleSwapBody_deterministic
  · exact internalGodelTripleCycleBody_deterministic

/-- TripleRows already removes its temporary pair slot and presents
[x,y,z]. Only the chosen output permutation remains to be applied. -/
noncomputable def internalGodelTriplePermutationEnumeration (cycle : Bool) (X n t p : V) : V :=
  internalSetTripleRowsEnumeration X n (t ‘ (0 : V))
    (internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle) X n p)

instance internalGodelTriplePermutationEnumeration.definable (cycle : Bool) :
    ℒₛₑₜ-function₄[V] (internalGodelTriplePermutationEnumeration cycle) := by
  haveI : ℒₛₑₜ-function₄[V] (internalGodelTriplePermutationBody (V := V) cycle) := by
    cases cycle
    · change ℒₛₑₜ-function₄[V] internalGodelTripleSwapBody
      infer_instance
    · change ℒₛₑₜ-function₄[V] internalGodelTripleCycleBody
      infer_instance
  unfold internalGodelTriplePermutationEnumeration
  exact Language.DefinableFunction₄.comp (F := internalSetTripleRowsEnumeration)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₃.comp (F := internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle))
      (.projection 0) (.projection 1) (.projection 3))

theorem internalGodelTriplePermutationEnumeration_deterministic (cycle : Bool) :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ if cycle then tripleCycle (w ‘ (0 : V)) else tripleSwap (w ‘ (0 : V)))
      (internalGodelTriplePermutationEnumeration cycle) := by
  have hB := componentTripleBody_deterministic (V := V) cycle
  refine ⟨(internalGodelTriplePermutationPresentation cycle).value_mem,?_,?_⟩
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    exact internalSetTripleRowsEnumeration_bounded ht0
      (internalSetComponentBody_bounded (r := 3) hB ht0.1 hp)
  · intro X n t p ht hp M ε v hM hC hε hv
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    have hb := internalSetComponentBody_bounded (r := 3) hB hv.1 hp
    have heBody (x y z : V) (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x,y,z] v)
          (internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle) X n p) ↔
        InternalSetEval M X ε
          (assignmentPrepend M n (componentTripleOutput cycle x y z) v) p := by
      have hw : ∀ i : Fin 3, (![x,y,z] : Fin 3 → V) i ∈ M :=
        Fin.cases hx (Fin.cases hy (Fin.cases hz (fun i ↦ Fin.elim0 i)))
      have h := eval_internalSetComponentBody hB hp hM hC hε hv ![x,y,z] hw
      have h0 : (quoteNativeTuple ![x,y,z]) ‘ (0 : V) = x := quoteNativeTuple_value ![x,y,z] 0
      have h1 : (quoteNativeTuple ![x,y,z]) ‘ (1 : V) = y := quoteNativeTuple_value ![x,y,z] 1
      have h2 : (quoteNativeTuple ![x,y,z]) ‘ (2 : V) = z := quoteNativeTuple_value ![x,y,z] 2
      simpa only [h0,h1,h2] using h
    unfold internalGodelTriplePermutationEnumeration
    rw [eval_internalSetTripleRowsEnumeration ht0 hb hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈
      (if cycle then tripleCycle ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))
       else tripleSwap ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨x,hx,y,hy,z,hz,hxyz,hp'⟩
      have ho : componentTripleOutput cycle x y z ∈ M := by
        cases cycle
        · exact component_closed_pair hC (component_closed_pair hC hx hz) hy
        · exact component_closed_pair hC (component_closed_pair hC hz hx) hy
      refine ⟨componentTripleOutput cycle x y z,ho,?_,(heBody x y z hx hy hz).mp hp'⟩
      cases cycle
      · exact mem_tripleSwap_iff.mpr ⟨x,y,z,hxyz,rfl⟩
      · exact mem_tripleCycle_iff.mpr ⟨x,y,z,hxyz,rfl⟩
    · rintro ⟨a,_ha,ha,hpa⟩
      have hData : ∃ x y z, (⟨⟨x,y⟩ₖ,z⟩ₖ : V) ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          a = componentTripleOutput cycle x y z := by
        cases cycle
        · exact mem_tripleSwap_iff.mp ha
        · exact mem_tripleCycle_iff.mp ha
      obtain ⟨x,y,z,hxyz,rfl⟩ := hData
      obtain ⟨hxy,hz⟩ := component_pair_members hM (hM.transitive _ (ht0.value_mem hε hv) _ hxyz)
      obtain ⟨hx,hy⟩ := component_pair_members hM hxy
      exact ⟨x,hx,y,hy,z,hz,hxyz,(heBody x y z hx hy hz).mpr hpa⟩

noncomputable def internalGodelTripleCycleEnumeration : V → V → V → V → V :=
  internalGodelTriplePermutationEnumeration true

noncomputable def internalGodelTripleSwapEnumeration : V → V → V → V → V :=
  internalGodelTriplePermutationEnumeration false

instance internalGodelTripleCycleEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelTripleCycleEnumeration := by
  unfold internalGodelTripleCycleEnumeration
  infer_instance

instance internalGodelTripleSwapEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelTripleSwapEnumeration := by
  unfold internalGodelTripleSwapEnumeration
  infer_instance

theorem internalGodelTripleCycleEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ tripleCycle (w ‘ (0 : V))) internalGodelTripleCycleEnumeration :=
  internalGodelTriplePermutationEnumeration_deterministic true

theorem internalGodelTripleSwapEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ tripleSwap (w ‘ (0 : V))) internalGodelTripleSwapEnumeration :=
  internalGodelTriplePermutationEnumeration_deterministic false

/-- Output grammar gives HF from pointwise HF names. This is not the
existence of a finite production certificate for the enumerator. -/
theorem internalSetDeterministicEnumerator_output_mem_cumulativeHierarchy_omega
    {k : V} {F : V → V} {E : V → V → V → V → V}
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (hE.bounded ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

end LO.FirstOrder.SetTheory
