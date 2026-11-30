module

public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem supported_clause {C U n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate (∅ : V) C U)
    (hp : (⟨n,p⟩ₖ : V) ∈ C) : internalSetFormulaClauseWithSupport ∅ C n p U := by
  obtain ⟨m,_hm,q,_hq,he,h⟩ := hC _ hp
  obtain ⟨rfl,rfl⟩ := kpair_iff.mp he
  exact h

private theorem lookup_exists {C W H n p : V} (hH : H ∈ W ^ C)
    (hp : (⟨n,p⟩ₖ : V) ∈ C) :
    ∃ S ∈ W, NativeAssignmentTruthLookup H C n p S := by
  obtain ⟨S,hS,hRow⟩ := exists_of_mem_function hH _ hp
  exact ⟨S,hS,hp,hRow⟩

private theorem atomRead_iff (negative : Bool) {A n v r t u : V}
    (hv : IsInternalAssignment A n v)
    (ht : IsInternalSetTerm (∅ : V) n t) (hu : IsInternalSetTerm (∅ : V) n u) :
    NativeAssignmentTruthAtomRead negative r t u v A n ↔
      (if negative then ¬InternalSetAtomicTruth ∅ v r t u
        else InternalSetAtomicTruth ∅ v r t u) := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,_⟩
  · rcases hu.2 with ⟨j,hj,rfl⟩ | ⟨x,hx,_⟩
    · constructor
      · rintro ⟨k,_hk,l,_hl,x,_hx,y,_hy,ht,hu,hkx,hly,hTruth⟩
        have hik : i = k := internalSetBvar_inj.mp ht
        have hjl : j = l := internalSetBvar_inj.mp hu
        subst k
        subst l
        simpa only [InternalSetAtomicTruth,internalSetTermValue_bvar,
          value_eq_of_kpair_mem hv.2 hkx,value_eq_of_kpair_mem hv.2 hly] using hTruth
      · intro hTruth
        obtain ⟨x,hx,hix⟩ := exists_of_mem_function hv.2 i hi
        obtain ⟨y,hy,hjy⟩ := exists_of_mem_function hv.2 j hj
        refine ⟨i,hi,j,hj,x,hx,y,hy,rfl,rfl,hix,hjy,?_⟩
        simpa only [InternalSetAtomicTruth,internalSetTermValue_bvar,
          value_eq_of_kpair_mem hv.2 hix,value_eq_of_kpair_mem hv.2 hjy] using hTruth
    · exact (not_mem_empty hx).elim
  · exact (not_mem_empty hx).elim

private theorem clause_rel (A C U T W H n v r t u : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetRel r t u) v ↔
      r ∈ U ∧ t ∈ U ∧ u ∈ U ∧ NativeAssignmentTruthAtomRead false r t u v A n := by
  simp [NativeAssignmentTruthClause,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

private theorem clause_nrel (A C U T W H n v r t u : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetNRel r t u) v ↔
      r ∈ U ∧ t ∈ U ∧ u ∈ U ∧ NativeAssignmentTruthAtomRead true r t u v A n := by
  simp [NativeAssignmentTruthClause,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

private theorem clause_verum (A C U T W H n v : V) :
    NativeAssignmentTruthClause A C U T W H n internalSetVerum v := by
  exact Or.inr (Or.inr (Or.inl rfl))

private theorem clause_falsum (A C U T W H n v : V) :
    ¬NativeAssignmentTruthClause A C U T W H n internalSetFalsum v := by
  simp [NativeAssignmentTruthClause,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

private theorem clause_and (A C U T W H n v a b : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetAnd a b) v ↔
      a ∈ U ∧ b ∈ U ∧ ∃ S ∈ W, ∃ Q ∈ W,
        NativeAssignmentTruthLookup H C n a S ∧ NativeAssignmentTruthLookup H C n b Q ∧
          v ∈ S ∧ v ∈ Q := by
  simp [NativeAssignmentTruthClause,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

private theorem clause_or (A C U T W H n v a b : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetOr a b) v ↔
      a ∈ U ∧ b ∈ U ∧ ∃ S ∈ W, ∃ Q ∈ W,
        NativeAssignmentTruthLookup H C n a S ∧ NativeAssignmentTruthLookup H C n b Q ∧
          (v ∈ S ∨ v ∈ Q) := by
  simp [NativeAssignmentTruthClause,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

private theorem clause_all (A C U T W H n v a : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetAll a) v ↔
      a ∈ U ∧ succ n ∈ U ∧ ∃ S ∈ W,
        NativeAssignmentTruthLookup H C (succ n) a S ∧
          ∀ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S := by
  simp [NativeAssignmentTruthClause,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]

private theorem clause_exs (A C U T W H n v a : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetExs a) v ↔
      a ∈ U ∧ succ n ∈ U ∧ ∃ S ∈ W,
        NativeAssignmentTruthLookup H C (succ n) a S ∧
          ∃ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S := by
  simp [NativeAssignmentTruthClause,internalSetRel,internalSetNRel,internalSetVerum,
    internalSetFalsum,internalSetAnd,internalSetOr,internalSetAll,internalSetExs,kpair_iff]


variable [V ⊧ₘ* 𝗭𝗙]

private theorem clause_eval {A C U T W H n p v : V}
    (hGrammar : IsSupportedInternalSetFormulaCertificate (∅ : V) C U)
    (hParse : internalSetFormulaClauseWithSupport ∅ C n p U) (hH : H ∈ W ^ C)
    (hv : IsInternalAssignment A n v) (hvT : v ∈ T)
    (hCoverage : NativeAssignmentTruthPoolCoverage A U T n p)
    (hChildren : ∀ q : V, rank q ∈ rank p → ∀ m S : V,
      NativeAssignmentTruthLookup H C m q S → ∀ w ∈ T, IsInternalAssignment A m w →
        (w ∈ S ↔ InternalSetEval A ∅ ∅ w q)) :
    NativeAssignmentTruthClause A C U T W H n p v ↔ InternalSetEval A ∅ ∅ v p := by
  rcases hParse.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r,hrU,t,htU,u,huU,_hTwo,hr,rfl,ht,hu⟩ := h
    rw [clause_rel]
    simp only [hrU,htU,huU,true_and]
    exact (atomRead_iff false hv ht hu).trans (internalSetEval_rel hv hr ht hu).symm
  · obtain ⟨r,hrU,t,htU,u,huU,_hTwo,hr,rfl,ht,hu⟩ := h
    rw [clause_nrel]
    simp only [hrU,htU,huU,true_and]
    exact (atomRead_iff true hv ht hu).trans (internalSetEval_nrel hv hr ht hu).symm
  · subst p
    exact ⟨fun _ ↦ internalSetEval_verum hv,fun _ ↦ clause_verum _ _ _ _ _ _ _ _⟩
  · subst p
    exact iff_of_false (clause_falsum _ _ _ _ _ _ _ _) (internalSetEval_falsum _ _ _ _)
  · obtain ⟨a,haU,b,hbU,rfl,haC,hbC⟩ := h
    have ha := hGrammar.forget.formula haC
    have hb := hGrammar.forget.formula hbC
    rw [clause_and,internalSetEval_and hv ha hb]
    constructor
    · rintro ⟨_haU,_hbU,S,_hSW,Q,_hQW,hS,hQ,hSv,hQv⟩
      exact ⟨(hChildren a (rank_lt_internalSetAnd_left a b) n S hS v hvT hv).mp hSv,
        (hChildren b (rank_lt_internalSetAnd_right a b) n Q hQ v hvT hv).mp hQv⟩
    · rintro ⟨haTruth,hbTruth⟩
      obtain ⟨S,hSW,hS⟩ := lookup_exists hH haC
      obtain ⟨Q,hQW,hQ⟩ := lookup_exists hH hbC
      exact ⟨haU,hbU,S,hSW,Q,hQW,hS,hQ,
        (hChildren a (rank_lt_internalSetAnd_left a b) n S hS v hvT hv).mpr haTruth,
        (hChildren b (rank_lt_internalSetAnd_right a b) n Q hQ v hvT hv).mpr hbTruth⟩
  · obtain ⟨a,haU,b,hbU,rfl,haC,hbC⟩ := h
    have ha := hGrammar.forget.formula haC
    have hb := hGrammar.forget.formula hbC
    rw [clause_or,internalSetEval_or hv ha hb]
    constructor
    · rintro ⟨_haU,_hbU,S,_hSW,Q,_hQW,hS,hQ,hSv | hQv⟩
      · exact Or.inl ((hChildren a (rank_lt_internalSetOr_left a b) n S hS v hvT hv).mp hSv)
      · exact Or.inr ((hChildren b (rank_lt_internalSetOr_right a b) n Q hQ v hvT hv).mp hQv)
    · intro hTruth
      obtain ⟨S,hSW,hS⟩ := lookup_exists hH haC
      obtain ⟨Q,hQW,hQ⟩ := lookup_exists hH hbC
      refine ⟨haU,hbU,S,hSW,Q,hQW,hS,hQ,?_⟩
      exact hTruth.elim
        (fun haTruth ↦ Or.inl ((hChildren a (rank_lt_internalSetOr_left a b) n S hS v hvT hv).mpr haTruth))
        (fun hbTruth ↦ Or.inr ((hChildren b (rank_lt_internalSetOr_right a b) n Q hQ v hvT hv).mpr hbTruth))
  · obtain ⟨a,haU,hNU,rfl,haC⟩ := h
    have ha := hGrammar.forget.formula haC
    rw [clause_all,internalSetEval_all hv ha]
    constructor
    · rintro ⟨_haU,_hNU,S,_hSW,hS,hAll⟩
      intro x hx
      obtain ⟨w,hwT,rfl,hwS⟩ := hAll x hx
      exact (hChildren a (rank_lt_internalSetAll a) (succ n) S hS _ hwT (hv.prepend hx)).mp hwS
    · intro hAll
      obtain ⟨S,hSW,hS⟩ := lookup_exists hH haC
      refine ⟨haU,hNU,S,hSW,hS,?_⟩
      intro x hx
      have hwT := hCoverage a haU (succ n) hNU ⟨Or.inl rfl,rfl⟩ v hvT hv.2 x hx
      exact ⟨assignmentPrepend A n x v,hwT,rfl,
        (hChildren a (rank_lt_internalSetAll a) (succ n) S hS _ hwT (hv.prepend hx)).mpr (hAll x hx)⟩
  · obtain ⟨a,haU,hNU,rfl,haC⟩ := h
    have ha := hGrammar.forget.formula haC
    rw [clause_exs,internalSetEval_exs hv ha]
    constructor
    · rintro ⟨_haU,_hNU,S,_hSW,hS,x,hx,w,hwT,rfl,hwS⟩
      exact ⟨x,hx,(hChildren a (rank_lt_internalSetExs a) (succ n) S hS _ hwT (hv.prepend hx)).mp hwS⟩
    · rintro ⟨x,hx,hTruth⟩
      obtain ⟨S,hSW,hS⟩ := lookup_exists hH haC
      have hwT := hCoverage a haU (succ n) hNU ⟨Or.inr rfl,rfl⟩ v hvT hv.2 x hx
      exact ⟨haU,hNU,S,hSW,hS,x,hx,assignmentPrepend A n x v,hwT,rfl,
        (hChildren a (rank_lt_internalSetExs a) (succ n) S hS _ hwT (hv.prepend hx)).mpr hTruth⟩

/-- Native rank induction makes the bounded local row equations sound
for an arbitrary assignment pool. No HF or external finiteness assumption
on a purported certificate, and no local-model axioms, are needed. -/
theorem IsNativeAssignmentTruthFamilyCertificate.correct
    {A C U T W H Z n p S : V}
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U T W H Z)
    (hKey : (⟨n,p⟩ₖ : V) ∈ C) (hRow : (⟨(⟨n,p⟩ₖ : V),S⟩ₖ : V) ∈ H) :
    S = nativeAssignmentTruthSlice A n p ∩ T := by
  obtain ⟨rfl,hGrammar,hH,hRows⟩ := hCert
  have hAll : ∀ p : V, True → ∀ n S : V, NativeAssignmentTruthLookup H C n p S →
      ∀ v ∈ T, v ∈ S ↔ IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p := by
    have hDef : ℒₛₑₜ-predicate[V] (fun p ↦ ∀ n S : V,
        NativeAssignmentTruthLookup H C n p S →
          ∀ v ∈ T, v ∈ S ↔ IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p) := by
      have hTruth : Language.Definable ℒₛₑₜ (fun e : Fin 4 → V ↦ InternalSetEval A ∅ ∅ (e 0) (e 3)) :=
        Language.DefinableRel₅.comp (P := InternalSetEval)
          (Language.DefinableFunction.const A)
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.projection 3)
      unfold NativeAssignmentTruthLookup
      definability
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n S : V, NativeAssignmentTruthLookup H C n p S →
        ∀ v ∈ T, v ∈ S ↔ IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p) hDef
    intro p _ ih n S hLookup v hvT
    obtain ⟨hnU,hpU⟩ := hGrammar.root_bounds hLookup.1
    have hSW := (mem_of_mem_functions hH hLookup.2).2
    have hR := hRows n hnU p hpU S hSW hLookup
    have hParse := supported_clause hGrammar hLookup.1
    have hChildren : ∀ q : V, rank q ∈ rank p → ∀ m Q : V,
        NativeAssignmentTruthLookup H C m q Q → ∀ w ∈ T, IsInternalAssignment A m w →
          (w ∈ Q ↔ InternalSetEval A ∅ ∅ w q) := by
      intro q hq m Q hLookupQ w hwT hw
      exact (ih q trivial hq m Q hLookupQ w hwT).trans
        (by simp only [hw,true_and])
    rw [hR.2.1 v hvT]
    constructor
    · rintro ⟨hvFun,hClause⟩
      have hv : IsInternalAssignment A n v := ⟨hParse.1,hvFun⟩
      exact ⟨hv,(clause_eval hGrammar hParse hH hv hvT hR.2.2 hChildren).mp hClause⟩
    · rintro ⟨hv,hTruth⟩
      exact ⟨hv.2,(clause_eval hGrammar hParse hH hv hvT hR.2.2 hChildren).mpr hTruth⟩
  obtain ⟨hnU,hpU⟩ := hGrammar.root_bounds hKey
  have hSW := (mem_of_mem_functions hH hRow).2
  have hR := hRows n hnU p hpU S hSW ⟨hKey,hRow⟩
  apply mem_ext
  intro v
  rw [mem_inter_iff,mem_nativeAssignmentTruthSlice]
  constructor
  · intro hv
    have hvT := hR.1 v hv
    exact ⟨(hAll p trivial n S ⟨hKey,hRow⟩ v hvT).mp hv,hvT⟩
  · rintro ⟨hTruth,hvT⟩
    exact (hAll p trivial n S ⟨hKey,hRow⟩ v hvT).mpr hTruth


/-- Two truth-family certificates for the same structure, key set and
assignment pool have the same graph. Supports and range bounds need not
be equal, and the pool may be empty. -/
theorem IsNativeAssignmentTruthFamilyCertificate.unique
    {A C T U W H Z U' W' H' Z' : V}
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U T W H Z)
    (hOther : IsNativeAssignmentTruthFamilyCertificate A C U' T W' H' Z') :
    H = H' := by
  have hSubset : ∀ {U W H Z U' W' H' Z' : V},
      IsNativeAssignmentTruthFamilyCertificate A C U T W H Z →
      IsNativeAssignmentTruthFamilyCertificate A C U' T W' H' Z' → H ⊆ H' := by
    intro U W H Z U' W' H' Z' hFirst hSecond z hz
    obtain ⟨c,hc,S,_hS,rfl⟩ :=
      mem_prod_iff.mp (subset_prod_of_mem_function hFirst.2.2.1 z hz)
    obtain ⟨n,_hn,p,_hp,rfl,_hClause⟩ := hFirst.2.1 c hc
    obtain ⟨Q,_hQW,hQ⟩ := lookup_exists hSecond.2.2.1 hc
    have heq : S = Q :=
      (hFirst.correct hc hz).trans (hSecond.correct hc hQ.2).symm
    exact heq.symm ▸ hQ.2
  exact subset_antisymm (hSubset hCert hOther) (hSubset hOther hCert)

/-- The actual native truth family on a supported parsing certificate
satisfies all bounded checking conditions with the full assignment pool.
The independent prepend-coverage condition follows from assignment
validity, not from truth of the quantified child. -/
theorem nativeAssignmentTruthFamily_satisfies_certificate {A C U : V}
    (hGrammar : IsSupportedInternalSetFormulaCertificate (∅ : V) C U) :
    IsNativeAssignmentTruthFamilyCertificate A C U (internalFiniteAssignments A)
      (range (nativeAssignmentTruthFamily A C)) (nativeAssignmentTruthFamily A C) ∅ := by
  let H := nativeAssignmentTruthFamily A C
  have hH : H ∈ range H ^ C := by
    simpa only [H,domain_nativeAssignmentTruthFamily] using IsFunction.mem_function H
  have hCoverage (n p : V) (hn : n ∈ (ω : V)) :
      NativeAssignmentTruthPoolCoverage A U (internalFiniteAssignments A) n p := by
    intro a _ha N _hN _hQuant v _hvT hvFun x hx
    exact (IsInternalAssignment.prepend (show IsInternalAssignment A n v from ⟨hn,hvFun⟩) hx).mem_internalFiniteAssignments
  have hChildren (p : V) : ∀ q : V, rank q ∈ rank p → ∀ m S : V,
      NativeAssignmentTruthLookup H C m q S → ∀ w ∈ internalFiniteAssignments A,
        IsInternalAssignment A m w → (w ∈ S ↔ InternalSetEval A ∅ ∅ w q) := by
    intro q _hq m S hLookup w _hwT hw
    have hS : S = nativeAssignmentTruthSlice A m q := by
      have hRow := (kpair_mem_nativeAssignmentTruthFamily.mp hLookup.2).2
      simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hRow
    rw [hS,mem_nativeAssignmentTruthSlice]
    simp only [hw,true_and]
  refine ⟨rfl,hGrammar,hH,?_⟩
  intro n _hnU p _hpU S _hSW hLookup
  have hS : S = nativeAssignmentTruthSlice A n p := by
    have hRow := (kpair_mem_nativeAssignmentTruthFamily.mp hLookup.2).2
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hRow
  subst S
  have hParse := supported_clause hGrammar hLookup.1
  refine ⟨nativeAssignmentTruthSlice_subset A n p,?_,hCoverage n p hParse.1⟩
  intro v hvT
  rw [mem_nativeAssignmentTruthSlice]
  constructor
  · rintro ⟨hv,hTruth⟩
    exact ⟨hv.2,(clause_eval hGrammar hParse hH hv hvT
      (hCoverage n p hParse.1) (hChildren p)).mpr hTruth⟩
  · rintro ⟨hvFun,hClause⟩
    have hv : IsInternalAssignment A n v := ⟨hParse.1,hvFun⟩
    exact ⟨hv,(clause_eval hGrammar hParse hH hv hvT
      (hCoverage n p hParse.1) (hChildren p)).mp hClause⟩

/-- With the actual full assignment pool the unique certified graph is
the actual native truth family. This does not require a finite support
or an externally well-founded ambient model. -/
theorem IsNativeAssignmentTruthFamilyCertificate.eq_actualFamily_of_full_pool
    {A C U W H Z : V}
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U (internalFiniteAssignments A) W H Z) :
    H = nativeAssignmentTruthFamily A C := by
  have hGrammar : IsSupportedInternalSetFormulaCertificate (∅ : V) C U := by
    simpa only [hCert.1] using hCert.2.1
  exact hCert.unique (nativeAssignmentTruthFamily_satisfies_certificate hGrammar)

end LO.FirstOrder.SetTheory
