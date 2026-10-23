module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundRenaming
public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenameBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteFreeActions
public import Foundation.FirstOrder.SetTheory.InternalSetNaturalFreeFormulaBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A finite tuple of bound-variable codes is independent of the unused
free-name carrier used to certify its construction. -/
theorem internalSetBoundRenamingMap_eq_closed {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetBoundRenamingMap σ : V) = internalSetClosedBoundRenamingMap σ := by
  have hb := internalSetBoundRenamingMap_mem_function (V := V) σ
  have hc : (internalSetClosedBoundRenamingMap σ : V) ∈
      internalSetTerms (ω : V) (m : V) ^ (n : V) :=
    mem_function_of_mem_function_of_subset (internalSetClosedBoundRenamingMap_mem_function σ)
      (fun t ht ↦ mem_internalSetTerms.mpr
        ((mem_internalSetTerms.mp ht).mono_free (empty_subset (ω : V))))
  letI := IsFunction.of_mem hc
  apply function_ext hb hc
  intro i hi t _ht hRow
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  apply (IsFunction.value_eq_iff_kpair_mem (domain_eq_of_mem_function hc |>.symm ▸ hi)).mp
  exact (internalSetClosedBoundRenamingMap_value σ j).trans
    ((internalSetBoundRenamingMap_value σ j).symm.trans (value_eq_of_kpair_mem hb hRow))

/-- All rows are bound variables, so every free-name target carrier works. -/
theorem internalSetBoundRenamingMap_mem_function_context {n m : ℕ}
    (σ : Fin n → Fin m) (K : V) :
    (internalSetBoundRenamingMap σ : V) ∈ internalSetTerms K (m : V) ^ (n : V) := by
  rw [internalSetBoundRenamingMap_eq_closed σ]
  apply mem_function_of_mem_function_of_subset (internalSetClosedBoundRenamingMap_mem_function σ)
  intro t ht
  exact mem_internalSetTerms.mpr ((mem_internalSetTerms.mp ht).mono_free (empty_subset K))

/-- Literal bounded checking reuses the same fixed finite tuple checker. -/
def boundedInternalSetBoundRenamingMapGraph {k m : ℕ} (σ : Fin k → Fin m)
    (b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetClosedBoundRenamingMapGraph σ b

theorem boundedInternalSetBoundRenamingMapGraph_membershipBounded {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetBoundRenamingMapGraph σ b) :=
  boundedInternalSetClosedBoundRenamingMapGraph_membershipBounded σ b

theorem eval_boundedInternalSetBoundRenamingMapGraph_iff {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetBoundRenamingMapGraph σ b) ↔
      b.valm V e ε = internalSetBoundRenamingMap σ := by
  rw [boundedInternalSetBoundRenamingMapGraph,eval_boundedInternalSetClosedBoundRenamingMapGraph_iff,
    internalSetBoundRenamingMap_eq_closed σ]

variable [V ⊧ₘ* 𝗭𝗙]

theorem internalSetBoundRenamingMap_mem_cumulativeHierarchy_omega {n m : ℕ}
    (σ : Fin n → Fin m) :
    (internalSetBoundRenamingMap σ : V) ∈ cumulativeHierarchy (ω : V) := by
  have hZero := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hn := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) n)
  have hm := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  rw [internalSetBoundRenamingMap_eq_closed σ]
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hn
      (internalSetTerms_mem_cumulativeHierarchy_omega hZero hm))
    (subset_prod_of_mem_function (internalSetClosedBoundRenamingMap_mem_function σ))

/-- The finite free-name action has an HF seed and preserves all native
formula structure, including internally nonstandard binders. -/
noncomputable def internalSetFiniteBoundRename {n m : ℕ}
    (σ : Fin n → Fin m) (K p : V) : V :=
  internalSetSubst K (m : V) (internalSetBoundRenamingMap σ) (internalSetFiniteFreeIdentityMap K) p

theorem internalSetFiniteBoundRename_eq {n m : ℕ} (σ : Fin n → Fin m) {K p : V}
    (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (n : V) p) :
    internalSetFiniteBoundRename σ K p = internalSetBoundRename σ p := by
  apply internalSetSubst_eq_of_agree hp (ofNat_mem_ω m) (ofNat_mem_ω m)
    (internalSetBoundRenamingMap_mem_function_context σ K) (internalSetBoundRenamingMap_mem_function σ)
    (internalSetFiniteFreeIdentityMap_mem_function (ofNat_mem_ω m) (subset_refl K))
    (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m))
    (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeIdentityMap_agrees hK hi

/-- Arguments y,p,W. The eight outer auxiliaries are K,M,z,b,f,s,v,u.
The parser and finite free map share K; the packed seed has no omega component. -/
def boundedInternalSetBoundRenameWitness {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
      ((boundedInternalSetNaturalFreeFormulaWithBoundWitness n).subst ![#7,#9,#10] ⋏
        (boundedNumeralGraph m #6 ⋏ (boundedNumeralGraph 0 #5 ⋏
          (boundedInternalSetBoundRenamingMapGraph σ #4 ⋏
            (boundedInternalSetFiniteFreeMapGraph false #3 #7 #10 ⋏
              (boundedKPairGraph #0 #4 #3 ⋏ (boundedKPairGraph #1 #6 #0 ⋏
                (boundedKPairGraph #2 #7 #1 ⋏
                  boundedInternalSetSubstContainerWitness.subst ![#8,#2,#9,#5,#10])))))))))))))))

theorem boundedInternalSetBoundRenameWitness_membershipBounded {n m : ℕ}
    (σ : Fin n → Fin m) : IsMembershipBounded (boundedInternalSetBoundRenameWitness σ) :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and ((boundedInternalSetNaturalFreeFormulaWithBoundWitness_membershipBounded n).subst _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and (boundedInternalSetBoundRenamingMapGraph_membershipBounded σ _)
            (.and (boundedInternalSetFiniteFreeMapGraph_membershipBounded _ _ _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (boundedInternalSetSubstContainerWitness_membershipBounded.subst _))))))))))))))))

def internalSetBoundRenameCertificateGraph {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (boundedInternalSetBoundRenameWitness σ).subst ![#1,#2,#0]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ k)
    (v : Fin l → Semiterm ℒₛₑₜ ξ k) (e : Fin k → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_nil (e : Fin k → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ k) i).valm V e ε) = ![] := Subsingleton.elim _ _

theorem eval_boundedInternalSetBoundRenameWitness_iff {n m : ℕ} (σ : Fin n → Fin m)
    (y p W : V) :
    V ⊧/![y,p,W] (boundedInternalSetBoundRenameWitness σ) ↔
      ∃ K ∈ W, ∃ M ∈ W, ∃ z ∈ W, ∃ b ∈ W, ∃ f ∈ W, ∃ s ∈ W, ∃ v ∈ W, ∃ u ∈ W,
        (V ⊧/![K,p,W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n)) ∧
          M = (m : V) ∧ z = ∅ ∧ b = internalSetBoundRenamingMap σ ∧
            (Semiformula.Evalm V ![f,K,W] Empty.elim (boundedInternalSetFiniteFreeMapGraph false #0 #1 #2)) ∧
              u = ⟨b,f⟩ₖ ∧ v = ⟨M,u⟩ₖ ∧ s = ⟨K,v⟩ₖ ∧
                V ⊧/![y,s,p,z,W] boundedInternalSetSubstContainerWitness := by
  simp [-Defined.eval_iff,boundedInternalSetBoundRenameWitness,
    eval_boundedNumeralGraph_iff,eval_boundedInternalSetBoundRenamingMapGraph_iff,
    eval_boundedInternalSetFiniteFreeMapGraph_iff,eval_boundedKPairGraph_iff,
    Matrix.constant_eq_singleton,zero_def]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
/-- Shared-container monotonicity for the existing full substitution matrix. -/
theorem boundedInternalSetSubstContainerWitness_mono_support {y s p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y,s,p,k,W] boundedInternalSetSubstContainerWitness) :
    V ⊧/![y,s,p,k,D] boundedInternalSetSubstContainerWitness := by
  obtain ⟨h,hh,A,hA,B,hB,U,hU,c,hc,E,hE,F,hF,g,hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y,s,p,k,W]).mp h
  exact (eval_boundedInternalSetSubstContainerWitness_iff ![y,s,p,k,D]).mpr
    ⟨h,hWD _ hh,A,hWD _ hA,B,hWD _ hB,U,hWD _ hU,c,hWD _ hc,E,hWD _ hE,F,hWD _ hF,g,hWD _ hg,hBody⟩

theorem boundedInternalSetBoundRenameWitness_mono_support {n m : ℕ} (σ : Fin n → Fin m)
    {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,p,W] (boundedInternalSetBoundRenameWitness σ)) :
    V ⊧/![y,p,D] (boundedInternalSetBoundRenameWitness σ) := by
  obtain ⟨K,hK,M,hM,z,hz,b,hb,f,hf,s,hs,v,hv,u,hu,
    hParse,hMEq,hzEq,hbEq,hMap,huEq,hvEq,hsEq,hSubst⟩ :=
      (eval_boundedInternalSetBoundRenameWitness_iff σ y p W).mp h
  exact (eval_boundedInternalSetBoundRenameWitness_iff σ y p D).mpr
    ⟨K,hWD _ hK,M,hWD _ hM,z,hWD _ hz,b,hWD _ hb,f,hWD _ hf,s,hWD _ hs,
      v,hWD _ hv,u,hWD _ hu,
      boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n hWD hParse,
      hMEq,hzEq,hbEq,boundedInternalSetFiniteFreeMapGraph_mono_support false hWD hMap,
      huEq,hvEq,hsEq,boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

theorem boundedInternalSetBoundRenameWitness_sound_finite {n m : ℕ} (σ : Fin n → Fin m)
    {y p W : V} (h : V ⊧/![y,p,W] (boundedInternalSetBoundRenameWitness σ)) :
    ∃ K ∈ (ω : V), IsInternalSetFormula K (n : V) p ∧ y = internalSetFiniteBoundRename σ K p := by
  obtain ⟨K,_hK,M,_hM,z,_hz,b,_hb,f,_hf,s,_hs,v,_hv,u,_hu,
    hParse,hMEq,hzEq,hbEq,hMap,huEq,hvEq,hsEq,hSubst⟩ :=
      (eval_boundedInternalSetBoundRenameWitness_iff σ y p W).mp h
  obtain ⟨hKNat,hp⟩ := boundedInternalSetNaturalFreeFormulaWithBoundWitness_sound n hParse
  have hfEq : f = internalSetFiniteFreeIdentityMap K :=
    ((eval_boundedInternalSetFiniteFreeMapGraph_iff false #0 #1 #2 ![f,K,W] Empty.elim).mp hMap).1
  obtain ⟨h,_hh,A,_hA,B,_hB,U,_hU,c,_hc,D,_hD,E,_hE,g,_hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y,s,p,z,W]).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  refine ⟨K,hKNat,hp,?_⟩
  simpa only [internalSetFiniteBoundRename,internalSetSubst,internalSetSubstAt,
    hsEq,hvEq,huEq,hMEq,hbEq,hzEq,hfEq,zero_def] using hResult.2.2.2

theorem boundedInternalSetBoundRenameWitness_sound {n m : ℕ} (σ : Fin n → Fin m)
    {y p W : V} (h : V ⊧/![y,p,W] (boundedInternalSetBoundRenameWitness σ)) :
    IsInternalSetFormula (ω : V) (n : V) p ∧ y = internalSetBoundRename σ p := by
  obtain ⟨K,hK,hp,hy⟩ := boundedInternalSetBoundRenameWitness_sound_finite σ h
  exact ⟨hp.mono_free (IsOrdinal.ω.transitive K hK),hy.trans (internalSetFiniteBoundRename_eq σ hK hp)⟩

theorem exists_hf_boundedInternalSetBoundRenameWitness_finite {n m : ℕ} (σ : Fin n → Fin m)
    {K p : V} (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFiniteBoundRename σ K p,p,W] (boundedInternalSetBoundRenameWitness σ) := by
  let M : V := (m : V)
  let z : V := ∅
  let b : V := internalSetBoundRenamingMap σ
  let f : V := internalSetFiniteFreeIdentityMap K
  let u : V := ⟨b,f⟩ₖ
  let v : V := ⟨M,u⟩ₖ
  let s : V := ⟨K,v⟩ₖ
  have hKHF := mem_cumulativeHierarchy_omega_of_mem_omega hK
  have hM := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  have hz := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hb := internalSetBoundRenamingMap_mem_cumulativeHierarchy_omega (V := V) σ
  have hf := internalSetFiniteFreeIdentityMap_mem_cumulativeHierarchy_omega hK
  have hu : u ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hM hu
  have hs : s ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hKHF hv
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK)
  obtain ⟨CP,hCP,hParse⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWithBoundWitness n hK hp
  obtain ⟨CF,hCF,hMap⟩ := exists_hf_boundedInternalSetFiniteFreeMapGraph false hK
  obtain ⟨h,hh,A,hA,B,hB,U,hU,c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 16 → V := ![K,M,z,b,f,s,v,u,h,A,B,U,c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hKHF,hM,hz,hb,hf,hs,hv,hu,hh,hA,hB,hU,hc,hD,hE,hg,fun i ↦ Fin.elim0 i⟩
  let Q := quoteInternalFiniteSet values Finset.univ
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let W := Q ∪ (CP ∪ CF)
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy hQ (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCP hCF)
  have hMem (i : Fin 16) : values i ∈ W :=
    mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have hCPW : CP ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inr (mem_union_iff.mpr (.inl hx)))
  have hCFW : CF ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inr (mem_union_iff.mpr (.inr hx)))
  refine ⟨W,hW,(eval_boundedInternalSetBoundRenameWitness_iff σ (internalSetFiniteBoundRename σ K p) p W).mpr ?_⟩
  refine ⟨K,hMem 0,M,hMem 1,z,hMem 2,b,hMem 3,f,hMem 4,s,hMem 5,v,hMem 6,u,hMem 7,
    boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n hCPW hParse,
    rfl,rfl,rfl,boundedInternalSetFiniteFreeMapGraph_mono_support false hCFW hMap,rfl,rfl,rfl,?_⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff ![internalSetFiniteBoundRename σ K p,s,p,z,W]).mpr
  refine ⟨h,hMem 8,A,hMem 9,B,hMem 10,U,hMem 11,c,hMem 12,D,hMem 13,E,hMem 14,g,hMem 15,?_⟩
  simpa only [internalSetFiniteBoundRename,internalSetSubst,internalSetSubstAt,s,v,u,M,z,b,f,zero_def] using hSubst

theorem exists_hf_boundedInternalSetBoundRenameWitness {n m : ℕ} (σ : Fin n → Fin m)
    {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundRename σ p,p,W] (boundedInternalSetBoundRenameWitness σ) := by
  obtain ⟨K,hK,hpK⟩ := hp.exists_finite_free_bound
  obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetBoundRenameWitness_finite σ hK hpK
  exact ⟨W,hW,internalSetFiniteBoundRename_eq σ hK hpK ▸ hAccept⟩

@[simp] theorem eval_internalSetBoundRenameCertificateGraph_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetBoundRenameCertificateGraph σ) ↔
      IsInternalSetFormula (ω : V) (n : V) (e 1) ∧ e 0 = internalSetBoundRename σ (e 1) := by
  have hRaw : V ⊧/e (internalSetBoundRenameCertificateGraph σ) ↔
      ∃ W,V ⊧/![e 0,e 1,W] (boundedInternalSetBoundRenameWitness σ) := by
    simp [-Defined.eval_iff,internalSetBoundRenameCertificateGraph,Matrix.constant_eq_singleton]
  rw [hRaw]
  constructor
  · rintro ⟨_W,h⟩
    exact boundedInternalSetBoundRenameWitness_sound σ h
  · rintro ⟨hp,hy⟩
    obtain ⟨W,_hW,h⟩ := exists_hf_boundedInternalSetBoundRenameWitness σ hp
    exact ⟨W,hy.symm ▸ h⟩

instance internalSetBoundRenameCertificateGraph.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (n : V) p ∧
      y = internalSetBoundRename σ p) via internalSetBoundRenameCertificateGraph σ :=
  ⟨eval_internalSetBoundRenameCertificateGraph_iff σ⟩

theorem eval_internalSetBoundRenameCertificateGraph_iff_original {n m : ℕ}
    (σ : Fin n → Fin m) {y p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    V ⊧/![y,p] (internalSetBoundRenameCertificateGraph σ) ↔
      V ⊧/![y,p] (internalSetBoundRename.dfn σ) := by simp [hp]

end LO.FirstOrder.SetTheory
