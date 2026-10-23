module

public import Foundation.FirstOrder.SetTheory.InternalSetLeastFreeBoundSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

/-- Forgetting finite support bounds retains the exact native grammar and
least-label equations. Positive term checking, rather than a negated
formula parser, accounts for every atomic free-name occurrence. -/
theorem internalSetLeastFreeBoundClauseWithSupport.forget {C n p k U : V}
    (h : internalSetLeastFreeBoundClauseWithSupport C n p k U) :
    internalSetLeastFreeBoundCertificateClause C n p k := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r,_hr,t,_ht,u,_hu,a,_ha,b,_hb,hr,hp,ht,hu,hk⟩ := h
    exact .inl ⟨r,t,u,a,b,hp,hr,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,t,a]).mp ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,u,b]).mp hu,hk⟩
  · obtain ⟨r,_hr,t,_ht,u,_hu,a,_ha,b,_hb,hr,hp,ht,hu,hk⟩ := h
    exact .inr (.inl ⟨r,t,u,a,b,hp,hr,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,t,a]).mp ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n,u,b]).mp hu,hk⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a,_ha,b,_hb,l,_hl,m,_hm,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a,b,l,m,hBody⟩))))
  · obtain ⟨a,_ha,b,_hb,l,_hl,m,_hm,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a,b,l,m,hBody⟩)))))
  · obtain ⟨a,_ha,_hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,hBody⟩))))))
  · obtain ⟨a,_ha,_hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,hBody⟩))))))

theorem IsSupportedInternalSetLeastFreeBoundCertificate.forget {C U : V}
    (h : IsSupportedInternalSetLeastFreeBoundCertificate C U) :
    IsInternalSetLeastFreeBoundCertificate C := by
  intro z hz
  obtain ⟨n,_hn,p,_hp,k,_hk,x,_hx,hRow,hKey,hLocal⟩ := h z hz
  exact ⟨n,p,k,by simpa only [hKey] using hRow,hLocal.forget⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Soundness uses the actual root row and native rank induction behind
the semantic certificate. Neither selected support is assumed HF. -/
theorem boundedInternalSetLeastFreeBoundWitness_sound {n p k W : V}
    (h : V ⊧/![n,p,k,W] boundedInternalSetLeastFreeBoundWitness) :
    IsInternalSetLeastFreeBound n p k := by
  obtain ⟨C,_hC,U,_hU,hCert,hRoot⟩ :=
    (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n,p,k,W]).mp h
  exact hCert.forget.sound hRoot

/-- Every actual least bound, including native nonstandard contexts and
codes, has a common HF container for the literal bounded certificate.
No external enumeration of syntax or object-level choice is used. -/
theorem exists_hf_boundedInternalSetLeastFreeBoundWitness {n p k : V}
    (hk : IsInternalSetLeastFreeBound n p k) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![n,p,k,W] boundedInternalSetLeastFreeBoundWitness := by
  obtain ⟨C,hCHF,hC,hRoot⟩ := hk.exists_hf_certificate
  obtain ⟨U,hU,hSupported⟩ := hC.exists_hf_supported_certificate hCHF
  let W : V := doubleton C U
  refine ⟨W,isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hCHF hU,?_⟩
  exact (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n,p,k,W]).mpr
    ⟨C,by simp [W],U,by simp [W],hSupported,hRoot⟩

theorem isInternalSetLeastFreeBound_iff_hf_bounded_certificate {n p k : V} :
    IsInternalSetLeastFreeBound n p k ↔
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![n,p,k,W] boundedInternalSetLeastFreeBoundWitness :=
  ⟨exists_hf_boundedInternalSetLeastFreeBoundWitness,
    fun ⟨_W,_hW,hAccept⟩ ↦ boundedInternalSetLeastFreeBoundWitness_sound hAccept⟩

@[simp] theorem eval_internalSetLeastFreeBoundCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetLeastFreeBoundCertificateGraph ↔ IsInternalSetLeastFreeBound (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetLeastFreeBoundCertificateGraph ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,W] boundedInternalSetLeastFreeBoundWitness := by
    simp [-Defined.eval_iff,internalSetLeastFreeBoundCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨W,hAccept⟩
    exact boundedInternalSetLeastFreeBoundWitness_sound hAccept
  · intro hk
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetLeastFreeBoundWitness hk
    exact ⟨W,hAccept⟩

instance internalSetLeastFreeBoundCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetLeastFreeBound via internalSetLeastFreeBoundCertificateGraph :=
  ⟨eval_internalSetLeastFreeBoundCertificateGraph_iff⟩

theorem eval_internalSetLeastFreeBoundCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetLeastFreeBoundCertificateGraph ↔ V ⊧/e IsInternalSetLeastFreeBound.dfn := by simp

theorem boundedInternalSetLeastFreeBoundWitness_input_hf {n p k W : V}
    (h : V ⊧/![n,p,k,W] boundedInternalSetLeastFreeBoundWitness) :
    p ∈ cumulativeHierarchy (ω : V) := by
  have hk := boundedInternalSetLeastFreeBoundWitness_sound h
  exact hk.2.1.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive k hk.1)

end LO.FirstOrder.SetTheory
