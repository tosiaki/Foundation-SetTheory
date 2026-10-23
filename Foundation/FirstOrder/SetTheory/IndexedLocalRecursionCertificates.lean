module

public import Foundation.FirstOrder.SetTheory.LocalRecursionCertificates
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A local two-level verifier. Its first coordinate is the recursive node;
the second is an arbitrary index and is not required to decrease. -/
def IsIndexedLocalRecursionGraph.dfn (ρ : Semisentence ℒₛₑₜ 4)
    (φ : Semisentence ℒₛₑₜ 4) : Semisentence ℒₛₑₜ 1 := f“h.
  !IsFunction.dfn h ∧ ∀ p ∈ !domain.dfn h,
    !IsFunction.dfn (!value.dfn h p) ∧ ∀ k ∈ !domain.dfn (!value.dfn h p),
      (∀ q l, !ρ q l p k →
        q ∈ !domain.dfn h ∧ l ∈ !domain.dfn (!value.dfn h q)) ∧
      !kpair.dfn k (!φ p h k) ∈ !value.dfn h p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Locality involves only the node/index pairs actually read by a step.
No functionhood of the supplied raw histories is assumed. -/
def IsIndexedPredecessorLocal (R : V → V → V → V → Prop)
    (F : V → V → V → V) : Prop :=
  ∀ p k h g, (∀ q l, R q l p k → (h ‘ q) ‘ l = (g ‘ q) ‘ l) →
    F p h k = F p g k

/-- A sparse history is a function of nodes whose values are functions of
indices. Only stored node/index pairs must be dependency-closed and obey
the recurrence. No rank or hierarchy occurs in this predicate. -/
def IsIndexedLocalRecursionGraph (R : V → V → V → V → Prop)
    (F : V → V → V → V) (h : V) : Prop :=
  IsFunction h ∧ ∀ p ∈ domain h, IsFunction (h ‘ p) ∧
    ∀ k ∈ domain (h ‘ p),
      (∀ q l, R q l p k → q ∈ domain h ∧ l ∈ domain (h ‘ q)) ∧
      ⟨k,F p h k⟩ₖ ∈ h ‘ p

instance IsIndexedLocalRecursionGraph.defined
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    (ρ : Semisentence ℒₛₑₜ 4) (φ : Semisentence ℒₛₑₜ 4)
    [hR : ℒₛₑₜ-relation₄[V] R via ρ] [hF : ℒₛₑₜ-function₃[V] F via φ] :
    ℒₛₑₜ-predicate[V] (IsIndexedLocalRecursionGraph R F)
      via IsIndexedLocalRecursionGraph.dfn ρ φ :=
  ⟨fun v ↦ by simp [IsIndexedLocalRecursionGraph.dfn, IsIndexedLocalRecursionGraph]⟩

instance IsIndexedLocalRecursionGraph.definable
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    [hR : ℒₛₑₜ-relation₄[V] R] [hF : ℒₛₑₜ-function₃[V] F] :
    ℒₛₑₜ-predicate[V] (IsIndexedLocalRecursionGraph R F) := by
  unfold IsIndexedLocalRecursionGraph
  definability

variable [V ⊧ₘ* 𝗭𝗙]

/-- Native rank induction is on the first coordinate alone, while its
induction predicate quantifies over every stored index. Rank decrease and
the reference recurrence need hold only at actual certificate nodes. -/
theorem IsIndexedLocalRecursionGraph.value_eq
    {R : V → V → V → V → Prop} {F : V → V → V → V} {h p k : V}
    (hh : IsIndexedLocalRecursionGraph R F h)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G)
    (hRank : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p), ∀ q l,
      R q l p k → rank q ∈ rank p)
    (hRec : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p),
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k)
    (hp : p ∈ domain h) (hk : k ∈ domain (h ‘ p)) :
    (h ‘ p) ‘ k = G p k := by
  letI := hG
  have hAll : ∀ p : V, True → p ∈ domain h →
      ∀ k ∈ domain (h ‘ p), (h ‘ p) ‘ k = G p k := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ domain h → ∀ k ∈ domain (h ‘ p), (h ‘ p) ‘ k = G p k)
      (by definability)
    intro p _ ih hp k hk
    have hAgree : ∀ q l, R q l p k → (h ‘ q) ‘ l = G q l := by
      intro q l hRead
      obtain ⟨hq,hl⟩ := (hh.2 p hp).2 k hk |>.1 q l hRead
      exact ih q trivial (hRank p hp k hk q l hRead) hq l hl
    exact (value_eq_of_kpair_mem (hh.2 p hp).1.mem_function
      ((hh.2 p hp).2 k hk).2).trans (hRec p hp k hk hAgree).symm
  exact hAll p trivial hp k hk

/-- Requested results occur as genuine outer and inner graph rows, not
only as values of a totalized lookup at possibly absent arguments. -/
theorem IsIndexedLocalRecursionGraph.row_pair_eq
    {R : V → V → V → V → Prop} {F : V → V → V → V} {h p k r y : V}
    (hh : IsIndexedLocalRecursionGraph R F h)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G)
    (hRank : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p), ∀ q l,
      R q l p k → rank q ∈ rank p)
    (hRec : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p),
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k)
    (hpr : ⟨p,r⟩ₖ ∈ h) (hky : ⟨k,y⟩ₖ ∈ r) : y = G p k := by
  have hp := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hh.1.mem_function hpr
  have hky' : ⟨k,y⟩ₖ ∈ h ‘ p := hr.symm ▸ hky
  exact (value_eq_of_kpair_mem (hh.2 p hp).1.mem_function hky').symm.trans
    (hh.value_eq G hG hRank hRec hp (mem_domain_of_kpair_mem hky'))

/-- The indices requested of a node by an arbitrary native relation D.
Junk elements of D do not create requested pairs. -/
noncomputable def indexedLocalRecursionFiber (D p : V) : V := {k ∈ range D ; ⟨p,k⟩ₖ ∈ D}

instance indexedLocalRecursionFiber.definable :
    ℒₛₑₜ-function₂[V] (indexedLocalRecursionFiber : V → V → V) := by
  have he : (fun z D p : V ↦ z = indexedLocalRecursionFiber D p) =
      (fun z D p : V ↦ ∀ k, k ∈ z ↔ k ∈ range D ∧ ⟨p,k⟩ₖ ∈ D) := by
    funext z D p
    exact propext (by simp only [mem_ext_iff, indexedLocalRecursionFiber, mem_sep_iff])
  show ℒₛₑₜ-relation₃[V] (fun z D p : V ↦ z = indexedLocalRecursionFiber D p)
  rw [he]
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_indexedLocalRecursionFiber {D p k : V} :
    k ∈ indexedLocalRecursionFiber D p ↔ ⟨p,k⟩ₖ ∈ D := by
  simp only [indexedLocalRecursionFiber, mem_sep_iff]
  exact ⟨And.right, fun h ↦ ⟨mem_range_of_kpair_mem h,h⟩⟩

/-- A requested row of a definable two-argument reference function. -/
noncomputable def indexedLocalRecursionRow (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D p : V) : V :=
  classFunctionRestriction (G p) (by letI := hG; definability)
    (indexedLocalRecursionFiber D p)

@[simp] theorem mem_indexedLocalRecursionRow {G : V → V → V}
    {hG : ℒₛₑₜ-function₂[V] G} {D p z : V} :
    z ∈ indexedLocalRecursionRow G hG D p ↔
      ∃ k, ⟨p,k⟩ₖ ∈ D ∧ z = ⟨k,G p k⟩ₖ := by
  simp [indexedLocalRecursionRow, mem_classFunctionRestriction]

instance indexedLocalRecursionRow.definable (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) :
    ℒₛₑₜ-function₂[V] (indexedLocalRecursionRow G hG) := by
  letI := hG
  have he : (fun r D p : V ↦ r = indexedLocalRecursionRow G hG D p) =
      (fun r D p : V ↦ ∀ z, z ∈ r ↔
        ∃ k, ⟨p,k⟩ₖ ∈ D ∧ z = ⟨k,G p k⟩ₖ) := by
    funext r D p
    exact propext (by simp only [mem_ext_iff, mem_indexedLocalRecursionRow])
  show ℒₛₑₜ-relation₃[V] (fun r D p : V ↦ r = indexedLocalRecursionRow G hG D p)
  rw [he]
  definability

/-- The actual reference values restricted to precisely the requested
node/index relation. The outer domain is domain D and each inner domain is
the corresponding fiber; no complete omega-indexed table is collected. -/
noncomputable def indexedLocalRecursionRestriction (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D : V) : V :=
  classFunctionRestriction (indexedLocalRecursionRow G hG D)
    (by letI := indexedLocalRecursionRow.definable G hG; definability) (domain D)

theorem indexedLocalRecursionRestriction_isFunction (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D : V) :
    IsFunction (indexedLocalRecursionRestriction G hG D) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem indexedLocalRecursionRestriction_domain (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D : V) :
    domain (indexedLocalRecursionRestriction G hG D) = domain D :=
  domain_classFunctionRestriction _ _ _

theorem indexedLocalRecursionRestriction_row (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p : V} (hp : p ∈ domain D) :
    (indexedLocalRecursionRestriction G hG D) ‘ p = indexedLocalRecursionRow G hG D p :=
  value_eq_of_kpair_mem (indexedLocalRecursionRestriction_isFunction G hG D).mem_function
    (kpair_mem_classFunctionRestriction.mpr ⟨hp,rfl⟩)

theorem indexedLocalRecursionRestriction_row_isFunction (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p : V} (hp : p ∈ domain D) :
    IsFunction ((indexedLocalRecursionRestriction G hG D) ‘ p) := by
  rw [indexedLocalRecursionRestriction_row G hG hp]
  exact classFunctionRestriction.isFunction _ _ _

theorem indexedLocalRecursionRestriction_row_domain (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p : V} (hp : p ∈ domain D) :
    domain ((indexedLocalRecursionRestriction G hG D) ‘ p) = indexedLocalRecursionFiber D p := by
  rw [indexedLocalRecursionRestriction_row G hG hp]
  exact domain_classFunctionRestriction _ _ _

theorem indexedLocalRecursionRestriction_value (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p k : V} (hpk : ⟨p,k⟩ₖ ∈ D) :
    ((indexedLocalRecursionRestriction G hG D) ‘ p) ‘ k = G p k := by
  rw [indexedLocalRecursionRestriction_row G hG (mem_domain_of_kpair_mem hpk)]
  exact value_eq_of_kpair_mem (classFunctionRestriction.isFunction _ _ _).mem_function
    (kpair_mem_classFunctionRestriction.mpr ⟨mem_indexedLocalRecursionFiber.mpr hpk,rfl⟩)

theorem indexedLocalRecursionRestriction_pair (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p k : V} (hpk : ⟨p,k⟩ₖ ∈ D) :
    ∃ r, ⟨p,r⟩ₖ ∈ indexedLocalRecursionRestriction G hG D ∧ ⟨k,G p k⟩ₖ ∈ r := by
  refine ⟨indexedLocalRecursionRow G hG D p,?_,?_⟩
  · exact kpair_mem_classFunctionRestriction.mpr ⟨mem_domain_of_kpair_mem hpk,rfl⟩
  · exact kpair_mem_classFunctionRestriction.mpr ⟨mem_indexedLocalRecursionFiber.mpr hpk,rfl⟩

/-- Any supplied dependency-closed requested domain yields a genuine
two-level certificate. Closure is a property of pairs, not packed rank. -/
theorem indexedLocalRecursionRestriction_isGraph
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G) (D : V)
    (hClosed : ∀ p k, ⟨p,k⟩ₖ ∈ D → ∀ q l, R q l p k → ⟨q,l⟩ₖ ∈ D)
    (hRec : ∀ p k, ⟨p,k⟩ₖ ∈ D → ∀ h,
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k) :
    IsIndexedLocalRecursionGraph R F (indexedLocalRecursionRestriction G hG D) := by
  let h := indexedLocalRecursionRestriction G hG D
  refine ⟨indexedLocalRecursionRestriction_isFunction G hG D,?_⟩
  intro p hp
  have hpD : p ∈ domain D := by simpa only [h,indexedLocalRecursionRestriction_domain] using hp
  refine ⟨indexedLocalRecursionRestriction_row_isFunction G hG hpD,?_⟩
  intro k hk
  have hpk : ⟨p,k⟩ₖ ∈ D := mem_indexedLocalRecursionFiber.mp
    (indexedLocalRecursionRestriction_row_domain G hG hpD ▸ hk)
  refine ⟨?_,?_⟩
  · intro q l hRead
    have hql := hClosed p k hpk q l hRead
    refine ⟨?_,?_⟩
    · simpa only [h,indexedLocalRecursionRestriction_domain] using mem_domain_of_kpair_mem hql
    · rw [indexedLocalRecursionRestriction_row_domain G hG (mem_domain_of_kpair_mem hql)]
      exact mem_indexedLocalRecursionFiber.mpr hql
  · have hAgree : ∀ q l, R q l p k → (h ‘ q) ‘ l = G q l :=
      fun q l hRead ↦ indexedLocalRecursionRestriction_value G hG (hClosed p k hpk q l hRead)
    have hValue := hRec p k hpk h hAgree
    rw [indexedLocalRecursionRestriction_row G hG hpD]
    exact kpair_mem_classFunctionRestriction.mpr
      ⟨mem_indexedLocalRecursionFiber.mpr hpk,hValue.symm⟩

/-- Pointwise HF values on an HF requested pair relation give an HF
nested history. Native finite-domain bounds supply both row graphs and
the outer graph, without selecting witnesses or enumerating the domain. -/
theorem indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G) {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ p k, ⟨p,k⟩ₖ ∈ D → G p k ∈ cumulativeHierarchy (ω : V)) :
    indexedLocalRecursionRestriction G hG D ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega
  · exact IsOrdinal.ω.domain_mem_cumulativeHierarchy hD
  · intro p _hp
    apply classFunctionRestriction_mem_cumulativeHierarchy_omega
    · exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
        (IsOrdinal.ω.range_mem_cumulativeHierarchy hD) sep_subset
    · intro k hk
      exact hValues p k (mem_indexedLocalRecursionFiber.mp hk)

/-- HF extraction is conditional only on a supplied HF dependency-closed
pair domain and pointwise HF values there. Its requested result is stored
as actual outer and inner graph rows. -/
theorem exists_hf_indexedLocalRecursionGraph
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G) {D p k : V}
    (hD : D ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ p k, ⟨p,k⟩ₖ ∈ D → ∀ q l, R q l p k → ⟨q,l⟩ₖ ∈ D)
    (hRec : ∀ p k, ⟨p,k⟩ₖ ∈ D → ∀ h,
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k)
    (hValues : ∀ p k, ⟨p,k⟩ₖ ∈ D → G p k ∈ cumulativeHierarchy (ω : V))
    (hpk : ⟨p,k⟩ₖ ∈ D) :
    ∃ h ∈ cumulativeHierarchy (ω : V), IsIndexedLocalRecursionGraph R F h ∧
      ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨k,G p k⟩ₖ ∈ r :=
  ⟨_,indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega G hG hD hValues,
    indexedLocalRecursionRestriction_isGraph R F G hG D hClosed hRec,
    indexedLocalRecursionRestriction_pair G hG hpk⟩

end LO.FirstOrder.SetTheory
