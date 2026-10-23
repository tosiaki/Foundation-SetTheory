module

public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.InternalSetTermSetBounded
public import Foundation.FirstOrder.SetTheory.InternalSetTermShiftBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionHF
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A supported shifted value of a raw map. All witnesses are bounded
by U; no functionhood or grammatical-term hypothesis is imposed. -/
def boundedInternalSetShiftMapValueGraph (t s x U : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex U (boundedValueGraph #0 (Rew.bShift s) (Rew.bShift x) ⋏
    (Rew.bind ![Rew.bShift t,#0,Rew.bShift U] Empty.elim ▹ boundedInternalSetTermShiftWitness))

theorem boundedInternalSetShiftMapValueGraph_membershipBounded
    (t s x U : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetShiftMapValueGraph t s x U) :=
  .bex U (.and (boundedValueGraph_membershipBounded _ _ _)
    (boundedInternalSetTermShiftWitness_membershipBounded.apply _))

/-- A literal bounded shift-map witness, in the order w,Y,m,s,D,T,n,U.
The total-bounds clause checks every raw source value and its shift,
even when that shifted value is not in the target term set. -/
def boundedInternalSetShiftMapWitness : Semisentence ℒₛₑₜ 8 :=
  boundedDomainGraph #4 #3 ⋏
    (boundedInsertGraph #6 #2 #2 ⋏
      (boundedInternalSetTermsGraph #5 #1 #6 ⋏
        (IsTransitive.dfn.subst ![#7] ⋏
          (membershipBall #4 (membershipBex #8
            (boundedInternalSetShiftMapValueGraph #0 #5 #1 #9)) ⋏
            (membershipBall #0 (membershipBex #5
              (membershipBex #7 (boundedKPairGraph #2 #1 #0))) ⋏
              membershipBall #4 (membershipBall #6
                (boundedPairMemGraph #2 #1 #0 ⭤
                  boundedInternalSetShiftMapValueGraph #0 #5 #1 #9)))))))

theorem boundedInternalSetShiftMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetShiftMapWitness :=
  .and (boundedDomainGraph_membershipBounded _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedInternalSetTermsGraph_membershipBounded _ _ _)
        (.and (isTransitive_membershipBounded.subst _)
          (.and (.ball #4 (.bex #8 (boundedInternalSetShiftMapValueGraph_membershipBounded _ _ _ _)))
            (.and (.ball #0 (.bex #5 (.bex #7 (boundedKPairGraph_membershipBounded _ _ _))))
              (.ball #4 (.ball #6
                ((boundedPairMemGraph_membershipBounded _ _ _).iff
                  (boundedInternalSetShiftMapValueGraph_membershipBounded _ _ _ _)))))))))

/-- Four unrestricted auxiliary sets precede a literal bounded matrix.
This existential graph, unlike its matrix, is not asserted bounded. -/
def internalSetShiftMapCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ boundedInternalSetShiftMapWitness.subst ![#4,#5,#6,#7,#3,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetShiftMapValueGraph_iff
    (t s x U : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetShiftMapValueGraph t s x U) ↔
      IsTransitive (U.valm V e ε) ∧
        (s.valm V e ε) ‘ (x.valm V e ε) ∈ U.valm V e ε ∧
          t.valm V e ε ∈ U.valm V e ε ∧
            t.valm V e ε = internalSetTermShift ((s.valm V e ε) ‘ (x.valm V e ε)) := by
  simp [boundedInternalSetShiftMapValueGraph,eval_boundedValueGraph_iff,
    Semiformula.eval_rew,Function.comp_def,Empty.eq_elim]
  tauto

private theorem eval_shiftMapWitness_iff (w Y m s D T n U : V) :
    V ⊧/![w,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness ↔
      D = domain s ∧ n = succ m ∧ T = internalSetTerms Y (succ m) ∧ IsTransitive U ∧
        (∀ x ∈ D, s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U) ∧
          w = internalSetShiftMap Y m s := by
  have hRaw : V ⊧/![w,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness ↔
      D = domain s ∧ n = succ m ∧ T = internalSetTerms Y n ∧ IsTransitive U ∧
        (∀ x ∈ D, ∃ t ∈ U, IsTransitive U ∧ s ‘ x ∈ U ∧ t ∈ U ∧
          t = internalSetTermShift (s ‘ x)) ∧
        (∀ p ∈ w, ∃ x ∈ D, ∃ t ∈ T, p = ⟨x,t⟩ₖ) ∧
        (∀ x ∈ D, ∀ t ∈ T, ⟨x,t⟩ₖ ∈ w ↔
          IsTransitive U ∧ s ‘ x ∈ U ∧ t ∈ U ∧ t = internalSetTermShift (s ‘ x)) := by
    simp [boundedInternalSetShiftMapWitness,eval_boundedDomainGraph_iff,
      eval_boundedInsertGraph_iff,eval_boundedInternalSetTermsGraph_iff,
      eval_boundedInternalSetShiftMapValueGraph_iff,eval_boundedKPairGraph_iff,SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨rfl,rfl,rfl,hU,hTotal,hRows,hCover⟩
    have hBounds : ∀ x ∈ domain s, s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U := by
      intro x hx
      obtain ⟨t,ht,_hU,hu,_ht,he⟩ := hTotal x hx
      exact ⟨hu,he ▸ ht⟩
    refine ⟨rfl,rfl,rfl,hU,hBounds,mem_ext_iff.mpr ?_⟩
    intro p
    constructor
    · intro hp
      obtain ⟨x,hx,t,ht,rfl⟩ := hRows p hp
      exact kpair_mem_internalSetShiftMap.mpr ⟨⟨hx,ht⟩,(hCover x hx t ht).mp hp |>.2.2.2⟩
    · intro hp
      have hProd : p ∈ domain s ×ˢ internalSetTerms Y (succ m) := (mem_sep_iff.mp hp).1
      obtain ⟨x,hx,t,ht,rfl⟩ := mem_prod_iff.mp hProd
      have he := (kpair_mem_internalSetShiftMap.mp hp).2
      exact (hCover x hx t ht).mpr ⟨hU,(hBounds x hx).1,he ▸ (hBounds x hx).2,he⟩
  · rintro ⟨rfl,rfl,rfl,hU,hBounds,rfl⟩
    refine ⟨rfl,rfl,rfl,hU,?_,?_,?_⟩
    · intro x hx
      exact ⟨internalSetTermShift (s ‘ x),(hBounds x hx).2,hU,
        (hBounds x hx).1,(hBounds x hx).2,rfl⟩
    · intro p hp
      exact mem_prod_iff.mp (show p ∈ domain s ×ˢ internalSetTerms Y (succ m) from
        (mem_sep_iff.mp hp).1)
    · intro x hx t ht
      constructor
      · intro hp
        have he := (kpair_mem_internalSetShiftMap.mp hp).2
        exact ⟨hU,(hBounds x hx).1,he ▸ (hBounds x hx).2,he⟩
      · rintro ⟨_hU,_hu,_ht,he⟩
        exact kpair_mem_internalSetShiftMap.mpr ⟨⟨hx,ht⟩,he⟩

@[simp] theorem eval_boundedInternalSetShiftMapWitness_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalSetShiftMapWitness ↔
      e 4 = domain (e 3) ∧ e 6 = succ (e 2) ∧
        e 5 = internalSetTerms (e 1) (succ (e 2)) ∧ IsTransitive (e 7) ∧
          (∀ x ∈ e 4, (e 3) ‘ x ∈ e 7 ∧ internalSetTermShift ((e 3) ‘ x) ∈ e 7) ∧
            e 0 = internalSetShiftMap (e 1) (e 2) (e 3) := by
  have he : ![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7] = e := by
    simp [funext_iff,Fin.forall_fin_succ]
  simpa only [he] using eval_shiftMapWitness_iff (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)

theorem boundedInternalSetShiftMapWitness_sound {w Y m s D T n U : V}
    (h : V ⊧/![w,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness) :
    w = internalSetShiftMap Y m s :=
  ((eval_boundedInternalSetShiftMapWitness_iff _).mp h).2.2.2.2.2

variable [V ⊧ₘ* 𝗭𝗙]

private theorem exists_shiftMap_support (s : V) :
    ∃ U : V, IsTransitive U ∧ ∀ x ∈ domain s,
      s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U := by
  let G : V → V := fun x ↦ ⟨s ‘ x,internalSetTermShift (s ‘ x)⟩ₖ
  have hG : ℒₛₑₜ-function₁[V] G := by definability
  let f := classFunctionRestriction G hG (domain s)
  obtain ⟨α,hα,hRange⟩ := exists_mem_cumulativeHierarchy (range f)
  have hU := cumulativeHierarchy_isTransitive hα
  refine ⟨cumulativeHierarchy α,hU,?_⟩
  intro x hx
  have hPairRange : G x ∈ range f := mem_range_iff.mpr
    ⟨x,kpair_mem_classFunctionRestriction.mpr ⟨hx,rfl⟩⟩
  have hPair := hU.transitive _ hRange _ hPairRange
  exact kpair_components_mem_of_mem_transitive
    (U := fun z : V ↦ z ∈ cumulativeHierarchy α)
    (fun a ha b hb ↦ hU.transitive a ha b hb) hPair

theorem exists_boundedInternalSetShiftMapWitness (Y m s : V) :
    ∃ D T n U, V ⊧/![internalSetShiftMap Y m s,Y,m,s,D,T,n,U]
      boundedInternalSetShiftMapWitness := by
  obtain ⟨U,hU,hBounds⟩ := exists_shiftMap_support s
  exact ⟨domain s,internalSetTerms Y (succ m),succ m,U,
    (eval_boundedInternalSetShiftMapWitness_iff _).mpr ⟨rfl,rfl,rfl,hU,hBounds,rfl⟩⟩

private theorem exists_hf_shiftMap_support {s : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), IsTransitive U ∧ ∀ x ∈ domain s,
      s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U := by
  let G : V → V := fun x ↦ ⟨s ‘ x,internalSetTermShift (s ‘ x)⟩ₖ
  have hG : ℒₛₑₜ-function₁[V] G := by definability
  have hRange : range (classFunctionRestriction G hG (domain s)) ∈
      cumulativeHierarchy (ω : V) :=
    classFunctionRestriction_range_mem_cumulativeHierarchy_omega G hG
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hs) (by
        intro x _hx
        exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (IsOrdinal.ω.value_mem_cumulativeHierarchy hs x)
          (internalSetTermShift_mem_cumulativeHierarchy_omega
            (IsOrdinal.ω.value_mem_cumulativeHierarchy hs x)))
  obtain ⟨α,hα,hRangeα,_⟩ := isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage hRange hRange
  have hU := cumulativeHierarchy_isTransitive (IsOrdinal.nat hα)
  refine ⟨cumulativeHierarchy α,cumulativeHierarchy_mem_of_mem IsOrdinal.ω hα,hU,?_⟩
  intro x hx
  have hPairRange : G x ∈ range (classFunctionRestriction G hG (domain s)) :=
    mem_range_iff.mpr ⟨x,kpair_mem_classFunctionRestriction.mpr ⟨hx,rfl⟩⟩
  have hPair := hU.transitive _ hRangeα _ hPairRange
  exact kpair_components_mem_of_mem_transitive
    (U := fun z : V ↦ z ∈ cumulativeHierarchy α)
    (fun a ha b hb ↦ hU.transitive a ha b hb) hPair

theorem exists_hf_boundedInternalSetShiftMapWitness {Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
      ∃ n ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetShiftMap Y m s,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness := by
  obtain ⟨U,hUHF,hU,hBounds⟩ := exists_hf_shiftMap_support hs
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm
  exact ⟨domain s,IsOrdinal.ω.domain_mem_cumulativeHierarchy hs,
    internalSetTerms Y (succ m),internalSetTerms_mem_cumulativeHierarchy_omega hY hn,
    succ m,hn,U,hUHF,
    (eval_boundedInternalSetShiftMapWitness_iff _).mpr ⟨rfl,rfl,rfl,hU,hBounds,rfl⟩⟩

theorem internalSetShiftMap_eq_iff_bounded_certificate (Y m s w : V) :
    w = internalSetShiftMap Y m s ↔
      ∃ D T n U, V ⊧/![w,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetShiftMapWitness Y m s
  · rintro ⟨D,T,n,U,h⟩
    exact boundedInternalSetShiftMapWitness_sound h

theorem internalSetShiftMap_eq_iff_hf_bounded_certificate {Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) (w : V) :
    w = internalSetShiftMap Y m s ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
          V ⊧/![w,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetShiftMapWitness hY hm hs
  · rintro ⟨D,_hD,T,_hT,n,_hn,U,_hU,h⟩
    exact boundedInternalSetShiftMapWitness_sound h

theorem eval_internalSetShiftMap_dfn_iff_bounded_certificate {w Y m s : V} :
    V ⊧/![w,Y,m,s] internalSetShiftMap.dfn ↔
      ∃ D T n U, V ⊧/![w,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness := by
  simpa using internalSetShiftMap_eq_iff_bounded_certificate Y m s w

theorem eval_internalSetShiftMap_dfn_iff_hf_bounded_certificate {w Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![w,Y,m,s] internalSetShiftMap.dfn ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
          V ⊧/![w,Y,m,s,D,T,n,U] boundedInternalSetShiftMapWitness := by
  simpa using internalSetShiftMap_eq_iff_hf_bounded_certificate hY hm hs w

@[simp] theorem eval_internalSetShiftMapCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetShiftMapCertificateGraph ↔
      e 0 = internalSetShiftMap (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetShiftMapCertificateGraph ↔
      ∃ D T n U, V ⊧/![e 0,e 1,e 2,e 3,D,T,n,U] boundedInternalSetShiftMapWitness := by
    simp [internalSetShiftMapCertificateGraph]
  rw [hEval]
  exact (internalSetShiftMap_eq_iff_bounded_certificate _ _ _ _).symm

instance internalSetShiftMapCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetShiftMap via internalSetShiftMapCertificateGraph :=
  ⟨eval_internalSetShiftMapCertificateGraph_iff⟩

end LO.FirstOrder.SetTheory
