module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSubstTermPackedBounded
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Membership in a two-level total lookup. Genuine pair rows themselves
bound both intermediate tables; no intermediate table is a free witness. -/
def boundedNestedValueMem : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (membershipBex #0 (membershipBex #0
    (membershipBex #0 (membershipBex #0 (membershipBex #0
      (boundedKPairGraph #5 #8 #3 ⋏ (boundedKPairGraph #2 #9 #0 ⋏
        Semiformula.rel Language.Set.Rel.mem ![#6,#0])))))))

theorem boundedNestedValueMem_membershipBounded : IsMembershipBounded boundedNestedValueMem :=
  .bex #1 (.bex #0 (.bex #0 (.bex #0 (.bex #0 (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _) (.rel _ _))))))))

/-- Exact raw nested-value graph, in the order output,history,node,depth.
It does not require functionhood or finite intermediate history rows. -/
def boundedNestedValue : Semisentence ℒₛₑₜ 4 :=
  membershipBall #0 (boundedNestedValueMem.subst ![#0,#2,#3,#4]) ⋏
    membershipBall #1 (membershipBall #0 (membershipBall #0
      (membershipBall #0 (membershipBall #0 (membershipBall #0
        ((boundedKPairGraph #5 #8 #3 ⋏ boundedKPairGraph #2 #9 #0) ➝
          membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0,#7])))))))

theorem boundedNestedValue_membershipBounded : IsMembershipBounded boundedNestedValue :=
  .and (.ball #0 (boundedNestedValueMem_membershipBounded.subst _))
    (.ball #1 (.ball #0 (.ball #0 (.ball #0 (.ball #0 (.ball #0
      (.imp (.and (boundedKPairGraph_membershipBounded _ _ _)
        (boundedKPairGraph_membershipBounded _ _ _)) (.ball #0 (.rel _ _)))))))))

/-- Raw atom payload extraction and the two unchanged packed term
substitutions. Arguments: output,seed,payload,depth,common container. -/
def boundedInternalSetSubstAtomStep (polarity : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
      (boundedPi2Graph #7 #10 ⋏ (boundedPi1Graph #6 #7 ⋏
        (boundedPi2Graph #5 #7 ⋏ (boundedPi1Graph #4 #5 ⋏
          (boundedPi2Graph #3 #5 ⋏ (boundedPi1Graph #2 #3 ⋏
            (boundedInternalSetSubstTermPackedWitness.subst ![#1,#9,#11,#4,#12] ⋏
              (boundedInternalSetSubstTermPackedWitness.subst ![#0,#9,#11,#2,#12] ⋏
                boundedInternalSetAtomGraph polarity #8 #6 #1 #0)))))))))))))))

theorem boundedInternalSetSubstAtomStep_membershipBounded (polarity : ℕ) :
    IsMembershipBounded (boundedInternalSetSubstAtomStep polarity) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _)
          (.and (boundedPi1Graph_membershipBounded _ _)
            (.and (boundedPi2Graph_membershipBounded _ _)
              (.and (boundedPi1Graph_membershipBounded _ _)
                (.and (boundedInternalSetSubstTermPackedWitness_membershipBounded.subst _)
                  (.and (boundedInternalSetSubstTermPackedWitness_membershipBounded.subst _)
                    (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _))))))))))))))))

/-- Binary reads bind only the actual child nodes and final lookup
values, never the potentially infinite omega-indexed row tables. -/
def boundedInternalSetSubstBinaryStep (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedPi1Graph #3 #5 ⋏ (boundedPi2Graph #2 #5 ⋏
      (boundedNestedValue.subst ![#1,#6,#3,#7] ⋏
        (boundedNestedValue.subst ![#0,#6,#2,#7] ⋏
          boundedInternalSetBinaryGraph tag #4 #1 #0)))))))

theorem boundedInternalSetSubstBinaryStep_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetSubstBinaryStep tag) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedPi1Graph_membershipBounded _ _)
      (.and (boundedPi2Graph_membershipBounded _ _)
        (.and (boundedNestedValue_membershipBounded.subst _)
          (.and (boundedNestedValue_membershipBounded.subst _)
            (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _))))))))

def boundedInternalSetSubstUnaryStep (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedInsertGraph #1 #5 #5 ⋏ (boundedNestedValue.subst ![#0,#4,#3,#1] ⋏
      boundedTaggedKPairGraph tag #2 #0)))

theorem boundedInternalSetSubstUnaryStep_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetSubstUnaryStep tag) :=
  .bex #4 (.bex #5 (.and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (boundedNestedValue_membershipBounded.subst _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))))

def boundedInternalSetSubstNoTagGraph (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  ∼(boundedNumeralGraph 0 t ⋎ boundedNumeralGraph 1 t ⋎ boundedNumeralGraph 2 t ⋎
    boundedNumeralGraph 3 t ⋎ boundedNumeralGraph 4 t ⋎ boundedNumeralGraph 5 t ⋎
    boundedNumeralGraph 6 t ⋎ boundedNumeralGraph 7 t)

theorem boundedInternalSetSubstNoTagGraph_membershipBounded (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetSubstNoTagGraph t) :=
  (IsMembershipBounded.or (boundedNumeralGraph_membershipBounded _ _)
    (.or (boundedNumeralGraph_membershipBounded _ _)
      (.or (boundedNumeralGraph_membershipBounded _ _)
        (.or (boundedNumeralGraph_membershipBounded _ _)
          (.or (boundedNumeralGraph_membershipBounded _ _)
            (.or (boundedNumeralGraph_membershipBounded _ _)
              (.or (boundedNumeralGraph_membershipBounded _ _)
                (boundedNumeralGraph_membershipBounded _ _)))))))).neg

/-- Literal bounded verifier for the unchanged raw formula-substitution
step. Arguments: output,seed,formula,history,depth,common container.
Only the native-natural depth is guarded; no syntax or HF guard is added. -/
def boundedInternalSetSubstStepWitness : Semisentence ℒₛₑₜ 6 :=
  boundedNaturalGraph #4 ⋏ membershipBex #5 (membershipBex #6
    (boundedPi1Graph #1 #4 ⋏ (boundedPi2Graph #0 #4 ⋏
      ((boundedNumeralGraph 0 #1 ⋏ (boundedInternalSetSubstAtomStep 0).subst ![#2,#3,#0,#6,#7]) ⋎
       (boundedNumeralGraph 1 #1 ⋏ (boundedInternalSetSubstAtomStep 1).subst ![#2,#3,#0,#6,#7]) ⋎
       (boundedNumeralGraph 2 #1 ⋏ boundedInternalSetVerumGraph #2) ⋎
       (boundedNumeralGraph 3 #1 ⋏ boundedInternalSetFalsumGraph #2) ⋎
       (boundedNumeralGraph 4 #1 ⋏ (boundedInternalSetSubstBinaryStep 4).subst ![#2,#0,#5,#6,#7]) ⋎
       (boundedNumeralGraph 5 #1 ⋏ (boundedInternalSetSubstBinaryStep 5).subst ![#2,#0,#5,#6,#7]) ⋎
       (boundedNumeralGraph 6 #1 ⋏ (boundedInternalSetSubstUnaryStep 6).subst ![#2,#0,#5,#6,#7]) ⋎
       (boundedNumeralGraph 7 #1 ⋏ (boundedInternalSetSubstUnaryStep 7).subst ![#2,#0,#5,#6,#7]) ⋎
       (boundedInternalSetSubstNoTagGraph #1 ⋏ boundedNumeralGraph 0 #2)))))

theorem boundedInternalSetSubstStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStepWitness :=
  .and (boundedNaturalGraph_membershipBounded _) (.bex #5 (.bex #6
    (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _)
          ((boundedInternalSetSubstAtomStep_membershipBounded 0).subst _))
        (.or (.and (boundedNumeralGraph_membershipBounded _ _)
            ((boundedInternalSetSubstAtomStep_membershipBounded 1).subst _))
          (.or (.and (boundedNumeralGraph_membershipBounded _ _) (boundedInternalSetVerumGraph_membershipBounded _))
            (.or (.and (boundedNumeralGraph_membershipBounded _ _) (boundedInternalSetFalsumGraph_membershipBounded _))
              (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                  ((boundedInternalSetSubstBinaryStep_membershipBounded 4).subst _))
                (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                    ((boundedInternalSetSubstBinaryStep_membershipBounded 5).subst _))
                  (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                      ((boundedInternalSetSubstUnaryStep_membershipBounded 6).subst _))
                    (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                        ((boundedInternalSetSubstUnaryStep_membershipBounded 7).subst _))
                      (.and (boundedInternalSetSubstNoTagGraph_membershipBounded _)
                        (boundedNumeralGraph_membershipBounded _ _))))))))))))))

/-- One unrestricted container and the bounded local matrix. This graph
retains the native-natural guard, unlike the total old step operation. -/
def internalSetSubstStepCertificateGraph : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ boundedInternalSetSubstStepWitness.subst ![#1,#2,#3,#4,#5,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin l → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

private theorem mem_value_row {w f x : V} :
    w ∈ f ‘ x ↔ ∃ y, ⟨x,y⟩ₖ ∈ f ∧ w ∈ y := by
  change w ∈ {z ∈ ⋃ˢ range f; ∃ y, z ∈ y ∧ ⟨x,y⟩ₖ ∈ f} ↔ _
  rw [mem_sep_iff]
  exact ⟨fun ⟨_,y,hy,hxy⟩ ↦ ⟨y,hxy,hy⟩,
    fun ⟨y,hxy,hy⟩ ↦ ⟨mem_sUnion_iff.mpr ⟨y,mem_range_of_kpair_mem hxy,hy⟩,y,hy,hxy⟩⟩

@[simp] theorem eval_boundedNestedValueMem_iff (e : Fin 4 → V) :
    V ⊧/e boundedNestedValueMem ↔ e 0 ∈ ((e 1) ‘ (e 2)) ‘ (e 3) := by
  have hEval : V ⊧/e boundedNestedValueMem ↔
      ∃ o ∈ e 1, ∃ a ∈ o, ∃ t ∈ a, ∃ i ∈ t, ∃ b ∈ i, ∃ v ∈ b,
        o = ⟨e 2,t⟩ₖ ∧ i = ⟨e 3,v⟩ₖ ∧ e 0 ∈ v := by
    simp [-Defined.eval_iff,boundedNestedValueMem,eval_boundedKPairGraph_iff]
    rfl
  rw [hEval,mem_value_row]
  constructor
  · rintro ⟨o,ho,a,_ha,t,_ht,i,hi,b,_hb,v,_hv,rfl,rfl,hw⟩
    exact ⟨v,mem_value_row.mpr ⟨t,ho,hi⟩,hw⟩
  · rintro ⟨v,hv,hw⟩
    obtain ⟨t,ht,hi⟩ := mem_value_row.mp hv
    refine ⟨⟨e 2,t⟩ₖ,ht,doubleton (e 2) t,?_,t,by simp,
      ⟨e 3,v⟩ₖ,hi,doubleton (e 3) v,?_,v,by simp,rfl,rfl,hw⟩ <;>
      simp [kpair,← pair_eq_doubleton]

@[simp] theorem eval_boundedNestedValue_iff (e : Fin 4 → V) :
    V ⊧/e boundedNestedValue ↔ e 0 = ((e 1) ‘ (e 2)) ‘ (e 3) := by
  have hEval : V ⊧/e boundedNestedValue ↔
      (∀ w ∈ e 0, w ∈ ((e 1) ‘ (e 2)) ‘ (e 3)) ∧
        ∀ o ∈ e 1, ∀ a ∈ o, ∀ t ∈ a, ∀ i ∈ t, ∀ b ∈ i, ∀ v ∈ b,
          (o = ⟨e 2,t⟩ₖ ∧ i = ⟨e 3,v⟩ₖ) → ∀ w ∈ v, w ∈ e 0 := by
    simp [-Defined.eval_iff,boundedNestedValue,eval_boundedKPairGraph_iff]
    intro _
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hForward,hReverse⟩
    apply mem_ext_iff.mpr
    intro w
    refine ⟨hForward w,?_⟩
    intro hw
    obtain ⟨v,hv,hw⟩ := mem_value_row.mp hw
    obtain ⟨t,ht,hi⟩ := mem_value_row.mp hv
    exact hReverse ⟨e 2,t⟩ₖ ht (doubleton (e 2) t)
      (by simp [kpair,← pair_eq_doubleton]) t (by simp) ⟨e 3,v⟩ₖ hi
      (doubleton (e 3) v) (by simp [kpair,← pair_eq_doubleton]) v (by simp) ⟨rfl,rfl⟩ w hw
  · intro h
    refine ⟨by intro w hw; simpa only [h] using hw,?_⟩
    intro o ho a _ha t _ht i hi b _hb v _hv hPair w hw
    rw [h]
    exact mem_value_row.mpr ⟨v,mem_value_row.mpr ⟨t,hPair.1 ▸ ho,hPair.2 ▸ hi⟩,hw⟩

private theorem eval_atomStep (polarity : ℕ) (y s a k C : V) :
    V ⊧/![y,s,a,k,C] (boundedInternalSetSubstAtomStep polarity) ↔
      ∃ q ∈ C, ∃ r ∈ C, ∃ b ∈ C, ∃ t ∈ C, ∃ c ∈ C, ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C,
        q = kpair.π₂ a ∧ r = kpair.π₁ q ∧ b = kpair.π₂ q ∧ t = kpair.π₁ b ∧
          c = kpair.π₂ b ∧ u = kpair.π₁ c ∧
          (V ⊧/![v,s,k,t,C] boundedInternalSetSubstTermPackedWitness) ∧
          (V ⊧/![w,s,k,u,C] boundedInternalSetSubstTermPackedWitness) ∧
          y = ⟨(polarity : V),⟨(2 : V),⟨r,⟨v,⟨w,(∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ := by
  simp [boundedInternalSetSubstAtomStep,eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
    eval_boundedInternalSetAtomGraph_iff,Matrix.constant_eq_singleton]

@[simp] theorem eval_boundedInternalSetSubstBinaryStep_iff (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetSubstBinaryStep tag) ↔
      kpair.π₁ (e 1) ∈ e 4 ∧ kpair.π₂ (e 1) ∈ e 4 ∧
        ((e 2) ‘ (kpair.π₁ (e 1))) ‘ (e 3) ∈ e 4 ∧
        ((e 2) ‘ (kpair.π₂ (e 1))) ‘ (e 3) ∈ e 4 ∧
        e 0 = ⟨(tag : V),⟨((e 2) ‘ (kpair.π₁ (e 1))) ‘ (e 3),
          ((e 2) ‘ (kpair.π₂ (e 1))) ‘ (e 3)⟩ₖ⟩ₖ := by
  simp [-Defined.eval_iff,boundedInternalSetSubstBinaryStep,eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
    eval_boundedInternalSetBinaryGraph_iff]

@[simp] theorem eval_boundedInternalSetSubstUnaryStep_iff (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetSubstUnaryStep tag) ↔
      succ (e 3) ∈ e 4 ∧ ((e 2) ‘ (e 1)) ‘ (succ (e 3)) ∈ e 4 ∧
        e 0 = ⟨(tag : V),((e 2) ‘ (e 1)) ‘ (succ (e 3))⟩ₖ := by
  simp [-Defined.eval_iff,boundedInternalSetSubstUnaryStep,eval_boundedInsertGraph_iff,
    eval_boundedTaggedKPairGraph_iff,SetTheory.succ]

private theorem eval_stepWitness (y s p h k C : V) :
    V ⊧/![y,s,p,h,k,C] boundedInternalSetSubstStepWitness ↔
      k ∈ (ω : V) ∧ kpair.π₁ p ∈ C ∧ kpair.π₂ p ∈ C ∧
        ((kpair.π₁ p = (0 : V) ∧ V ⊧/![y,s,kpair.π₂ p,k,C] (boundedInternalSetSubstAtomStep 0)) ∨
         (kpair.π₁ p = (1 : V) ∧ V ⊧/![y,s,kpair.π₂ p,k,C] (boundedInternalSetSubstAtomStep 1)) ∨
         (kpair.π₁ p = (2 : V) ∧ y = internalSetVerum) ∨
         (kpair.π₁ p = (3 : V) ∧ y = internalSetFalsum) ∨
         (kpair.π₁ p = (4 : V) ∧ V ⊧/![y,kpair.π₂ p,h,k,C] (boundedInternalSetSubstBinaryStep 4)) ∨
         (kpair.π₁ p = (5 : V) ∧ V ⊧/![y,kpair.π₂ p,h,k,C] (boundedInternalSetSubstBinaryStep 5)) ∨
         (kpair.π₁ p = (6 : V) ∧ V ⊧/![y,kpair.π₂ p,h,k,C] (boundedInternalSetSubstUnaryStep 6)) ∨
         (kpair.π₁ p = (7 : V) ∧ V ⊧/![y,kpair.π₂ p,h,k,C] (boundedInternalSetSubstUnaryStep 7)) ∨
         ((kpair.π₁ p ≠ (0 : V) ∧ kpair.π₁ p ≠ (1 : V) ∧ kpair.π₁ p ≠ (2 : V) ∧
           kpair.π₁ p ≠ (3 : V) ∧ kpair.π₁ p ≠ (4 : V) ∧ kpair.π₁ p ≠ (5 : V) ∧
           kpair.π₁ p ≠ (6 : V) ∧ kpair.π₁ p ≠ (7 : V)) ∧ y = ∅)) := by
  simp [-Defined.eval_iff,boundedInternalSetSubstStepWitness,eval_boundedNaturalGraph_iff,
    eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedInternalSetVerumGraph_iff,eval_boundedInternalSetFalsumGraph_iff,
    boundedInternalSetSubstNoTagGraph,Matrix.constant_eq_singleton]
  intro _ _ _
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

private theorem atomStep_sound {polarity : ℕ} {y s a k C : V}
    (h : V ⊧/![y,s,a,k,C] (boundedInternalSetSubstAtomStep polarity)) :
    y = ⟨(polarity : V),⟨(2 : V),⟨kpair.π₁ (kpair.π₂ a),
      ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ a))),
        ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a)))),
          (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ := by
  obtain ⟨q,_hq,r,_hr,b,_hb,t,_ht,c,_hc,u,_hu,v,_hv,w,_hw,
    hq,hr,hb,ht,hc,hu,hv,hw,hy⟩ := (eval_atomStep polarity y s a k C).mp h
  have hV := (boundedInternalSetSubstTermPackedWitness_sound hv).2
  have hW := (boundedInternalSetSubstTermPackedWitness_sound hw).2
  simpa only [hq,hr,hb,ht,hc,hu,hV,hW] using hy

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem atomStep_mono {polarity : ℕ} {y s a k C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,s,a,k,C] (boundedInternalSetSubstAtomStep polarity)) :
    V ⊧/![y,s,a,k,D] (boundedInternalSetSubstAtomStep polarity) := by
  obtain ⟨q,hq,r,hr,b,hb,t,ht,c,hc,u,hu,v,hv,w,hw,hBody⟩ :=
    (eval_atomStep polarity y s a k C).mp h
  obtain ⟨hQ,hR,hB,hT,hC,hU,hV,hW,hY⟩ := hBody
  exact (eval_atomStep polarity y s a k D).mpr
    ⟨q,hCD _ hq,r,hCD _ hr,b,hCD _ hb,t,hCD _ ht,c,hCD _ hc,u,hCD _ hu,
      v,hCD _ hv,w,hCD _ hw,hQ,hR,hB,hT,hC,hU,
      boundedInternalSetSubstTermPackedWitness_mono hCD hV,
      boundedInternalSetSubstTermPackedWitness_mono hCD hW,hY⟩

/-- Soundness holds for arbitrary raw seed, formula and history. -/
theorem boundedInternalSetSubstStepWitness_sound {y s p h k C : V}
    (hAccept : V ⊧/![y,s,p,h,k,C] boundedInternalSetSubstStepWitness) :
    k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k := by
  obtain ⟨hk,_ht,_ha,hBranch⟩ := (eval_stepWitness y s p h k C).mp hAccept
  refine ⟨hk,?_⟩
  rcases hBranch with ⟨h0,hA⟩ | ⟨h1,hA⟩ | ⟨h2,hY⟩ | ⟨h3,hY⟩ |
    ⟨h4,hB⟩ | ⟨h5,hB⟩ | ⟨h6,hU⟩ | ⟨h7,hU⟩ | ⟨hNone,hY⟩
  · simpa only [internalSetSubstStepAt,h0,ite_true,internalSetRel] using atomStep_sound hA
  · simpa [internalSetSubstStepAt,h1,internalSetNRel] using atomStep_sound hA
  · simpa [internalSetSubstStepAt,h2] using hY
  · simpa [internalSetSubstStepAt,h3] using hY
  · have hY := ((eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hB).2.2.2.2
    simpa [internalSetSubstStepAt,h4,internalSetAnd] using hY
  · have hY := ((eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hB).2.2.2.2
    simpa [internalSetSubstStepAt,h5,internalSetOr] using hY
  · have hY := ((eval_boundedInternalSetSubstUnaryStep_iff 6 _).mp hU).2.2
    simpa [internalSetSubstStepAt,h6,internalSetAll] using hY
  · have hY := ((eval_boundedInternalSetSubstUnaryStep_iff 7 _).mp hU).2.2
    simpa [internalSetSubstStepAt,h7,internalSetExs] using hY
  · obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hNone
    simpa only [internalSetSubstStepAt,h0,h1,h2,h3,h4,h5,h6,h7,ite_false] using hY

omit [V ⊧ₘ* 𝗭𝗙] in
/-- All auxiliaries remain valid when the common container is enlarged. -/
theorem boundedInternalSetSubstStepWitness_mono_support {y s p h k C D : V}
    (hCD : C ⊆ D) (hAccept : V ⊧/![y,s,p,h,k,C] boundedInternalSetSubstStepWitness) :
    V ⊧/![y,s,p,h,k,D] boundedInternalSetSubstStepWitness := by
  obtain ⟨hk,ht,ha,hBranch⟩ := (eval_stepWitness y s p h k C).mp hAccept
  apply (eval_stepWitness y s p h k D).mpr
  refine ⟨hk,hCD _ ht,hCD _ ha,?_⟩
  rcases hBranch with hA | hA | hA | hA | hB | hB | hU | hU | hNone
  · exact .inl ⟨hA.1,atomStep_mono hCD hA.2⟩
  · exact .inr (.inl ⟨hA.1,atomStep_mono hCD hA.2⟩)
  · exact .inr (.inr (.inl hA))
  · exact .inr (.inr (.inr (.inl hA)))
  · obtain ⟨hl,hr,hv,hw,hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hB.2
    exact .inr (.inr (.inr (.inr (.inl ⟨hB.1,
      (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
        ⟨hCD _ hl,hCD _ hr,hCD _ hv,hCD _ hw,hy⟩⟩))))
  · obtain ⟨hl,hr,hv,hw,hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hB.2
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hB.1,
      (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
        ⟨hCD _ hl,hCD _ hr,hCD _ hv,hCD _ hw,hy⟩⟩)))))
  · obtain ⟨hn,hv,hy⟩ := (eval_boundedInternalSetSubstUnaryStep_iff 6 _).mp hU.2
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hU.1,
      (eval_boundedInternalSetSubstUnaryStep_iff 6 _).mpr ⟨hCD _ hn,hCD _ hv,hy⟩⟩))))))
  · obtain ⟨hn,hv,hy⟩ := (eval_boundedInternalSetSubstUnaryStep_iff 7 _).mp hU.2
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hU.1,
      (eval_boundedInternalSetSubstUnaryStep_iff 7 _).mpr ⟨hCD _ hn,hCD _ hv,hy⟩⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hNone)))))))

private noncomputable def stepValues (s p h k : V) : Fin 15 → V := by
  classical
  let a := kpair.π₂ p
  let q := kpair.π₂ a
  let b := kpair.π₂ q
  let c := kpair.π₂ b
  exact ![kpair.π₁ p,a,q,kpair.π₁ q,b,kpair.π₁ b,c,kpair.π₁ c,
    internalSetSubstTermPackedAt s k (kpair.π₁ b),
    internalSetSubstTermPackedAt s k (kpair.π₁ c),succ k,kpair.π₁ a,
    if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then (h ‘ (kpair.π₁ a)) ‘ k else ∅,
    if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then (h ‘ q) ‘ k else ∅,
    if kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V) then (h ‘ a) ‘ (succ k) else ∅]

private noncomputable def stepContainer (CT CU s p h k : V) : V :=
  (CT ∪ CU) ∪ quoteInternalFiniteSet (stepValues s p h k) Finset.univ

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem stepWitness_of_term_certificates {s p h k CT CU : V}
    (hk : k ∈ (ω : V))
    (hT : V ⊧/![internalSetSubstTermPackedAt s k
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))),s,k,
      kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))),CT] boundedInternalSetSubstTermPackedWitness)
    (hU : V ⊧/![internalSetSubstTermPackedAt s k
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))),s,k,
      kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))),CU] boundedInternalSetSubstTermPackedWitness) :
    V ⊧/![internalSetSubstStepAt s p h k,s,p,h,k,stepContainer CT CU s p h k]
      boundedInternalSetSubstStepWitness := by
  classical
  let C := stepContainer CT CU s p h k
  have hMem (i : Fin 15) : stepValues s p h k i ∈ C := by
    apply mem_union_iff.mpr
    exact .inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  have hTC : CT ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hUC : CU ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hAtom (polarity : ℕ) :
      V ⊧/![⟨(polarity : V),⟨(2 : V),⟨kpair.π₁ (kpair.π₂ (kpair.π₂ p)),
        ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))),
          ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))),
            (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ,s,kpair.π₂ p,k,C] (boundedInternalSetSubstAtomStep polarity) := by
    exact (eval_atomStep polarity _ s (kpair.π₂ p) k C).mpr
      ⟨_,hMem 2,_,hMem 3,_,hMem 4,_,hMem 5,_,hMem 6,_,hMem 7,_,hMem 8,_,hMem 9,
        rfl,rfl,rfl,rfl,rfl,rfl,boundedInternalSetSubstTermPackedWitness_mono hTC hT,
        boundedInternalSetSubstTermPackedWitness_mono hUC hU,rfl⟩
  apply (eval_stepWitness _ s p h k C).mpr
  refine ⟨hk,hMem 0,hMem 1,?_⟩
  unfold internalSetSubstStepAt
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · exact .inl ⟨h0,hAtom 0⟩
  · exact .inr (.inl ⟨h1,hAtom 1⟩)
  · exact .inr (.inr (.inl ⟨h2,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨h3,rfl⟩)))
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    refine ⟨h4,(eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
      ⟨hMem 11,hMem 2,?_,?_,rfl⟩⟩
    · simpa only [stepValues,h4,true_or,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hMem 12
    · simpa only [stepValues,h4,true_or,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hMem 13
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    refine ⟨h5,(eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
      ⟨hMem 11,hMem 2,?_,?_,rfl⟩⟩
    · simpa only [stepValues,h5,or_true,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hMem 12
    · simpa only [stepValues,h5,or_true,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hMem 13
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    refine ⟨h6,(eval_boundedInternalSetSubstUnaryStep_iff 6 _).mpr ⟨hMem 10,?_,rfl⟩⟩
    simpa only [stepValues,h6,true_or,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hMem 14
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    refine ⟨h7,(eval_boundedInternalSetSubstUnaryStep_iff 7 _).mpr ⟨hMem 10,?_,rfl⟩⟩
    simpa only [stepValues,h7,or_true,ite_true,Matrix.cons_val_zero,Matrix.cons_val_succ] using hMem 14
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7⟩,rfl⟩)))))))

/-- Every native depth has a certificate, even for infinite malformed
formula, seed and history inputs. The container need not be HF. -/
theorem exists_boundedInternalSetSubstStepWitness (s p h : V) {k : V} (hk : k ∈ (ω : V)) :
    ∃ C, V ⊧/![internalSetSubstStepAt s p h k,s,p,h,k,C] boundedInternalSetSubstStepWitness := by
  obtain ⟨CT,hT⟩ := exists_boundedInternalSetSubstTermPackedWitness s
    (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) hk
  obtain ⟨CU,hU⟩ := exists_boundedInternalSetSubstTermPackedWitness s
    (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) hk
  exact ⟨_,stepWitness_of_term_certificates hk hT hU⟩

/-- HF completeness requires only the actual read values to be HF.
The history and all its complete depth tables may remain infinite. -/
theorem exists_hf_boundedInternalSetSubstStepWitness_of_reads {s p h k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ (ω : V))
    (hRead : ∀ q l, internalSetSubstRead q l p k → (h ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstStepAt s p h k,s,p,h,k,C] boundedInternalSetSubstStepWitness := by
  classical
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hb := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hq
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hb
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hb
  have hu := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hc
  obtain ⟨CT,hCT,hT⟩ := exists_hf_boundedInternalSetSubstTermPackedWitness hs ht hk
  obtain ⟨CU,hCU,hU⟩ := exists_hf_boundedInternalSetSubstTermPackedWitness hs hu hk
  have hLeft : (if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then
      (h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ k else ∅) ∈ cumulativeHierarchy (ω : V) := by
    split_ifs with hTag
    · exact hRead _ _ (.inl ⟨hTag,.inl rfl,rfl⟩)
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hRight : (if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then
      (h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ k else ∅) ∈ cumulativeHierarchy (ω : V) := by
    split_ifs with hTag
    · exact hRead _ _ (.inl ⟨hTag,.inr rfl,rfl⟩)
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hUnary : (if kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V) then
      (h ‘ (kpair.π₂ p)) ‘ (succ k) else ∅) ∈ cumulativeHierarchy (ω : V) := by
    split_ifs with hTag
    · exact hRead _ _ (.inr ⟨hTag,rfl,rfl⟩)
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hValues : ∀ i, stepValues s p h k i ∈ cumulativeHierarchy (ω : V) := by
    simp only [stepValues,Fin.forall_fin_succ]
    exact ⟨IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp,ha,hq,
      IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hq,hb,ht,hc,hu,
      internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega hs hk _,
      internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega hs hk _,
      ordinal_subset_cumulativeHierarchy IsOrdinal.ω _ (isLimitOrdinal_omega.succ_mem hk),
      IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha,hLeft,hRight,hUnary,fun i ↦ Fin.elim0 i⟩
  have hFinite := (quoteInternalFiniteSet_isFinite (stepValues s p h k) Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hC : stepContainer CT CU s p h k ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCT hCU) hFinite
  exact ⟨_,hC,stepWitness_of_term_certificates hk hT hU⟩

theorem exists_hf_boundedInternalSetSubstStepWitness {s p h k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V))
    (hh : h ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstStepAt s p h k,s,p,h,k,C] boundedInternalSetSubstStepWitness :=
  exists_hf_boundedInternalSetSubstStepWitness_of_reads hs hp hk
    (fun q l _ ↦ IsOrdinal.ω.value_mem_cumulativeHierarchy (IsOrdinal.ω.value_mem_cumulativeHierarchy hh q) l)

theorem internalSetSubstStep_eq_iff_bounded_certificate (y s p h k : V) :
    (k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k) ↔
      ∃ C, V ⊧/![y,s,p,h,k,C] boundedInternalSetSubstStepWitness := by
  constructor
  · rintro ⟨hk,rfl⟩
    exact exists_boundedInternalSetSubstStepWitness s p h hk
  · rintro ⟨C,hAccept⟩
    exact boundedInternalSetSubstStepWitness_sound hAccept

theorem internalSetSubstStep_eq_iff_hf_bounded_certificate_of_reads {s p h : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) (y k : V)
    (hRead : ∀ q l, internalSetSubstRead q l p k → (h ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V)) :
    (k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k) ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y,s,p,h,k,C] boundedInternalSetSubstStepWitness := by
  constructor
  · rintro ⟨hk,rfl⟩
    exact exists_hf_boundedInternalSetSubstStepWitness_of_reads hs hp hk hRead
  · rintro ⟨C,_hC,hAccept⟩
    exact boundedInternalSetSubstStepWitness_sound hAccept

@[simp] theorem eval_internalSetSubstStepCertificateGraph_iff (e : Fin 5 → V) :
    V ⊧/e internalSetSubstStepCertificateGraph ↔
      e 4 ∈ (ω : V) ∧ e 0 = internalSetSubstStepAt (e 1) (e 2) (e 3) (e 4) := by
  have hEval : V ⊧/e internalSetSubstStepCertificateGraph ↔
      ∃ C, V ⊧/![e 0,e 1,e 2,e 3,e 4,C] boundedInternalSetSubstStepWitness := by
    simp [internalSetSubstStepCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact (internalSetSubstStep_eq_iff_bounded_certificate _ _ _ _ _).symm

instance internalSetSubstStepCertificateGraph.defined :
    Defined (fun e : Fin 5 → V ↦ e 4 ∈ (ω : V) ∧
      e 0 = internalSetSubstStepAt (e 1) (e 2) (e 3) (e 4)) internalSetSubstStepCertificateGraph :=
  ⟨eval_internalSetSubstStepCertificateGraph_iff⟩

theorem eval_internalSetSubstStepCertificateGraph_iff_original (e : Fin 5 → V) :
    V ⊧/e internalSetSubstStepCertificateGraph ↔ V ⊧/e IsInternalSetSubstStepAtValue.dfn := by
  simp [IsInternalSetSubstStepAtValue]

end LO.FirstOrder.SetTheory
