module

public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Membership in a union, with the intermediate member bounded by x. -/
def boundedSUnionMem (w x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex x (Semiformula.rel Language.Set.Rel.mem ![Rew.bShift w,#0])

/-- Membership in the repository's total intersection, including ⋂∅=∅. -/
def boundedSInterMem (w x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex x ⊤ ⋏
    membershipBall x (Semiformula.rel Language.Set.Rel.mem ![Rew.bShift w,#0])

/-- Since ⋂x⊆⋃x, this bounded inclusion is exactly ⋃x=⋂x. -/
def boundedSUnionSInterEq (x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall x (membershipBall #0
    (boundedSInterMem #0 (Rew.bShift (Rew.bShift x))))

theorem boundedSUnionMem_membershipBounded (w x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSUnionMem w x) :=
  .bex x (.rel _ _)

theorem boundedSInterMem_membershipBounded (w x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSInterMem w x) :=
  .and (.bex x .verum) (.ball x (.rel _ _))

theorem boundedSUnionSInterEq_membershipBounded (x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSUnionSInterEq x) :=
  .ball x (.ball #0 (boundedSInterMem_membershipBounded _ _))

/-- Two bounded inclusions characterize the union, without a carrier witness. -/
def boundedSUnionGraph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (boundedSUnionMem #0 (Rew.bShift x)) ⋏
    membershipBall x (membershipBall #0
      (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift (Rew.bShift z)]))

/-- Candidates for the reverse inclusion are bounded by members of x.
The first inclusion forces the output empty when x is empty. -/
def boundedSInterGraph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (boundedSInterMem #0 (Rew.bShift x)) ⋏
    membershipBall x (membershipBall #0
      (boundedSInterMem #0 (Rew.bShift (Rew.bShift x)) ➝
        Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift (Rew.bShift z)]))

/-- Direct element graph for ⋃⋂x. It remains exact on non-pair inputs. -/
def boundedPi1Graph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (membershipBex (Rew.bShift x) (membershipBex #0
      (boundedSInterMem #0 (Rew.bShift (Rew.bShift (Rew.bShift x))) ⋏
        Semiformula.rel Language.Set.Rel.mem ![#2,#0]))) ⋏
    membershipBall x (membershipBall #0
      (boundedSInterMem #0 (Rew.bShift (Rew.bShift x)) ➝
        membershipBall #0
          (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift (Rew.bShift (Rew.bShift z))])))

/-- Direct element graph for the total second Kuratowski projection.
Both possible branches of its defining implication are checked boundedly. -/
def boundedPi2Graph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (membershipBex (Rew.bShift x) (membershipBex #0
      ((boundedSInterMem #0 (Rew.bShift (Rew.bShift (Rew.bShift x))) ➝
          boundedSUnionSInterEq (Rew.bShift (Rew.bShift (Rew.bShift x)))) ⋏
        Semiformula.rel Language.Set.Rel.mem ![#2,#0]))) ⋏
    membershipBall x (membershipBall #0
      ((boundedSInterMem #0 (Rew.bShift (Rew.bShift x)) ➝
          boundedSUnionSInterEq (Rew.bShift (Rew.bShift x))) ➝
        membershipBall #0
          (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift (Rew.bShift (Rew.bShift z))])))

/-- Total value is the union of all y with ⟨x,y⟩∈f, even when f is not
functional. A genuine pair row bounds y through one of its own members. -/
def boundedValueGraph (z f x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (membershipBex (Rew.bShift f) (membershipBex #0 (membershipBex #0
      (boundedKPairGraph #2 (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift x)))) #0 ⋏
        Semiformula.rel Language.Set.Rel.mem ![#3,#0])))) ⋏
    membershipBall f (membershipBall #0 (membershipBall #0
      (boundedKPairGraph #2 (Rew.bShift (Rew.bShift (Rew.bShift x))) #0 ➝
        membershipBall #0
          (Semiformula.rel Language.Set.Rel.mem ![#0,
            Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift z)))]))))

theorem boundedSUnionGraph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSUnionGraph z x) :=
  .and (.ball z (boundedSUnionMem_membershipBounded _ _))
    (.ball x (.ball #0 (.rel _ _)))

theorem boundedSInterGraph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSInterGraph z x) :=
  .and (.ball z (boundedSInterMem_membershipBounded _ _))
    (.ball x (.ball #0 ((boundedSInterMem_membershipBounded _ _).imp (.rel _ _))))

theorem boundedPi1Graph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPi1Graph z x) :=
  .and (.ball z (.bex _ (.bex #0
      (.and (boundedSInterMem_membershipBounded _ _) (.rel _ _)))))
    (.ball x (.ball #0
      ((boundedSInterMem_membershipBounded _ _).imp (.ball #0 (.rel _ _)))))

theorem boundedPi2Graph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPi2Graph z x) :=
  .and (.ball z (.bex _ (.bex #0
      (.and ((boundedSInterMem_membershipBounded _ _).imp
        (boundedSUnionSInterEq_membershipBounded _)) (.rel _ _)))))
    (.ball x (.ball #0
      (((boundedSInterMem_membershipBounded _ _).imp
        (boundedSUnionSInterEq_membershipBounded _)).imp (.ball #0 (.rel _ _)))))

theorem boundedValueGraph_membershipBounded (z f x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedValueGraph z f x) :=
  .and (.ball z (.bex _ (.bex #0 (.bex #0
      (.and (boundedKPairGraph_membershipBounded _ _ _) (.rel _ _))))))
    (.ball f (.ball #0 (.ball #0
      ((boundedKPairGraph_membershipBounded _ _ _).imp (.ball #0 (.rel _ _))))))

/-- Fixed output-first graphs, with no hypotheses on the shape of the inputs. -/
def boundedSUnion : Semisentence ℒₛₑₜ 2 := boundedSUnionGraph #0 #1
def boundedSInter : Semisentence ℒₛₑₜ 2 := boundedSInterGraph #0 #1
def boundedPi1 : Semisentence ℒₛₑₜ 2 := boundedPi1Graph #0 #1
def boundedPi2 : Semisentence ℒₛₑₜ 2 := boundedPi2Graph #0 #1
def boundedValue : Semisentence ℒₛₑₜ 3 := boundedValueGraph #0 #1 #2

theorem boundedSUnion_membershipBounded : IsMembershipBounded boundedSUnion :=
  boundedSUnionGraph_membershipBounded _ _
theorem boundedSInter_membershipBounded : IsMembershipBounded boundedSInter :=
  boundedSInterGraph_membershipBounded _ _
theorem boundedPi1_membershipBounded : IsMembershipBounded boundedPi1 :=
  boundedPi1Graph_membershipBounded _ _
theorem boundedPi2_membershipBounded : IsMembershipBounded boundedPi2 :=
  boundedPi2Graph_membershipBounded _ _
theorem boundedValue_membershipBounded : IsMembershipBounded boundedValue :=
  boundedValueGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem inter_subset_union (x : V) : ⋂ˢ x ⊆ ⋃ˢ x := by
  intro w hw
  obtain ⟨⟨y,hy⟩,hAll⟩ := mem_sInter_iff.mp hw
  exact mem_sUnion_iff.mpr ⟨y,hy,hAll y hy⟩

theorem eval_boundedSUnionMem_iff (w x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSUnionMem w x) ↔
      w.valm V e ε ∈ ⋃ˢ (x.valm V e ε) := by
  simp [boundedSUnionMem, mem_sUnion_iff]
  rfl

theorem eval_boundedSInterMem_iff (w x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSInterMem w x) ↔
      w.valm V e ε ∈ ⋂ˢ (x.valm V e ε) := by
  simp [boundedSInterMem, mem_sInter_iff, isNonempty_def]
  exact fun _ _ ↦ Iff.rfl

theorem eval_boundedSUnionSInterEq_iff (x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSUnionSInterEq x) ↔
      ⋃ˢ (x.valm V e ε) = ⋂ˢ (x.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedSUnionSInterEq x) ↔
      ∀ v ∈ x.valm V e ε, ∀ w ∈ v, w ∈ ⋂ˢ (x.valm V e ε) := by
    simp [boundedSUnionSInterEq, eval_boundedSInterMem_iff]
  rw [hEval]
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro w
    constructor
    · intro hw
      obtain ⟨v,hv,hw⟩ := mem_sUnion_iff.mp hw
      exact h v hv w hw
    · exact inter_subset_union (x.valm V e ε) w
  · intro h v hv w hw
    rw [← h]
    exact mem_sUnion_iff.mpr ⟨v,hv,hw⟩

theorem eval_boundedSUnionGraph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSUnionGraph z x) ↔
      z.valm V e ε = ⋃ˢ (x.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedSUnionGraph z x) ↔
      (∀ w ∈ z.valm V e ε, w ∈ ⋃ˢ (x.valm V e ε)) ∧
      (∀ v ∈ x.valm V e ε, ∀ w ∈ v, w ∈ z.valm V e ε) := by
    simp [boundedSUnionGraph, eval_boundedSUnionMem_iff]
    exact fun _ ↦ Iff.rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro w
    constructor
    · exact h₁ w
    · intro hw
      obtain ⟨v,hv,hw⟩ := mem_sUnion_iff.mp hw
      exact h₂ v hv w hw
  · intro h
    rw [h]
    exact ⟨fun _ hw ↦ hw, fun v hv w hw ↦ mem_sUnion_iff.mpr ⟨v,hv,hw⟩⟩

theorem eval_boundedSInterGraph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedSInterGraph z x) ↔
      z.valm V e ε = ⋂ˢ (x.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedSInterGraph z x) ↔
      (∀ w ∈ z.valm V e ε, w ∈ ⋂ˢ (x.valm V e ε)) ∧
      (∀ v ∈ x.valm V e ε, ∀ w ∈ v, w ∈ ⋂ˢ (x.valm V e ε) → w ∈ z.valm V e ε) := by
    simp [boundedSInterGraph, eval_boundedSInterMem_iff]
    exact fun _ ↦ Iff.rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro w
    constructor
    · exact h₁ w
    · intro hw
      obtain ⟨v,hv,hwv⟩ := mem_sUnion_iff.mp (inter_subset_union _ w hw)
      exact h₂ v hv w hwv hw
  · intro h
    rw [h]
    exact ⟨fun _ hw ↦ hw, fun _ _ _ _ hw ↦ hw⟩

theorem eval_boundedPi1Graph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedPi1Graph z x) ↔
      z.valm V e ε = kpair.π₁ (x.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedPi1Graph z x) ↔
      (∀ w ∈ z.valm V e ε, ∃ v ∈ x.valm V e ε, ∃ t ∈ v,
        t ∈ ⋂ˢ (x.valm V e ε) ∧ w ∈ t) ∧
      (∀ v ∈ x.valm V e ε, ∀ t ∈ v,
        t ∈ ⋂ˢ (x.valm V e ε) → ∀ w ∈ t, w ∈ z.valm V e ε) := by
    simp [boundedPi1Graph, eval_boundedSInterMem_iff]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro w
    change w ∈ z.valm V e ε ↔ w ∈ ⋃ˢ ⋂ˢ (x.valm V e ε)
    rw [mem_sUnion_iff]
    constructor
    · intro hw
      obtain ⟨_,_,t,_,ht,hwt⟩ := h₁ w hw
      exact ⟨t,ht,hwt⟩
    · rintro ⟨t,ht,hwt⟩
      obtain ⟨v,hv,htv⟩ := mem_sUnion_iff.mp (inter_subset_union _ t ht)
      exact h₂ v hv t htv ht w hwt
  · intro h
    rw [h]
    constructor
    · intro w hw
      obtain ⟨t,ht,hwt⟩ := mem_sUnion_iff.mp hw
      obtain ⟨v,hv,htv⟩ := mem_sUnion_iff.mp (inter_subset_union _ t ht)
      exact ⟨v,hv,t,htv,ht,hwt⟩
    · intro _ _ t _ ht w hwt
      exact mem_sUnion_iff.mpr ⟨t,ht,hwt⟩

theorem eval_boundedPi2Graph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedPi2Graph z x) ↔
      z.valm V e ε = kpair.π₂ (x.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedPi2Graph z x) ↔
      (∀ w ∈ z.valm V e ε, ∃ v ∈ x.valm V e ε, ∃ t ∈ v,
        (t ∈ ⋂ˢ (x.valm V e ε) → ⋃ˢ (x.valm V e ε) = ⋂ˢ (x.valm V e ε)) ∧ w ∈ t) ∧
      (∀ v ∈ x.valm V e ε, ∀ t ∈ v,
        (t ∈ ⋂ˢ (x.valm V e ε) → ⋃ˢ (x.valm V e ε) = ⋂ˢ (x.valm V e ε)) →
          ∀ w ∈ t, w ∈ z.valm V e ε) := by
    simp [boundedPi2Graph, eval_boundedSInterMem_iff, eval_boundedSUnionSInterEq_iff]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro w
    change w ∈ z.valm V e ε ↔
      w ∈ ⋃ˢ {t ∈ ⋃ˢ (x.valm V e ε);
        t ∈ ⋂ˢ (x.valm V e ε) → ⋃ˢ (x.valm V e ε) = ⋂ˢ (x.valm V e ε)}
    rw [mem_sUnion_iff]
    simp only [mem_sep_iff]
    constructor
    · intro hw
      obtain ⟨v,hv,t,ht,hSel,hwt⟩ := h₁ w hw
      exact ⟨t,⟨mem_sUnion_iff.mpr ⟨v,hv,ht⟩,hSel⟩,hwt⟩
    · rintro ⟨t,⟨ht,hSel⟩,hwt⟩
      obtain ⟨v,hv,htv⟩ := mem_sUnion_iff.mp ht
      exact h₂ v hv t htv hSel w hwt
  · intro h
    rw [h]
    constructor
    · intro w hw
      obtain ⟨t,ht,hwt⟩ := mem_sUnion_iff.mp hw
      obtain ⟨ht,hSel⟩ := mem_sep_iff.mp ht
      obtain ⟨v,hv,htv⟩ := mem_sUnion_iff.mp ht
      exact ⟨v,hv,t,htv,hSel,hwt⟩
    · intro v hv t htv hSel w hwt
      exact mem_sUnion_iff.mpr
        ⟨t,mem_sep_iff.mpr ⟨mem_sUnion_iff.mpr ⟨v,hv,htv⟩,hSel⟩,hwt⟩

private theorem mem_value_iff_row {w f x : V} :
    w ∈ f ‘ x ↔ ∃ y, ⟨x,y⟩ₖ ∈ f ∧ w ∈ y := by
  change w ∈ {z ∈ ⋃ˢ range f; ∃ y, z ∈ y ∧ ⟨x,y⟩ₖ ∈ f} ↔ _
  rw [mem_sep_iff]
  constructor
  · rintro ⟨_,y,hwy,hxy⟩
    exact ⟨y,hxy,hwy⟩
  · rintro ⟨y,hxy,hwy⟩
    exact ⟨mem_sUnion_iff.mpr ⟨y,mem_range_of_kpair_mem hxy,hwy⟩,y,hwy,hxy⟩

theorem eval_boundedValueGraph_iff (z f x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedValueGraph z f x) ↔
      z.valm V e ε = (f.valm V e ε) ‘ (x.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedValueGraph z f x) ↔
      (∀ w ∈ z.valm V e ε, ∃ p ∈ f.valm V e ε, ∃ v ∈ p, ∃ y ∈ v,
        p = ⟨x.valm V e ε,y⟩ₖ ∧ w ∈ y) ∧
      (∀ p ∈ f.valm V e ε, ∀ v ∈ p, ∀ y ∈ v,
        p = ⟨x.valm V e ε,y⟩ₖ → ∀ w ∈ y, w ∈ z.valm V e ε) := by
    simp [boundedValueGraph, eval_boundedKPairGraph_iff]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_value_iff_row]
    constructor
    · intro hw
      obtain ⟨p,hp,_,_,y,_,rfl,hwy⟩ := h₁ w hw
      exact ⟨y,hp,hwy⟩
    · rintro ⟨y,hxy,hwy⟩
      apply h₂ ⟨x.valm V e ε,y⟩ₖ hxy (doubleton (x.valm V e ε) y)
        (by simp [kpair, ← pair_eq_doubleton]) y (by simp) rfl w hwy
  · intro h
    rw [h]
    constructor
    · intro w hw
      obtain ⟨y,hxy,hwy⟩ := mem_value_iff_row.mp hw
      refine ⟨⟨x.valm V e ε,y⟩ₖ,hxy,doubleton (x.valm V e ε) y,?_,y,?_,rfl,hwy⟩
      · simp [kpair, ← pair_eq_doubleton]
      · simp
    · intro p hp _ _ y _ hpEq w hwy
      apply mem_value_iff_row.mpr
      exact ⟨y,hpEq ▸ hp,hwy⟩

theorem eval_boundedSUnion_iff (e : Fin 2 → V) :
    V ⊧/e boundedSUnion ↔ e 0 = ⋃ˢ (e 1) :=
  eval_boundedSUnionGraph_iff #0 #1 e Empty.elim
theorem eval_boundedSInter_iff (e : Fin 2 → V) :
    V ⊧/e boundedSInter ↔ e 0 = ⋂ˢ (e 1) :=
  eval_boundedSInterGraph_iff #0 #1 e Empty.elim
theorem eval_boundedPi1_iff (e : Fin 2 → V) :
    V ⊧/e boundedPi1 ↔ e 0 = kpair.π₁ (e 1) :=
  eval_boundedPi1Graph_iff #0 #1 e Empty.elim
theorem eval_boundedPi2_iff (e : Fin 2 → V) :
    V ⊧/e boundedPi2 ↔ e 0 = kpair.π₂ (e 1) :=
  eval_boundedPi2Graph_iff #0 #1 e Empty.elim
theorem eval_boundedValue_iff (e : Fin 3 → V) :
    V ⊧/e boundedValue ↔ e 0 = (e 1) ‘ (e 2) :=
  eval_boundedValueGraph_iff #0 #1 #2 e Empty.elim

instance boundedSUnion.defined : ℒₛₑₜ-function₁[V] sUnion via boundedSUnion :=
  ⟨eval_boundedSUnion_iff⟩
instance boundedSInter.defined : ℒₛₑₜ-function₁[V] sInter via boundedSInter :=
  ⟨eval_boundedSInter_iff⟩
instance boundedPi1.defined : ℒₛₑₜ-function₁[V] kpair.π₁ via boundedPi1 :=
  ⟨eval_boundedPi1_iff⟩
instance boundedPi2.defined : ℒₛₑₜ-function₁[V] kpair.π₂ via boundedPi2 :=
  ⟨eval_boundedPi2_iff⟩
instance boundedValue.defined : ℒₛₑₜ-function₂[V] value via boundedValue :=
  ⟨eval_boundedValue_iff⟩

end LO.FirstOrder.SetTheory

