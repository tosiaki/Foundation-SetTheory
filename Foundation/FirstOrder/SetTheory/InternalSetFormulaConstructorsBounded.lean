module

public import Foundation.FirstOrder.SetTheory.InternalSetTermsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Check a right-payload predicate while reconstructing a pair. The
payload is witnessed inside a member of the output itself, so every
existential is intrinsically bounded even on arbitrary raw inputs. -/
def boundedKPairPayloadGraph (y a : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex y (membershipBex #0
    (boundedKPairGraph (Rew.bShift (Rew.bShift y)) (Rew.bShift (Rew.bShift a)) #0 ⋏
      φ.subst (#0 :> fun i ↦ #i.succ.succ)))

theorem boundedKPairPayloadGraph_membershipBounded
    (y a : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedKPairPayloadGraph y a φ) :=
  .bex y (.bex #0 (.and (boundedKPairGraph_membershipBounded _ _ _) (hφ.subst _)))

/-- The same intrinsic payload bound for a fixed finite constructor tag.
The existing support-free tagged-pair checker supplies the tag witness. -/
def boundedTaggedPayloadGraph (k : ℕ) (y : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex y (membershipBex #0
    (boundedTaggedKPairGraph k (Rew.bShift (Rew.bShift y)) #0 ⋏
      φ.subst (#0 :> fun i ↦ #i.succ.succ)))

theorem boundedTaggedPayloadGraph_membershipBounded (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedTaggedPayloadGraph k y φ) :=
  .bex y (.bex #0 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _) (hφ.subst _)))

/-- Exact raw atom layout: polarity, arity two, relation, and the
two-term list terminated by the native empty set. -/
def boundedInternalSetAtomGraph (k : ℕ) (y r t u : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedPayloadGraph k y
    (boundedTaggedPayloadGraph 2 #0
      (boundedKPairPayloadGraph #0 (Rew.bShift (Rew.bShift r))
        (boundedKPairPayloadGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift t)))
          (boundedKPairPayloadGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift u))))
            (boundedNumeralGraph 0 #0)))))

theorem boundedInternalSetAtomGraph_membershipBounded (k : ℕ)
    (y r t u : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetAtomGraph k y r t u) :=
  boundedTaggedPayloadGraph_membershipBounded _ _
    (boundedTaggedPayloadGraph_membershipBounded _ _
      (boundedKPairPayloadGraph_membershipBounded _ _
        (boundedKPairPayloadGraph_membershipBounded _ _
          (boundedKPairPayloadGraph_membershipBounded _ _
            (boundedNumeralGraph_membershipBounded _ _)))))

def boundedInternalSetBinaryGraph (k : ℕ) (y a b : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedPayloadGraph k y (boundedKPairGraph #0 (Rew.bShift a) (Rew.bShift b))

theorem boundedInternalSetBinaryGraph_membershipBounded (k : ℕ)
    (y a b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetBinaryGraph k y a b) :=
  boundedTaggedPayloadGraph_membershipBounded _ _ (boundedKPairGraph_membershipBounded _ _ _)

def boundedInternalSetConstantGraph (k : ℕ) (y : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedPayloadGraph k y (boundedNumeralGraph 0 #0)

theorem boundedInternalSetConstantGraph_membershipBounded (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetConstantGraph k y) :=
  boundedTaggedPayloadGraph_membershipBounded _ _ (boundedNumeralGraph_membershipBounded _ _)

def boundedInternalSetRelGraph (y r t u : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetAtomGraph 0 y r t u

theorem boundedInternalSetRelGraph_membershipBounded
    (y r t u : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetRelGraph y r t u) :=
  boundedInternalSetAtomGraph_membershipBounded 0 y r t u

def boundedInternalSetNRelGraph (y r t u : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetAtomGraph 1 y r t u

theorem boundedInternalSetNRelGraph_membershipBounded
    (y r t u : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetNRelGraph y r t u) :=
  boundedInternalSetAtomGraph_membershipBounded 1 y r t u

def boundedInternalSetAndGraph (y a b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetBinaryGraph 4 y a b

theorem boundedInternalSetAndGraph_membershipBounded
    (y a b : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetAndGraph y a b) :=
  boundedInternalSetBinaryGraph_membershipBounded 4 y a b

def boundedInternalSetOrGraph (y a b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetBinaryGraph 5 y a b

theorem boundedInternalSetOrGraph_membershipBounded
    (y a b : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetOrGraph y a b) :=
  boundedInternalSetBinaryGraph_membershipBounded 5 y a b

def boundedInternalSetAllGraph (y p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedKPairGraph 6 y p

theorem boundedInternalSetAllGraph_membershipBounded
    (y p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetAllGraph y p) :=
  boundedTaggedKPairGraph_membershipBounded 6 y p

def boundedInternalSetExsGraph (y p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedKPairGraph 7 y p

theorem boundedInternalSetExsGraph_membershipBounded
    (y p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetExsGraph y p) :=
  boundedTaggedKPairGraph_membershipBounded 7 y p

def boundedInternalSetVerumGraph (y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetConstantGraph 2 y

theorem boundedInternalSetVerumGraph_membershipBounded
    (y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetVerumGraph y) :=
  boundedInternalSetConstantGraph_membershipBounded 2 y

def boundedInternalSetFalsumGraph (y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetConstantGraph 3 y

theorem boundedInternalSetFalsumGraph_membershipBounded
    (y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetFalsumGraph y) :=
  boundedInternalSetConstantGraph_membershipBounded 3 y

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetRel : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetRelGraph #0 #1 #2 #3

theorem boundedInternalSetRel_membershipBounded : IsMembershipBounded boundedInternalSetRel :=
  boundedInternalSetRelGraph_membershipBounded _ _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetNRel : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetNRelGraph #0 #1 #2 #3

theorem boundedInternalSetNRel_membershipBounded : IsMembershipBounded boundedInternalSetNRel :=
  boundedInternalSetNRelGraph_membershipBounded _ _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetAnd : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetAndGraph #0 #1 #2

theorem boundedInternalSetAnd_membershipBounded : IsMembershipBounded boundedInternalSetAnd :=
  boundedInternalSetAndGraph_membershipBounded _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetOr : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetOrGraph #0 #1 #2

theorem boundedInternalSetOr_membershipBounded : IsMembershipBounded boundedInternalSetOr :=
  boundedInternalSetOrGraph_membershipBounded _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetAll : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetAllGraph #0 #1

theorem boundedInternalSetAll_membershipBounded : IsMembershipBounded boundedInternalSetAll :=
  boundedInternalSetAllGraph_membershipBounded _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetExs : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetExsGraph #0 #1

theorem boundedInternalSetExs_membershipBounded : IsMembershipBounded boundedInternalSetExs :=
  boundedInternalSetExsGraph_membershipBounded _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetVerum : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetVerumGraph #0

theorem boundedInternalSetVerum_membershipBounded : IsMembershipBounded boundedInternalSetVerum :=
  boundedInternalSetVerumGraph_membershipBounded _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetFalsum : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetFalsumGraph #0

theorem boundedInternalSetFalsum_membershipBounded : IsMembershipBounded boundedInternalSetFalsum :=
  boundedInternalSetFalsumGraph_membershipBounded _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_payload_reindex (b v : V) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ (((#0 :> fun j : Fin n ↦ #j.succ.succ) :
      Fin (n + 1) → Semiterm ℒₛₑₜ ξ (n + 2)) i).valm V (b :> v :> e) ε) = (b :> e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem eval_boundedKPairPayloadGraph_iff
    (y a : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedKPairPayloadGraph y a φ) ↔
      ∃ b, y.valm V e ε = ⟨a.valm V e ε,b⟩ₖ ∧
        Semiformula.Evalm V (b :> e) ε φ := by
  have hRaw : Semiformula.Evalm V e ε (boundedKPairPayloadGraph y a φ) ↔
      ∃ v ∈ y.valm V e ε, ∃ b ∈ v,
        y.valm V e ε = ⟨a.valm V e ε,b⟩ₖ ∧
          Semiformula.Evalm V (b :> e) ε φ := by
    simp [boundedKPairPayloadGraph,eval_boundedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨v,_hv,b,_hb,hy,hφ⟩
    exact ⟨b,hy,hφ⟩
  · rintro ⟨b,hy,hφ⟩
    exact ⟨doubleton (a.valm V e ε) b,by simp [hy,kpair,← pair_eq_doubleton],b,by simp,hy,hφ⟩

theorem eval_boundedTaggedPayloadGraph_iff (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedTaggedPayloadGraph k y φ) ↔
      ∃ b, y.valm V e ε = ⟨(k : V),b⟩ₖ ∧
        Semiformula.Evalm V (b :> e) ε φ := by
  have hRaw : Semiformula.Evalm V e ε (boundedTaggedPayloadGraph k y φ) ↔
      ∃ v ∈ y.valm V e ε, ∃ b ∈ v,
        y.valm V e ε = ⟨(k : V),b⟩ₖ ∧
          Semiformula.Evalm V (b :> e) ε φ := by
    simp [boundedTaggedPayloadGraph,eval_boundedTaggedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨v,_hv,b,_hb,hy,hφ⟩
    exact ⟨b,hy,hφ⟩
  · rintro ⟨b,hy,hφ⟩
    exact ⟨doubleton (k : V) b,by simp [hy,kpair,← pair_eq_doubleton],b,by simp,hy,hφ⟩

theorem eval_boundedInternalSetAtomGraph_iff (k : ℕ)
    (y r t u : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetAtomGraph k y r t u) ↔
      y.valm V e ε = ⟨(k : V),⟨(2 : V),⟨r.valm V e ε,
        ⟨t.valm V e ε,⟨u.valm V e ε,(∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ := by
  simp [boundedInternalSetAtomGraph,eval_boundedTaggedPayloadGraph_iff,
    eval_boundedKPairPayloadGraph_iff,eval_boundedNumeralGraph_iff,zero_def]

theorem eval_boundedInternalSetBinaryGraph_iff (k : ℕ)
    (y a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetBinaryGraph k y a b) ↔
      y.valm V e ε = ⟨(k : V),⟨a.valm V e ε,b.valm V e ε⟩ₖ⟩ₖ := by
  simp [boundedInternalSetBinaryGraph,eval_boundedTaggedPayloadGraph_iff,
    eval_boundedKPairGraph_iff]

theorem eval_boundedInternalSetConstantGraph_iff (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetConstantGraph k y) ↔
      y.valm V e ε = ⟨(k : V),(∅ : V)⟩ₖ := by
  simp [boundedInternalSetConstantGraph,eval_boundedTaggedPayloadGraph_iff,
    eval_boundedNumeralGraph_iff,zero_def]

theorem eval_boundedInternalSetRelGraph_iff
    (y r t u : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetRelGraph y r t u) ↔
      y.valm V e ε = internalSetRel (r.valm V e ε) (t.valm V e ε) (u.valm V e ε) := by
  simpa only [boundedInternalSetRelGraph,internalSetRel] using
    eval_boundedInternalSetAtomGraph_iff 0 y r t u e ε

theorem eval_boundedInternalSetNRelGraph_iff
    (y r t u : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetNRelGraph y r t u) ↔
      y.valm V e ε = internalSetNRel (r.valm V e ε) (t.valm V e ε) (u.valm V e ε) := by
  simpa only [boundedInternalSetNRelGraph,internalSetNRel] using
    eval_boundedInternalSetAtomGraph_iff 1 y r t u e ε

theorem eval_boundedInternalSetAndGraph_iff
    (y a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetAndGraph y a b) ↔
      y.valm V e ε = internalSetAnd (a.valm V e ε) (b.valm V e ε) := by
  simpa only [boundedInternalSetAndGraph,internalSetAnd] using
    eval_boundedInternalSetBinaryGraph_iff 4 y a b e ε

theorem eval_boundedInternalSetOrGraph_iff
    (y a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetOrGraph y a b) ↔
      y.valm V e ε = internalSetOr (a.valm V e ε) (b.valm V e ε) := by
  simpa only [boundedInternalSetOrGraph,internalSetOr] using
    eval_boundedInternalSetBinaryGraph_iff 5 y a b e ε

theorem eval_boundedInternalSetAllGraph_iff
    (y p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetAllGraph y p) ↔
      y.valm V e ε = internalSetAll (p.valm V e ε) := by
  simpa only [boundedInternalSetAllGraph,internalSetAll] using
    eval_boundedTaggedKPairGraph_iff 6 y p e ε

theorem eval_boundedInternalSetExsGraph_iff
    (y p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetExsGraph y p) ↔
      y.valm V e ε = internalSetExs (p.valm V e ε) := by
  simpa only [boundedInternalSetExsGraph,internalSetExs] using
    eval_boundedTaggedKPairGraph_iff 7 y p e ε

theorem eval_boundedInternalSetVerumGraph_iff
    (y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetVerumGraph y) ↔
      y.valm V e ε = internalSetVerum := by
  simpa only [boundedInternalSetVerumGraph,internalSetVerum] using
    eval_boundedInternalSetConstantGraph_iff 2 y e ε

theorem eval_boundedInternalSetFalsumGraph_iff
    (y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInternalSetFalsumGraph y) ↔
      y.valm V e ε = internalSetFalsum := by
  simpa only [boundedInternalSetFalsumGraph,internalSetFalsum] using
    eval_boundedInternalSetConstantGraph_iff 3 y e ε

@[simp] theorem eval_boundedInternalSetRel_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetRel ↔ e 0 = internalSetRel (e 1) (e 2) (e 3) :=
  eval_boundedInternalSetRelGraph_iff #0 #1 #2 #3 e Empty.elim

instance boundedInternalSetRel.defined :
    ℒₛₑₜ-function₃[V] internalSetRel via boundedInternalSetRel :=
  ⟨eval_boundedInternalSetRel_iff⟩

theorem eval_boundedInternalSetRel_iff_original (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetRel ↔ V ⊧/e internalSetRel.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetNRel_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetNRel ↔ e 0 = internalSetNRel (e 1) (e 2) (e 3) :=
  eval_boundedInternalSetNRelGraph_iff #0 #1 #2 #3 e Empty.elim

instance boundedInternalSetNRel.defined :
    ℒₛₑₜ-function₃[V] internalSetNRel via boundedInternalSetNRel :=
  ⟨eval_boundedInternalSetNRel_iff⟩

theorem eval_boundedInternalSetNRel_iff_original (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetNRel ↔ V ⊧/e internalSetNRel.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetAnd_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetAnd ↔ e 0 = internalSetAnd (e 1) (e 2) :=
  eval_boundedInternalSetAndGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetAnd.defined :
    ℒₛₑₜ-function₂[V] internalSetAnd via boundedInternalSetAnd :=
  ⟨eval_boundedInternalSetAnd_iff⟩

theorem eval_boundedInternalSetAnd_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetAnd ↔ V ⊧/e internalSetAnd.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetOr_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetOr ↔ e 0 = internalSetOr (e 1) (e 2) :=
  eval_boundedInternalSetOrGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetOr.defined :
    ℒₛₑₜ-function₂[V] internalSetOr via boundedInternalSetOr :=
  ⟨eval_boundedInternalSetOr_iff⟩

theorem eval_boundedInternalSetOr_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetOr ↔ V ⊧/e internalSetOr.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetAll_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetAll ↔ e 0 = internalSetAll (e 1) :=
  eval_boundedInternalSetAllGraph_iff #0 #1 e Empty.elim

instance boundedInternalSetAll.defined :
    ℒₛₑₜ-function₁[V] internalSetAll via boundedInternalSetAll :=
  ⟨eval_boundedInternalSetAll_iff⟩

theorem eval_boundedInternalSetAll_iff_original (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetAll ↔ V ⊧/e internalSetAll.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetExs_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetExs ↔ e 0 = internalSetExs (e 1) :=
  eval_boundedInternalSetExsGraph_iff #0 #1 e Empty.elim

instance boundedInternalSetExs.defined :
    ℒₛₑₜ-function₁[V] internalSetExs via boundedInternalSetExs :=
  ⟨eval_boundedInternalSetExs_iff⟩

theorem eval_boundedInternalSetExs_iff_original (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetExs ↔ V ⊧/e internalSetExs.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetVerum_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetVerum ↔ e 0 = internalSetVerum :=
  eval_boundedInternalSetVerumGraph_iff #0 e Empty.elim

instance boundedInternalSetVerum.defined :
    ℒₛₑₜ-function₀[V] (internalSetVerum : V) via boundedInternalSetVerum :=
  ⟨eval_boundedInternalSetVerum_iff⟩

theorem eval_boundedInternalSetVerum_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetVerum ↔ V ⊧/e internalSetVerum.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetFalsum_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFalsum ↔ e 0 = internalSetFalsum :=
  eval_boundedInternalSetFalsumGraph_iff #0 e Empty.elim

instance boundedInternalSetFalsum.defined :
    ℒₛₑₜ-function₀[V] (internalSetFalsum : V) via boundedInternalSetFalsum :=
  ⟨eval_boundedInternalSetFalsum_iff⟩

theorem eval_boundedInternalSetFalsum_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFalsum ↔ V ⊧/e internalSetFalsum.dfn := by
  simp

end LO.FirstOrder.SetTheory
