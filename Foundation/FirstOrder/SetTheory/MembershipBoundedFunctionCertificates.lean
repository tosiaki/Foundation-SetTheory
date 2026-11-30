module

public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Prepend a finite tuple without identifying it with an internal set.
The recursive arity n+k makes elimination of one fresh parameter literal. -/
def boundedPrefixEnvironment {W : Type*} {n : ℕ} :
    (k : ℕ) → (Fin k → W) → (Fin n → W) → (Fin (n + k) → W)
  | 0, _, e => e
  | k + 1, v, e => v 0 :> boundedPrefixEnvironment k (fun i ↦ v i.succ) e

def boundedLiftTerm {ξ : Type*} {n : ℕ} :
    (k : ℕ) → Semiterm ℒₛₑₜ ξ n → Semiterm ℒₛₑₜ ξ (n + k)
  | 0, t => t
  | k + 1, t => Rew.bShift (boundedLiftTerm k t)

def boundedPrefixTerm {ξ : Type*} {n : ℕ} :
    (k : ℕ) → Fin k → Semiterm ℒₛₑₜ ξ (n + k)
  | 0, i => Fin.elim0 i
  | k + 1, i => Fin.cases #0 (fun j ↦ Rew.bShift (boundedPrefixTerm k j)) i

/-- Add parameters after the distinguished variable zero, not before it. -/
def boundedLiftBody {ξ : Type*} {n : ℕ} :
    (k : ℕ) → Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ (n + k + 1)
  | 0, φ => φ
  | k + 1, φ => Rew.bShift.q ▹ boundedLiftBody k φ

theorem boundedLiftBody_membershipBounded {ξ : Type*} {n : ℕ}
    (k : ℕ) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedLiftBody k φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih => exact ih.rew Rew.bShift.q

variable {V : Type*} [SetStructure V]

theorem eval_boundedLiftTerm {ξ : Type*} {n : ℕ} (k : ℕ)
    (v : Fin k → V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) :
    (boundedLiftTerm k t).valm V (boundedPrefixEnvironment k v e) ε = t.valm V e ε := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [boundedLiftTerm,boundedPrefixEnvironment,Semiterm.val_bShift] using
      ih (fun i ↦ v i.succ)

theorem eval_boundedPrefixTerm {ξ : Type*} {n : ℕ} (k : ℕ)
    (v : Fin k → V) (e : Fin n → V) (ε : ξ → V) (i : Fin k) :
    (boundedPrefixTerm (ξ := ξ) (n := n) k i).valm V
      (boundedPrefixEnvironment k v e) ε = v i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · simpa only [boundedPrefixTerm,Fin.cases_succ,boundedPrefixEnvironment,
        Semiterm.val_bShift] using ih (fun i ↦ v i.succ) j

theorem eval_boundedLiftBody {ξ : Type*} {n : ℕ} (k : ℕ)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (z : V) (v : Fin k → V)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V (z :> boundedPrefixEnvironment k v e) ε (boundedLiftBody k φ) ↔
      Semiformula.Evalm V (z :> e) ε φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Semiformula.Evalm V
      (z :> v 0 :> boundedPrefixEnvironment k (fun i ↦ v i.succ) e) ε
      (Rew.bShift.q ▹ boundedLiftBody k φ) ↔ _
    rw [Semiformula.eval_rew_q]
    simpa only [Function.comp_def,Rew.bShift_bvar,Rew.bShift_fvar,
      Semiterm.val_bvar,Semiterm.val_fvar,Matrix.cons_val_succ] using ih (fun i ↦ v i.succ)

/-- A genuine bounded operation-elimination certificate. The data is an
actual syntax transformer for arbitrary bounded bodies and arbitrary free
parameters. A merely bounded graph of F does not supply this certificate.
In particular no unbounded existential intermediate values are inserted. -/
structure MembershipBoundedFunctionCertificate (ξ : Type*) {k : ℕ}
    (F : (Fin k → V) → V) where
  transform : {n : ℕ} → (Fin k → Semiterm ℒₛₑₜ ξ n) →
    Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n
  bounded : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
      IsMembershipBounded (transform t φ)
  eval : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
    ∀ (e : Fin n → V) (ε : ξ → V),
      Semiformula.Evalm V e ε (transform t φ) ↔
        Semiformula.Evalm V (F (fun i ↦ (t i).valm V e ε) :> e) ε φ

def MembershipBoundedFunctionCertificate.projection (ξ : Type*) {k : ℕ} (i : Fin k) :
    MembershipBoundedFunctionCertificate (V := V) ξ (fun v : Fin k → V ↦ v i) where
  transform t φ := φ.subst (t i :> Semiterm.bvar)
  bounded t φ hφ := hφ.subst (t i :> Semiterm.bvar)
  eval t φ _hφ e ε := by
    rw [Semiformula.eval_substs]
    have hv : (fun j ↦ ((t i :> Semiterm.bvar) j).valm V e ε) =
        ((t i).valm V e ε :> e) := by
      funext j
      exact Fin.cases rfl (fun _ ↦ rfl) j
    rw [hv]

/-- Eliminate a finite family of operation values by syntax transformers,
one fresh parameter at a time. No graph-existence quantifier is introduced. -/
def boundedEliminateFunctionValues {ξ : Type*} {l n : ℕ} :
    {k : ℕ} → (G : Fin k → (Fin l → V) → V) →
    (∀ i, MembershipBoundedFunctionCertificate ξ (G i)) →
    (Fin l → Semiterm ℒₛₑₜ ξ n) → Semiformula ℒₛₑₜ ξ (n + k) → Semiformula ℒₛₑₜ ξ n
  | 0, _G, _C, _t, φ => φ
  | k + 1, G, C, t, φ =>
    boundedEliminateFunctionValues (fun i ↦ G i.succ) (fun i ↦ C i.succ) t
      ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)

theorem boundedEliminateFunctionValues_membershipBounded {ξ : Type*} {l n k : ℕ}
    (G : Fin k → (Fin l → V) → V)
    (C : ∀ i, MembershipBoundedFunctionCertificate ξ (G i))
    (t : Fin l → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + k))
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedEliminateFunctionValues G C t φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    exact ih (fun i ↦ G i.succ) (fun i ↦ C i.succ)
      ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)
      ((C 0).bounded _ φ hφ)

theorem eval_boundedEliminateFunctionValues {ξ : Type*} {l n k : ℕ}
    (G : Fin k → (Fin l → V) → V)
    (C : ∀ i, MembershipBoundedFunctionCertificate ξ (G i))
    (t : Fin l → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + k))
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedEliminateFunctionValues G C t φ) ↔
      Semiformula.Evalm V
        (boundedPrefixEnvironment k (fun i ↦ G i (fun j ↦ (t j).valm V e ε)) e) ε φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Semiformula.Evalm V e ε
      (boundedEliminateFunctionValues (fun i ↦ G i.succ) (fun i ↦ C i.succ) t
        ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)) ↔ _
    rw [ih (fun i ↦ G i.succ) (fun i ↦ C i.succ)
      ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)
      ((C 0).bounded _ φ hφ)]
    rw [(C 0).eval (n := n + k) (fun j ↦ boundedLiftTerm k (t j)) φ hφ
      (boundedPrefixEnvironment k (fun i ↦ G i.succ (fun j ↦ (t j).valm V e ε)) e) ε]
    have hv : (fun j ↦ (boundedLiftTerm k (t j)).valm V
        (boundedPrefixEnvironment k (fun i ↦ G i.succ (fun j ↦ (t j).valm V e ε)) e) ε) =
        (fun j ↦ (t j).valm V e ε) := by
      funext j
      exact eval_boundedLiftTerm k _ e ε (t j)
    rw [hv]
    rfl

/-- Arbitrary finite simultaneous composition preserves genuine bounded
operation elimination. Intermediate values are substituted away, never
bound by unbounded existential graph calls. -/
def MembershipBoundedFunctionCertificate.comp {ξ : Type*} {k l : ℕ}
    {F : (Fin k → V) → V} {G : Fin k → (Fin l → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F)
    (D : ∀ i, MembershipBoundedFunctionCertificate ξ (G i)) :
    MembershipBoundedFunctionCertificate ξ (fun v ↦ F (fun i ↦ G i v)) where
  transform t φ := boundedEliminateFunctionValues G D t
    (C.transform (boundedPrefixTerm k) (boundedLiftBody k φ))
  bounded t φ hφ := boundedEliminateFunctionValues_membershipBounded G D t _
    (C.bounded _ _ (boundedLiftBody_membershipBounded k hφ))
  eval t φ hφ e ε := by
    rw [eval_boundedEliminateFunctionValues G D t _
      (C.bounded _ _ (boundedLiftBody_membershipBounded k hφ))]
    rw [C.eval _ _ (boundedLiftBody_membershipBounded k hφ)]
    have hv : (fun i ↦ (boundedPrefixTerm (ξ := ξ) (n := _) k i).valm V
        (boundedPrefixEnvironment k (fun i ↦ G i (fun j ↦ (t j).valm V e ε)) e) ε) =
        (fun i ↦ G i (fun j ↦ (t j).valm V e ε)) := by
      funext i
      exact eval_boundedPrefixTerm k _ e ε i
    rw [hv]
    exact eval_boundedLiftBody k φ _ _ e ε

def MembershipBoundedFunctionCertificate.congr {ξ : Type*} {k : ℕ}
    {F G : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (h : ∀ v, F v = G v) : MembershipBoundedFunctionCertificate ξ G where
  transform := C.transform
  bounded := C.bounded
  eval t φ hφ e ε := by
    simpa only [h] using C.eval t φ hφ e ε

def MembershipBoundedFunctionCertificate.graph {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (.rel Language.Eq.eq ![Rew.bShift z,#0])

theorem MembershipBoundedFunctionCertificate.graph_membershipBounded {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (C.graph z t) := C.bounded t _ (.rel _ _)

theorem MembershipBoundedFunctionCertificate.eval_graph {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (C.graph z t) ↔
      z.valm V e ε = F (fun i ↦ (t i).valm V e ε) := by
  rw [graph,C.eval t _ (.rel _ _)]
  change (Rew.bShift z).val (standardStructure V)
    (F (fun i ↦ (t i).valm V e ε) :> e) ε = F (fun i ↦ (t i).valm V e ε) ↔ _
  rw [Semiterm.val_bShift]

def MembershipBoundedFunctionCertificate.memRight {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (.rel Language.Set.Rel.mem ![Rew.bShift z,#0])

theorem MembershipBoundedFunctionCertificate.memRight_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (C.memRight z t) :=
  C.bounded t _ (.rel _ _)

theorem MembershipBoundedFunctionCertificate.eval_memRight {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (C.memRight z t) ↔
      z.valm V e ε ∈ F (fun i ↦ (t i).valm V e ε) := by
  rw [memRight,C.eval t _ (.rel _ _)]
  change (Rew.bShift z).val (standardStructure V)
    (F (fun i ↦ (t i).valm V e ε) :> e) ε ∈ F (fun i ↦ (t i).valm V e ε) ↔ _
  rw [Semiterm.val_bShift]

def MembershipBoundedFunctionCertificate.memLeft {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (.rel Language.Set.Rel.mem ![#0,Rew.bShift z])

theorem MembershipBoundedFunctionCertificate.memLeft_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (C.memLeft z t) :=
  C.bounded t _ (.rel _ _)

theorem MembershipBoundedFunctionCertificate.eval_memLeft {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (C.memLeft z t) ↔
      F (fun i ↦ (t i).valm V e ε) ∈ z.valm V e ε := by
  rw [memLeft,C.eval t _ (.rel _ _)]
  change F (fun i ↦ (t i).valm V e ε) ∈ (Rew.bShift z).val (standardStructure V)
    (F (fun i ↦ (t i).valm V e ε) :> e) ε ↔ _
  rw [Semiterm.val_bShift]

def MembershipBoundedFunctionCertificate.ball {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (membershipBall #0 (boundedLiftBody 1 φ))

theorem MembershipBoundedFunctionCertificate.ball_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (C.ball t φ) :=
  C.bounded t _ (.ball #0 (boundedLiftBody_membershipBounded 1 hφ))

theorem MembershipBoundedFunctionCertificate.eval_ball {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (C.ball t φ) ↔
      ∀ z ∈ F (fun i ↦ (t i).valm V e ε), Semiformula.Evalm V (z :> e) ε φ := by
  rw [ball,C.eval t _ (.ball #0 (boundedLiftBody_membershipBounded 1 hφ)),eval_membershipBall]
  change (∀ z ∈ F (fun i ↦ (t i).valm V e ε),
    Semiformula.Evalm V (z :> F (fun i ↦ (t i).valm V e ε) :> e) ε
      (boundedLiftBody 1 φ)) ↔ _
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _hz
  exact eval_boundedLiftBody 1 φ z ![F (fun i ↦ (t i).valm V e ε)] e ε

def MembershipBoundedFunctionCertificate.bex {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (membershipBex #0 (boundedLiftBody 1 φ))

theorem MembershipBoundedFunctionCertificate.bex_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (C.bex t φ) :=
  C.bounded t _ (.bex #0 (boundedLiftBody_membershipBounded 1 hφ))

theorem MembershipBoundedFunctionCertificate.eval_bex {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (C.bex t φ) ↔
      ∃ z ∈ F (fun i ↦ (t i).valm V e ε), Semiformula.Evalm V (z :> e) ε φ := by
  rw [bex,C.eval t _ (.bex #0 (boundedLiftBody_membershipBounded 1 hφ)),eval_membershipBex]
  change (∃ z ∈ F (fun i ↦ (t i).valm V e ε),
    Semiformula.Evalm V (z :> F (fun i ↦ (t i).valm V e ε) :> e) ε
      (boundedLiftBody 1 φ)) ↔ _
  apply exists_congr
  intro z
  apply and_congr_right
  intro _hz
  exact eval_boundedLiftBody 1 φ z ![F (fun i ↦ (t i).valm V e ε)] e ε

end LO.FirstOrder.SetTheory
