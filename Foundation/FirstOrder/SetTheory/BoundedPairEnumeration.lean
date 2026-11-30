module

public import Foundation.FirstOrder.SetTheory.GodelBasicOperationPresentations

@[expose] public section
namespace LO.FirstOrder.SetTheory

def pairComponentBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ (n + 4) :=
  ψ.subst (Fin.cases #2 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ.succ))))

/-- Enumerate both components of an actual Kuratowski pair. Every
witness is bounded by a member of the input; the bounded graph check
rejects arbitrary inputs which are not pairs. The body sees (x,y,old). -/
def boundedPairComponents {ξ : Type*} {n : ℕ} (p : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex p (membershipBex #0 (membershipBex (boundedLiftTerm 2 p)
    (membershipBex #0 (boundedKPairGraph (boundedLiftTerm 4 p) #2 #0 ⋏ pairComponentBody ψ))))

theorem boundedPairComponents_membershipBounded {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) {ψ : Semiformula ℒₛₑₜ ξ (n + 2)}
    (hψ : IsMembershipBounded ψ) : IsMembershipBounded (boundedPairComponents p ψ) :=
  .bex p (.bex #0 (.bex _ (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _) (hψ.subst _)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_pairComponentBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) (e : Fin n → V) (ε : ξ → V)
    (u x v y : V) :
    Semiformula.Evalm V (y :> v :> x :> u :> e) ε (pairComponentBody ψ) ↔
      Semiformula.Evalm V (x :> y :> e) ε ψ := by
  rw [pairComponentBody,Semiformula.eval_substs]
  have hValues : (fun i : Fin (n + 2) ↦
      ((Fin.cases #2 (Fin.cases #0 (fun j ↦ #(j.succ.succ.succ.succ))) :
        Fin (n + 2) → Semiterm ℒₛₑₜ ξ (n + 4)) i).valm V (y :> v :> x :> u :> e) ε) =
        (x :> y :> e) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [hValues]

theorem eval_boundedPairComponents {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) (ψ : Semiformula ℒₛₑₜ ξ (n + 2))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedPairComponents p ψ) ↔
      ∃ x y : V, p.valm V e ε = ⟨x,y⟩ₖ ∧ Semiformula.Evalm V (x :> y :> e) ε ψ := by
  have hLift2 (u x : V) :
      (boundedLiftTerm 2 p).valm V (x :> u :> e) ε = p.valm V e ε :=
    eval_boundedLiftTerm 2 ![x,u] e ε p
  have hGraph (u x v y : V) : Semiformula.Evalm V (y :> v :> x :> u :> e) ε
      (boundedKPairGraph (boundedLiftTerm 4 p) #2 #0) ↔ p.valm V e ε = ⟨x,y⟩ₖ := by
    rw [eval_boundedKPairGraph_iff]
    have h : (boundedLiftTerm 4 p).valm V (y :> v :> x :> u :> e) ε = p.valm V e ε :=
      eval_boundedLiftTerm 4 ![y,v,x,u] e ε p
    rw [h]
    rfl
  have hBody := eval_pairComponentBody ψ e ε
  simp only [boundedPairComponents,eval_membershipBex,LogicalConnective.HomClass.map_and,
    Semiterm.val_bvar,Matrix.cons_val_zero,hLift2,hGraph,hBody]
  constructor
  · rintro ⟨u,_hu,x,_hx,v,_hv,y,_hy,hPair,hψ⟩
    exact ⟨x,y,hPair,hψ⟩
  · rintro ⟨x,y,hPair,hψ⟩
    have hMember : doubleton x y ∈ p.valm V e ε := by
      rw [hPair]
      simp [kpair,← pair_eq_doubleton]
    exact ⟨doubleton x y,hMember,x,by simp,doubleton x y,hMember,y,by simp,hPair,hψ⟩

def pairRowBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ (n + 3) :=
  ψ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ))))

/-- Bounded enumeration of the actual pair rows of an arbitrary raw
relation. The original body remains opaque and receives just (x,y,old). -/
def boundedPairRows {ξ : Type*} {n : ℕ} (R : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (boundedPairComponents #0 (pairRowBody ψ))

theorem boundedPairRows_membershipBounded {ξ : Type*} {n : ℕ}
    (R : Semiterm ℒₛₑₜ ξ n) {ψ : Semiformula ℒₛₑₜ ξ (n + 2)}
    (hψ : IsMembershipBounded ψ) : IsMembershipBounded (boundedPairRows R ψ) :=
  .bex R (boundedPairComponents_membershipBounded #0 (hψ.subst _))

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_pairRowBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) (e : Fin n → V) (ε : ξ → V)
    (p x y : V) :
    Semiformula.Evalm V (x :> y :> p :> e) ε (pairRowBody ψ) ↔
      Semiformula.Evalm V (x :> y :> e) ε ψ := by
  rw [pairRowBody,Semiformula.eval_substs]
  have hValues : (fun i : Fin (n + 2) ↦
      ((Fin.cases #0 (Fin.cases #1 (fun j ↦ #(j.succ.succ.succ))) :
        Fin (n + 2) → Semiterm ℒₛₑₜ ξ (n + 3)) i).valm V (x :> y :> p :> e) ε) =
        (x :> y :> e) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [hValues]

theorem eval_boundedPairRows {ξ : Type*} {n : ℕ}
    (R : Semiterm ℒₛₑₜ ξ n) (ψ : Semiformula ℒₛₑₜ ξ (n + 2))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedPairRows R ψ) ↔
      ∃ x y : V, ⟨x,y⟩ₖ ∈ R.valm V e ε ∧ Semiformula.Evalm V (x :> y :> e) ε ψ := by
  have hBody := eval_pairRowBody ψ e ε
  simp only [boundedPairRows,eval_membershipBex,eval_boundedPairComponents,
    Semiterm.val_bvar,Matrix.cons_val_zero,hBody]
  constructor
  · rintro ⟨p,hp,x,y,rfl,hψ⟩
    exact ⟨x,y,hp,hψ⟩
  · rintro ⟨x,y,hxy,hψ⟩
    exact ⟨⟨x,y⟩ₖ,hxy,x,y,rfl,hψ⟩

end LO.FirstOrder.SetTheory

