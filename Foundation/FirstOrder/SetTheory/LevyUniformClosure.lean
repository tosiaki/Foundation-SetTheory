module

public import Foundation.FirstOrder.SetTheory.LevyUniformCollection
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe u v
variable {ξ : Type u}

namespace IsLevyFormula

/-- Transport a uniform classification along a uniform equivalence. -/
theorem of_equivalent {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ s φ) (h : ZFFormulaEquivalent.{u,v} φ ψ) :
    IsLevyFormula.{u,v} Γ s ψ := by
  obtain ⟨χ,hχ,hφχ⟩ := hφ
  exact ⟨χ,hχ,h.symm.trans hφχ⟩

theorem raise {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ s φ) : IsLevyFormula.{u,v} Γ.alt (s + 1) φ := by
  obtain ⟨ψ,hψ,hEq⟩ := hφ
  cases Γ
  · refine ⟨∀⁰ (Rew.bShift ▹ ψ),hψ.bShift.pi,?_⟩
    intro V _ _ _ _ e ε
    simpa only [Semiformula.eval_all,Semiformula.eval_bShift,forall_const] using hEq V e ε
  · refine ⟨∃⁰ (Rew.bShift ▹ ψ),hψ.bShift.sigma,?_⟩
    intro V _ _ _ _ e ε
    simpa only [Semiformula.eval_ex,Semiformula.eval_bShift,exists_const] using hEq V e ε

theorem of_zero {Γ Δ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ 0 φ) : IsLevyFormula.{u,v} Δ s φ := by
  induction s generalizing Δ with
  | zero =>
    obtain ⟨ψ,hψ,hEq⟩ := hφ
    exact ⟨ψ,.bounded Δ (IsLevyNormal.zero_iff.mp hψ),hEq⟩
  | succ s ih =>
    simpa using (ih (Δ := Δ.alt)).raise

theorem equal (Γ : Polarity) (s : ℕ) (t r : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u,v} Γ s (.rel Language.Set.Rel.eq ![t,r]) :=
  (of_bounded Γ (.rel _ _)).of_zero

theorem mem (Γ : Polarity) (s : ℕ) (t r : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u,v} Γ s (.rel Language.Set.Rel.mem ![t,r]) :=
  (of_bounded Γ (.rel _ _)).of_zero

theorem sigma_succ_iff {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} :
    IsLevyFormula.{u,v} 𝚺 (s + 1) φ ↔
      ∃ ψ : Semiformula ℒₛₑₜ ξ (k + 1),
        IsLevyNormal 𝚷 s ψ ∧ ZFFormulaEquivalent.{u,v} φ (∃⁰ ψ) := by
  constructor
  · rintro ⟨_,hψ,hEq⟩
    cases hψ with
    | sigma hψ => exact ⟨_,hψ,hEq⟩
  · rintro ⟨ψ,hψ,hEq⟩
    exact ⟨∃⁰ ψ,hψ.sigma,hEq⟩

theorem pi_succ_iff {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} :
    IsLevyFormula.{u,v} 𝚷 (s + 1) φ ↔
      ∃ ψ : Semiformula ℒₛₑₜ ξ (k + 1),
        IsLevyNormal 𝚺 s ψ ∧ ZFFormulaEquivalent.{u,v} φ (∀⁰ ψ) := by
  constructor
  · rintro ⟨_,hψ,hEq⟩
    cases hψ with
    | pi hψ => exact ⟨_,hψ,hEq⟩
  · rintro ⟨ψ,hψ,hEq⟩
    exact ⟨∀⁰ ψ,hψ.pi,hEq⟩

theorem neg_iff {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} :
    IsLevyFormula.{u,v} Γ s (∼ φ) ↔ IsLevyFormula.{u,v} Γ.alt s φ := by
  constructor
  · intro h
    simpa using h.neg
  · intro h
    simpa using h.neg

end IsLevyFormula

/-- Closure of a uniform formula class, quantified over all free-name
types in its syntax universe. It is a proved property, not a syntax rule. -/
structure UniformLevyClosureAt (Γ : Polarity) (s : ℕ) : Prop where
  conj : ∀ {ξ : Type u} {k} {φ ψ : Semiformula ℒₛₑₜ ξ k},
    IsLevyFormula.{u,v} Γ s φ → IsLevyFormula.{u,v} Γ s ψ →
      IsLevyFormula.{u,v} Γ s (φ ⋏ ψ)
  disj : ∀ {ξ : Type u} {k} {φ ψ : Semiformula ℒₛₑₜ ξ k},
    IsLevyFormula.{u,v} Γ s φ → IsLevyFormula.{u,v} Γ s ψ →
      IsLevyFormula.{u,v} Γ s (φ ⋎ ψ)
  ball : ∀ {ξ : Type u} {k} {φ : Semiformula ℒₛₑₜ ξ (k + 1)},
    IsLevyFormula.{u,v} Γ s φ → ∀ t : Semiterm ℒₛₑₜ ξ k,
      IsLevyFormula.{u,v} Γ s (membershipBall t φ)
  bex : ∀ {ξ : Type u} {k} {φ : Semiformula ℒₛₑₜ ξ (k + 1)},
    IsLevyFormula.{u,v} Γ s φ → ∀ t : Semiterm ℒₛₑₜ ξ k,
      IsLevyFormula.{u,v} Γ s (membershipBex t φ)

theorem UniformLevyClosureAt.dual {Γ : Polarity} {s : ℕ}
    (C : UniformLevyClosureAt.{u,v} Γ s) : UniformLevyClosureAt.{u,v} Γ.alt s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ξ k φ ψ hφ hψ
    have hφN : IsLevyFormula.{u,v} Γ s (∼ φ) := by simpa using hφ.neg
    have hψN : IsLevyFormula.{u,v} Γ s (∼ ψ) := by simpa using hψ.neg
    simpa using (C.disj hφN hψN).neg
  · intro ξ k φ ψ hφ hψ
    have hφN : IsLevyFormula.{u,v} Γ s (∼ φ) := by simpa using hφ.neg
    have hψN : IsLevyFormula.{u,v} Γ s (∼ ψ) := by simpa using hψ.neg
    simpa using (C.conj hφN hψN).neg
  · intro ξ k φ hφ t
    have hφN : IsLevyFormula.{u,v} Γ s (∼ φ) := by simpa using hφ.neg
    simpa [membershipBex,membershipBall] using (C.bex hφN t).neg
  · intro ξ k φ hφ t
    have hφN : IsLevyFormula.{u,v} Γ s (∼ φ) := by simpa using hφ.neg
    simpa [membershipBex,membershipBall] using (C.ball hφN t).neg

theorem uniformLevyClosure_zero (Γ : Polarity) : UniformLevyClosureAt.{u,v} Γ 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ξ k φ ψ ⟨χ,hχ,hφχ⟩ ⟨θ,hθ,hψθ⟩
    refine ⟨χ ⋏ θ,.bounded Γ ((IsLevyNormal.zero_iff.mp hχ).and
      (IsLevyNormal.zero_iff.mp hθ)),?_⟩
    intro V _ _ _ _ e ε
    exact and_congr (hφχ V e ε) (hψθ V e ε)
  · rintro ξ k φ ψ ⟨χ,hχ,hφχ⟩ ⟨θ,hθ,hψθ⟩
    refine ⟨χ ⋎ θ,.bounded Γ ((IsLevyNormal.zero_iff.mp hχ).or
      (IsLevyNormal.zero_iff.mp hθ)),?_⟩
    intro V _ _ _ _ e ε
    exact or_congr (hφχ V e ε) (hψθ V e ε)
  · rintro ξ k φ ⟨χ,hχ,hφχ⟩ t
    refine ⟨membershipBall t χ,.bounded Γ (.ball t (IsLevyNormal.zero_iff.mp hχ)),?_⟩
    intro V _ _ _ _ e ε
    simp only [eval_membershipBall]
    exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ hφχ V (x :> e) ε))
  · rintro ξ k φ ⟨χ,hχ,hφχ⟩ t
    refine ⟨membershipBex t χ,.bounded Γ (.bex t (IsLevyNormal.zero_iff.mp hχ)),?_⟩
    intro V _ _ _ _ e ε
    simp only [eval_membershipBex]
    exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ hφχ V (x :> e) ε))

/-- The components of a pair are decoded only by membership-bounded
quantifiers, uniformly for every opaque body in the given class. -/
theorem UniformLevyClosureAt.pairComponents {Γ : Polarity} {s : ℕ}
    (C : UniformLevyClosureAt.{u,v} Γ s)
    (p : Semiterm ℒₛₑₜ ξ k) {φ : Semiformula ℒₛₑₜ ξ (k + 2)}
    (hφ : IsLevyFormula.{u,v} Γ s φ) :
    IsLevyFormula.{u,v} Γ s (boundedPairComponents p φ) := by
  have hBody : IsLevyFormula.{u,v} Γ s (pairComponentBody φ) := by
    unfold pairComponentBody
    exact hφ.rew (Rew.subst _)
  have hGraph : IsLevyFormula.{u,v} Γ s
      (boundedKPairGraph (boundedLiftTerm 4 p) #2 #0) :=
    (IsLevyFormula.of_bounded Γ (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact C.bex (C.bex (C.bex (C.bex (C.conj hGraph hBody) #0)
    (boundedLiftTerm 2 p)) #0) p

/-- Two unrestricted witnesses are replaced by their Kuratowski pair.
No closure is added to the normal-form grammar. -/
theorem UniformLevyClosureAt.pairExists {s : ℕ}
    (C : UniformLevyClosureAt.{u,v} 𝚷 s)
    {φ : Semiformula ℒₛₑₜ ξ (k + 2)} (hφ : IsLevyFormula.{u,v} 𝚷 s φ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (∃⁰ (∃⁰ φ)) := by
  let ψ : Semiformula ℒₛₑₜ ξ (k + 3) :=
    φ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ))))
  have hψ : IsLevyFormula.{u,v} 𝚷 s ψ :=
    hφ.rew (Rew.subst _)
  apply (C.pairComponents #0 hψ).sigma.of_equivalent
  intro V _ _ _ _ e ε
  have hBody (x y p : V) :
      Semiformula.Evalm V (x :> y :> p :> e) ε ψ ↔
        Semiformula.Evalm V (x :> y :> e) ε φ := by
    dsimp only [ψ]
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Evalm V w ε φ)
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  simp only [Semiformula.eval_ex,eval_boundedPairComponents,Semiterm.val_bvar,
    Matrix.cons_val_zero,hBody]
  constructor
  · rintro ⟨p,x,y,_hPair,hφ⟩
    exact ⟨y,x,hφ⟩
  · rintro ⟨y,x,hφ⟩
    exact ⟨⟨x,y⟩ₖ,x,y,rfl,hφ⟩

private theorem uniformSigmaSucc_conj {s : ℕ}
    (C : UniformLevyClosureAt.{u,v} 𝚷 s)
    {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u,v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (φ ⋏ ψ) := by
  obtain ⟨χ,hχ,hφχ⟩ := IsLevyFormula.sigma_succ_iff.mp hφ
  obtain ⟨θ,hθ,hψθ⟩ := IsLevyFormula.sigma_succ_iff.mp hψ
  let χ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    χ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))
  let θ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    θ.subst (Fin.cases #1 (fun i ↦ #(i.succ.succ)))
  have hχ' : IsLevyFormula.{u,v} 𝚷 s χ' := (IsLevyFormula.of_normal hχ).rew (Rew.subst _)
  have hθ' : IsLevyFormula.{u,v} 𝚷 s θ' := (IsLevyFormula.of_normal hθ).rew (Rew.subst _)
  apply (C.pairExists (C.conj hχ' hθ')).of_equivalent
  intro V _ _ _ _ e ε
  have hχEval (x y : V) :
      Semiformula.Evalm V (x :> y :> e) ε χ' ↔
        Semiformula.Evalm V (x :> e) ε χ := by
    dsimp only [χ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Evalm V w ε χ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hθEval (x y : V) :
      Semiformula.Evalm V (x :> y :> e) ε θ' ↔
        Semiformula.Evalm V (y :> e) ε θ := by
    dsimp only [θ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Evalm V w ε θ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (∃ y x, Semiformula.Evalm V (x :> y :> e) ε χ' ∧
    Semiformula.Evalm V (x :> y :> e) ε θ') ↔ _
  rw [LogicalConnective.HomClass.map_and,hφχ V e ε,hψθ V e ε]
  simp only [Semiformula.eval_ex,hχEval,hθEval]
  constructor
  · rintro ⟨y,x,hx,hy⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨y,x,hx,hy⟩

private theorem uniformSigmaSucc_disj {s : ℕ}
    (C : UniformLevyClosureAt.{u,v} 𝚷 s)
    {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u,v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (φ ⋎ ψ) := by
  obtain ⟨χ,hχ,hφχ⟩ := IsLevyFormula.sigma_succ_iff.mp hφ
  obtain ⟨θ,hθ,hψθ⟩ := IsLevyFormula.sigma_succ_iff.mp hψ
  let χ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    χ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))
  let θ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    θ.subst (Fin.cases #1 (fun i ↦ #(i.succ.succ)))
  have hχ' : IsLevyFormula.{u,v} 𝚷 s χ' := (IsLevyFormula.of_normal hχ).rew (Rew.subst _)
  have hθ' : IsLevyFormula.{u,v} 𝚷 s θ' := (IsLevyFormula.of_normal hθ).rew (Rew.subst _)
  apply (C.pairExists (C.disj hχ' hθ')).of_equivalent
  intro V _ _ _ _ e ε
  have hχEval (x y : V) :
      Semiformula.Evalm V (x :> y :> e) ε χ' ↔
        Semiformula.Evalm V (x :> e) ε χ := by
    dsimp only [χ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Evalm V w ε χ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hθEval (x y : V) :
      Semiformula.Evalm V (x :> y :> e) ε θ' ↔
        Semiformula.Evalm V (y :> e) ε θ := by
    dsimp only [θ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Evalm V w ε θ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (∃ y x, Semiformula.Evalm V (x :> y :> e) ε χ' ∨
    Semiformula.Evalm V (x :> y :> e) ε θ') ↔ _
  rw [LogicalConnective.HomClass.map_or,hφχ V e ε,hψθ V e ε]
  simp only [Semiformula.eval_ex,hχEval,hθEval,exists_or,exists_const]
  rfl

private theorem uniformSigmaSucc_bex {s : ℕ}
    (C : UniformLevyClosureAt.{u,v} 𝚷 s)
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ) (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (membershipBex t φ) := by
  obtain ⟨χ,hχ,hφχ⟩ := IsLevyFormula.sigma_succ_iff.mp hφ
  have hMem : IsLevyFormula.{u,v} 𝚷 s
      (.rel Language.Set.Rel.mem ![#1,boundedLiftTerm 2 t]) :=
    IsLevyFormula.mem 𝚷 s _ _
  apply (C.pairExists (C.conj hMem (IsLevyFormula.of_normal hχ))).of_equivalent
  intro V _ _ _ _ e ε
  have hLift (y x : V) :
      (boundedLiftTerm 2 t).valm V (y :> x :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 2 ![y,x] e ε t
  have hMemEval (y x : V) :
      Semiformula.Evalm V (y :> x :> e) ε
        (.rel Language.Set.Rel.mem ![#1,boundedLiftTerm 2 t]) ↔ x ∈ t.valm V e ε := by
    change x ∈ (boundedLiftTerm 2 t).valm V (y :> x :> e) ε ↔ x ∈ t.valm V e ε
    rw [hLift]
  simp only [Semiformula.eval_ex,LogicalConnective.HomClass.map_and,hMemEval,
    eval_membershipBex]
  constructor
  · rintro ⟨x,y,hx,hχ⟩
    exact ⟨x,hx,(hφχ V (x :> e) ε).mpr ⟨y,hχ⟩⟩
  · rintro ⟨x,hx,hφ⟩
    obtain ⟨y,hy⟩ := (hφχ V (x :> e) ε).mp hφ
    exact ⟨x,y,hx,hy⟩

/-- Every level of the uniform Levy hierarchy is closed under finite
connectives and membership-bounded quantification. Normal forms are
chosen once, before the model or parameter assignment is given. -/
theorem uniformLevyClosure (Γ : Polarity) (s : ℕ) :
    UniformLevyClosureAt.{u,v} Γ s := by
  induction s generalizing Γ with
  | zero => exact uniformLevyClosure_zero Γ
  | succ s ih =>
    have C := ih 𝚷
    have hSigma : UniformLevyClosureAt.{u,v} 𝚺 (s + 1) :=
      ⟨uniformSigmaSucc_conj C,uniformSigmaSucc_disj C,
        levyUniformSigmaSuccessor_ball C.ball C.bex,uniformSigmaSucc_bex C⟩
    cases Γ
    · exact hSigma
    · exact hSigma.dual

namespace IsLevyFormula

theorem «and» {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ s φ) (hψ : IsLevyFormula.{u,v} Γ s ψ) :
    IsLevyFormula.{u,v} Γ s (φ ⋏ ψ) := (uniformLevyClosure Γ s).conj hφ hψ

theorem «or» {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ s φ) (hψ : IsLevyFormula.{u,v} Γ s ψ) :
    IsLevyFormula.{u,v} Γ s (φ ⋎ ψ) := (uniformLevyClosure Γ s).disj hφ hψ

theorem ball {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} Γ s φ) (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u,v} Γ s (membershipBall t φ) :=
  (uniformLevyClosure Γ s).ball hφ t

theorem bex {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} Γ s φ) (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u,v} Γ s (membershipBex t φ) :=
  (uniformLevyClosure Γ s).bex hφ t

theorem exs {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (∃⁰ φ) := by
  obtain ⟨χ,hχ,hφχ⟩ := sigma_succ_iff.mp hφ
  apply ((uniformLevyClosure 𝚷 s).pairExists (of_normal hχ)).of_equivalent
  intro V _ _ _ _ e ε
  change (∃ x y, Semiformula.Evalm V (y :> x :> e) ε χ) ↔ _
  constructor
  · rintro ⟨x,y,hχ⟩
    exact ⟨x,(hφχ V (x :> e) ε).mpr ⟨y,hχ⟩⟩
  · rintro ⟨x,hφ⟩
    obtain ⟨y,hy⟩ := (hφχ V (x :> e) ε).mp hφ
    exact ⟨x,y,hy⟩

theorem all {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚷 (s + 1) φ) :
    IsLevyFormula.{u,v} 𝚷 (s + 1) (∀⁰ φ) := by
  simpa using hφ.neg.exs.neg

theorem imp {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ.alt s φ) (hψ : IsLevyFormula.{u,v} Γ s ψ) :
    IsLevyFormula.{u,v} Γ s (φ ➝ ψ) := by
  have hφN : IsLevyFormula.{u,v} Γ s (∼ φ) := by simpa using hφ.neg
  exact hφN.or hψ

end IsLevyFormula
end LO.FirstOrder.SetTheory
