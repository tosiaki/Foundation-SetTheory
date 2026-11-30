module

public import Foundation.FirstOrder.SetTheory.LevyDefinabilityLifting
public import Foundation.FirstOrder.SetTheory.LevyCollectionNormalization
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Closure at one level is a proved property, not a constructor of the
strict alternating hierarchy. -/
structure LevyClosureAt (Γ : Polarity) (s : ℕ) : Prop where
  conj : ∀ {k} {P Q : (Fin k → V) → Prop}, LevyDefinable Γ s P →
    LevyDefinable Γ s Q → LevyDefinable Γ s (fun v ↦ P v ∧ Q v)
  disj : ∀ {k} {P Q : (Fin k → V) → Prop}, LevyDefinable Γ s P →
    LevyDefinable Γ s Q → LevyDefinable Γ s (fun v ↦ P v ∨ Q v)
  ball : ∀ {k} {P : (Fin (k + 1) → V) → Prop}, LevyDefinable Γ s P →
    ∀ i : Fin k, LevyDefinable Γ s (fun v ↦ ∀ x ∈ v i, P (x :> v))
  bex : ∀ {k} {P : (Fin (k + 1) → V) → Prop}, LevyDefinable Γ s P →
    ∀ i : Fin k, LevyDefinable Γ s (fun v ↦ ∃ x ∈ v i, P (x :> v))

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem LevyClosureAt.dual {Γ : Polarity} {s : ℕ}
    (C : LevyClosureAt (V := V) Γ s) : LevyClosureAt (V := V) Γ.alt s := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro k P Q hP hQ
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    have hQN : LevyDefinable Γ s (fun v ↦ ¬ Q v) := by simpa using hQ.not
    exact (C.disj hPN hQN).not.of_iff (fun v ↦ by simp)
  · intro k P Q hP hQ
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    have hQN : LevyDefinable Γ s (fun v ↦ ¬ Q v) := by simpa using hQ.not
    exact (C.conj hPN hQN).not.of_iff (fun v ↦ by
      constructor
      · intro h
        by_cases hp : P v
        · exact Or.inl hp
        · exact Or.inr (by by_contra hq; exact h ⟨hp,hq⟩)
      · rintro (hp | hq) ⟨hnp,hnq⟩
        · exact hnp hp
        · exact hnq hq)
  · intro k P hP i
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    exact (C.bex hPN i).not.of_iff (fun v ↦ by simp)
  · intro k P hP i
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    exact (C.ball hPN i).not.of_iff (fun v ↦ by simp)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem levyClosure_zero (Γ : Polarity) : LevyClosureAt (V := V) Γ 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro k P Q ⟨φ,hφ,hP⟩ ⟨ψ,hψ,hQ⟩
    have hφ := IsLevyNormal.zero_iff.mp hφ
    have hψ := IsLevyNormal.zero_iff.mp hψ
    exact ⟨φ ⋏ ψ,.bounded Γ (hφ.and hψ),fun v ↦ by simp only [LogicalConnective.HomClass.map_and];exact and_congr (hP v) (hQ v)⟩
  · rintro k P Q ⟨φ,hφ,hP⟩ ⟨ψ,hψ,hQ⟩
    have hφ := IsLevyNormal.zero_iff.mp hφ
    have hψ := IsLevyNormal.zero_iff.mp hψ
    exact ⟨φ ⋎ ψ,.bounded Γ (hφ.or hψ),fun v ↦ by simp only [LogicalConnective.HomClass.map_or];exact or_congr (hP v) (hQ v)⟩
  · rintro k P ⟨φ,hφ,hP⟩ i
    refine ⟨membershipBall #i φ,.bounded Γ (.ball #i (IsLevyNormal.zero_iff.mp hφ)),?_⟩
    intro v
    simpa only [eval_membershipBall,Semiterm.val_bvar] using
      forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ hP (x :> v)))
  · rintro k P ⟨φ,hφ,hP⟩ i
    refine ⟨membershipBex #i φ,.bounded Γ (.bex #i (IsLevyNormal.zero_iff.mp hφ)),?_⟩
    intro v
    simpa only [eval_membershipBex,Semiterm.val_bvar] using
      exists_congr (fun x ↦ and_congr_right (fun _ ↦ hP (x :> v)))

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Bounded decoding of a Kuratowski witness. This is where two
unrestricted existential witnesses can be represented by one. -/
theorem LevyClosureAt.pairComponents {Γ : Polarity} {s : ℕ}
    (C : LevyClosureAt (V := V) Γ s) {Q : (Fin (k + 2) → V) → Prop}
    (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v : Fin (k + 1) → V ↦
      ∃ x y, v 0 = ⟨x,y⟩ₖ ∧ Q (x :> y :> fun i ↦ v i.succ)) := by
  have hBody : LevyDefinable Γ s (fun w : Fin (k + 5) → V ↦
      Q (w 2 :> w 0 :> fun i ↦ w i.succ.succ.succ.succ.succ)) := by
    apply (hQ.reindex (Fin.cases 2 (Fin.cases 0 (fun i ↦ i.succ.succ.succ.succ.succ)))).of_iff
    intro w
    apply iff_of_eq
    apply congrArg Q
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hGraph : LevyDefinable Γ s (fun w : Fin (k + 5) → V ↦ w 4 = ⟨w 2,w 0⟩ₖ) := by
    apply ((LevyDefinable.of_bounded (Γ := Γ)
      (boundedKPairGraph_membershipBounded (#4 : Semiterm ℒₛₑₜ V (k + 5)) #2 #0) id).of_zero
        (Δ := Γ) (s := s)).of_iff
    intro w
    rw [eval_boundedKPairGraph_iff]
    rfl
  have h := C.bex (C.bex (C.bex (C.bex (C.conj hGraph hBody) (0 : Fin (k + 4)))
      (2 : Fin (k + 3))) (0 : Fin (k + 2))) (0 : Fin (k + 1))
  apply h.of_iff
  intro w
  change (∃ u ∈ w 0, ∃ x ∈ u, ∃ v ∈ w 0, ∃ y ∈ v,
      w 0 = ⟨x,y⟩ₖ ∧ Q (x :> y :> fun i ↦ w i.succ)) ↔ _
  constructor
  · rintro ⟨u,_hu,x,_hx,v,_hv,y,_hy,hPair,hQ⟩
    exact ⟨x,y,hPair,hQ⟩
  · rintro ⟨x,y,hPair,hQ⟩
    have hMember : doubleton x y ∈ w 0 := by
      rw [hPair]
      simp [kpair,← pair_eq_doubleton]
    exact ⟨doubleton x y,hMember,x,by simp,doubleton x y,hMember,y,by simp,hPair,hQ⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem LevyClosureAt.pairExists {s : ℕ}
    (C : LevyClosureAt (V := V) 𝚷 s) {Q : (Fin (k + 2) → V) → Prop}
    (hQ : IsPiDefinable s Q) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ x y, Q (x :> y :> v)) := by
  apply (C.pairComponents hQ).exists.of_iff
  intro v
  constructor
  · rintro ⟨p,x,y,_hPair,hQ⟩
    exact ⟨x,y,hQ⟩
  · rintro ⟨x,y,hQ⟩
    exact ⟨⟨x,y⟩ₖ,x,y,rfl,hQ⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem sigmaSucc_conj {s : ℕ} (C : LevyClosureAt (V := V) 𝚷 s)
    {P Q : (Fin k → V) → Prop}
    (hP : IsSigmaDefinable (s + 1) P) (hQ : IsSigmaDefinable (s + 1) Q) :
    IsSigmaDefinable (s + 1) (fun v ↦ P v ∧ Q v) := by
  obtain ⟨R,hR,hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  obtain ⟨S,hS,hQS⟩ := LevyDefinable.sigma_succ_iff.mp hQ
  have hR' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ R (w 0 :> fun i ↦ w i.succ.succ)) := by
    apply (hR.reindex (Fin.cases 0 (fun i ↦ i.succ.succ))).of_iff
    intro w
    apply iff_of_eq
    apply congrArg R
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hS' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ S (w 1 :> fun i ↦ w i.succ.succ)) := by
    apply (hS.reindex (Fin.cases 1 (fun i ↦ i.succ.succ))).of_iff
    intro w
    apply iff_of_eq
    apply congrArg S
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  apply (C.pairExists (C.conj hR' hS')).of_iff
  intro v
  change (∃ x y, R (x :> v) ∧ S (y :> v)) ↔ P v ∧ Q v
  rw [hPR,hQS]
  constructor
  · rintro ⟨x,y,hx,hy⟩; exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩; exact ⟨x,y,hx,hy⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem sigmaSucc_disj {s : ℕ} (C : LevyClosureAt (V := V) 𝚷 s)
    {P Q : (Fin k → V) → Prop}
    (hP : IsSigmaDefinable (s + 1) P) (hQ : IsSigmaDefinable (s + 1) Q) :
    IsSigmaDefinable (s + 1) (fun v ↦ P v ∨ Q v) := by
  obtain ⟨R,hR,hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  obtain ⟨S,hS,hQS⟩ := LevyDefinable.sigma_succ_iff.mp hQ
  have hR' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ R (w 0 :> fun i ↦ w i.succ.succ)) := by
    apply (hR.reindex (Fin.cases 0 (fun i ↦ i.succ.succ))).of_iff
    intro w; apply iff_of_eq; apply congrArg R; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  have hS' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ S (w 1 :> fun i ↦ w i.succ.succ)) := by
    apply (hS.reindex (Fin.cases 1 (fun i ↦ i.succ.succ))).of_iff
    intro w; apply iff_of_eq; apply congrArg S; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  apply (C.pairExists (C.disj hR' hS')).of_iff
  intro v
  change (∃ x y, R (x :> v) ∨ S (y :> v)) ↔ P v ∨ Q v
  rw [hPR,hQS]
  simp only [exists_or,exists_const]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem sigmaSucc_bex {s : ℕ} (C : LevyClosureAt (V := V) 𝚷 s)
    {P : (Fin (k + 1) → V) → Prop} (hP : IsSigmaDefinable (s + 1) P) (i : Fin k) :
    IsSigmaDefinable (s + 1) (fun v ↦ ∃ x ∈ v i, P (x :> v)) := by
  obtain ⟨R,hR,hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  have hMem := LevyDefinable.mem (V := V) 𝚷 s (1 : Fin (k + 2)) i.succ.succ
  apply (C.pairExists (C.conj hMem hR)).of_iff
  intro v
  change (∃ y x, x ∈ v i ∧ R (y :> x :> v)) ↔ ∃ x ∈ v i, P (x :> v)
  constructor
  · rintro ⟨y,x,hx,hR⟩; exact ⟨x,hx,(hPR _).mpr ⟨y,hR⟩⟩
  · rintro ⟨x,hx,hP⟩
    obtain ⟨y,hy⟩ := (hPR _).mp hP
    exact ⟨y,x,hx,hy⟩

theorem levyClosure (Γ : Polarity) (s : ℕ) : LevyClosureAt (V := V) Γ s := by
  induction s generalizing Γ with
  | zero => exact levyClosure_zero Γ
  | succ s ih =>
    have C := ih 𝚷
    have hSigma : LevyClosureAt (V := V) 𝚺 (s + 1) :=
      ⟨sigmaSucc_conj C,sigmaSucc_disj C,levySigmaSuccessor_ball C.ball C.bex,sigmaSucc_bex C⟩
    cases Γ
    · exact hSigma
    · exact hSigma.dual

namespace LevyDefinable
theorem «and» {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v ↦ P v ∧ Q v) := (levyClosure Γ s).conj hP hQ

theorem «or» {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v ↦ P v ∨ Q v) := (levyClosure Γ s).disj hP hQ

theorem ball {Γ : Polarity} {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : LevyDefinable Γ s P) (i : Fin k) :
    LevyDefinable Γ s (fun v ↦ ∀ x ∈ v i, P (x :> v)) := (levyClosure Γ s).ball hP i

theorem bex {Γ : Polarity} {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : LevyDefinable Γ s P) (i : Fin k) :
    LevyDefinable Γ s (fun v ↦ ∃ x ∈ v i, P (x :> v)) := (levyClosure Γ s).bex hP i

/-- Unrestricted existential closure starts at Sigma-one, not Delta-zero. -/
theorem exs {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : IsSigmaDefinable (s + 1) P) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ x, P (x :> v)) := by
  obtain ⟨R,hR,hPR⟩ := sigma_succ_iff.mp hP
  apply ((levyClosure 𝚷 s).pairExists hR).of_iff
  intro v
  change (∃ y x, R (y :> x :> v)) ↔ ∃ x, P (x :> v)
  constructor
  · rintro ⟨y,x,hR⟩; exact ⟨x,(hPR _).mpr ⟨y,hR⟩⟩
  · rintro ⟨x,hP⟩
    obtain ⟨y,hy⟩ := (hPR _).mp hP
    exact ⟨y,x,hy⟩

theorem all {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : IsPiDefinable (s + 1) P) :
    IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∀ x, P (x :> v)) := by
  classical
  exact hP.not.exs.not.of_iff (fun v ↦ by simp)

theorem imp {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ.alt s P) (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v ↦ P v → Q v) := by
  have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
  exact (hPN.or hQ).of_iff (fun v ↦ by
    classical
    constructor
    · rintro (hn | hq) hp
      · exact False.elim (hn hp)
      · exact hq
    · intro h
      by_cases hp : P v
      · exact Or.inr (h hp)
      · exact Or.inl hp)

end LevyDefinable
end LO.FirstOrder.SetTheory
