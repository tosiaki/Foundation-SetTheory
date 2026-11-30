module

public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting
public import Foundation.FirstOrder.SetTheory.InternalEvaluationQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Erase the distinguished free carrier name. `none` in the result
marks that carrier; every ordinary term is retained over the smaller
free-name type. The pure set language has no function symbols. -/
def eraseCarrierTerm {ξ : Type*} {n : ℕ} :
    Semiterm ℒₛₑₜ (Option ξ) n → Option (Semiterm ℒₛₑₜ ξ n)
  | .bvar i => some (.bvar i)
  | .fvar none => none
  | .fvar (some i) => some (.fvar i)
  | .func f _ => Empty.elim f

/-- Literal carrier-free atomic syntax. Ordinary variables range over
members of the transitive carrier, so membership in the carrier is true
and equality with, or membership of, the carrier is false. -/
def carrierEliminationAtom {ξ : Type*} {n : ℕ}
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ n)) :
    Semiformula ℒₛₑₜ ξ n :=
  match r,u,v with
  | .eq,none,none => ⊤
  | .eq,none,some _ => ⊥
  | .eq,some _,none => ⊥
  | .eq,some u,some v => .rel .eq ![u,v]
  | .mem,none,none => ⊥
  | .mem,none,some _ => ⊥
  | .mem,some _,none => ⊤
  | .mem,some u,some v => .rel .mem ![u,v]

variable {V : Type*} [SetStructure V]

private def erasedCarrierValue {ξ : Type*} {n : ℕ} (A : V)
    (e : Fin n → V) (ε : ξ → V) : Option (Semiterm ℒₛₑₜ ξ n) → V
  | none => A
  | some t => t.valm V e ε

private theorem erasedCarrierValue_term {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ (Option ξ) n) :
    erasedCarrierValue A e ε (eraseCarrierTerm t) =
      t.valm V e (setRelativizedAssignment A ε) := by
  cases t with
  | bvar i => rfl
  | fvar i => cases i <;> rfl
  | func f _ => exact Empty.elim f

private theorem ordinaryTerm_value_mem {ξ : Type*} {n : ℕ}
    {A : V} (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) (t : Semiterm ℒₛₑₜ ξ n) :
    t.valm V e ε ∈ A := by
  cases t with
  | bvar i => exact he i
  | fvar i => exact hε i
  | func f _ => exact Empty.elim f

private theorem eval_carrierAtom_neg {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (r : Language.Set.Rel 2)
    (u v : Option (Semiterm ℒₛₑₜ ξ n)) :
    evalInSet A e ε (∼ carrierEliminationAtom r u v) ↔
      ¬ evalInSet A e ε (carrierEliminationAtom r u v) := by
  cases r <;> cases u <;> cases v <;>
    simp [carrierEliminationAtom,evalInSet,Semiformula.relativizeToSet,
      Semiformula.eval_nrel,Semiformula.eval_rel]

private theorem evalInSet_carrierBall {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (membershipBall t ψ) ↔
      ∀ x ∈ A, x ∈ t.valm V e ε → evalInSet A (x :> e) ε ψ := by
  simp only [membershipBall,evalInSet_all_iff,evalInSet_or_iff,evalInSet_nrel_iff]
  simp [Semiformula.eval_nrel,standardStructure,Semiterm.val_bShift,
    ← imp_iff_not_or]

private theorem evalInSet_carrierBex {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (membershipBex t ψ) ↔
      ∃ x ∈ A, x ∈ t.valm V e ε ∧ evalInSet A (x :> e) ε ψ := by
  simp only [membershipBex,evalInSet_exs_iff,evalInSet_and_iff,evalInSet_rel_iff]
  simp [Semiformula.eval_rel,standardStructure,Semiterm.val_bShift]

variable [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem eval_carrierAtom_values {ξ : Type*} {n : ℕ}
    {A : V} (hA : IsTransitive A) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) (r : Language.Set.Rel 2)
    (u v : Option (Semiterm ℒₛₑₜ ξ n)) :
    evalInSet A e ε (carrierEliminationAtom r u v) ↔
      (standardStructure V).rel r ![erasedCarrierValue A e ε u,erasedCarrierValue A e ε v] := by
  cases r with
  | eq =>
    cases u with
    | none =>
      cases v with
      | none => exact iff_of_true True.intro rfl
      | some v =>
        change False ↔ A = v.valm V e ε
        constructor
        · exact False.elim
        · intro h
          have hv := ordinaryTerm_value_mem e ε he hε v
          rw [← h] at hv
          exact mem_irrefl A hv
    | some u =>
      cases v with
      | none =>
        change False ↔ u.valm V e ε = A
        constructor
        · exact False.elim
        · intro h
          have hu := ordinaryTerm_value_mem e ε he hε u
          rw [h] at hu
          exact mem_irrefl A hu
      | some v => exact evalInSet_rel_iff A e ε .eq ![u,v]
  | mem =>
    cases u with
    | none =>
      cases v with
      | none => exact iff_of_false id (mem_irrefl A)
      | some v =>
        change False ↔ A ∈ v.valm V e ε
        constructor
        · exact False.elim
        · intro h
          exact mem_irrefl A (hA.transitive _ (ordinaryTerm_value_mem e ε he hε v) A h)
    | some u =>
      cases v with
      | none => exact iff_of_true True.intro (ordinaryTerm_value_mem e ε he hε u)
      | some v => exact evalInSet_rel_iff A e ε .mem ![u,v]

/-- Every carrier/ordinary combination is evaluated exactly by the
literal carrier-free atomic formula, including repeated variables. -/
theorem eval_carrierEliminationAtom {ξ : Type*} {n : ℕ}
    {A : V} (hA : IsTransitive A) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) (r : Language.Set.Rel 2)
    (v : Fin 2 → Semiterm ℒₛₑₜ (Option ξ) n) :
    evalInSet A e ε (carrierEliminationAtom r (eraseCarrierTerm (v 0)) (eraseCarrierTerm (v 1))) ↔
      Semiformula.Evalm V e (setRelativizedAssignment A ε) (.rel r v) := by
  rw [eval_carrierAtom_values hA e ε he hε,
    erasedCarrierValue_term,erasedCarrierValue_term,Semiformula.eval_rel]
  apply iff_of_eq
  apply congrArg ((standardStructure V).rel r)
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

private def eraseCarrierTermAlong {α ξ : Type*} {n : ℕ}
    (σ : α → Option ξ) : Semiterm ℒₛₑₜ α n → Option (Semiterm ℒₛₑₜ ξ n)
  | .bvar i => some (.bvar i)
  | .fvar i => (σ i).map Semiterm.fvar
  | .func f _ => Empty.elim f

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem erasedCarrierValue_termAlong {α ξ : Type*} {n : ℕ}
    (σ : α → Option ξ) (A : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ α n) :
    erasedCarrierValue A e ε (eraseCarrierTermAlong σ t) =
      t.valm V e (setRelativizedAssignment A ε ∘ σ) := by
  cases t with
  | bvar i => rfl
  | fvar i => cases h : σ i <;> simp [eraseCarrierTermAlong,h,erasedCarrierValue,
      Function.comp_def,setRelativizedAssignment]
  | func f _ => exact Empty.elim f

private theorem eval_carrierEliminationAtomAlong {α ξ : Type*} {n : ℕ}
    (σ : α → Option ξ) {A : V} (hA : IsTransitive A)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A)
    (r : Language.Set.Rel 2) (v : Fin 2 → Semiterm ℒₛₑₜ α n) :
    evalInSet A e ε (carrierEliminationAtom r
      (eraseCarrierTermAlong σ (v 0)) (eraseCarrierTermAlong σ (v 1))) ↔
      Semiformula.Evalm V e (setRelativizedAssignment A ε ∘ σ) (.rel r v) := by
  rw [eval_carrierAtom_values hA e ε he hε,
    erasedCarrierValue_termAlong,erasedCarrierValue_termAlong,Semiformula.eval_rel]
  apply iff_of_eq
  apply congrArg ((standardStructure V).rel r)
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

private theorem exists_carrierEliminationAlong {α ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ α n} (hφ : IsMembershipBounded φ) :
    ∀ (σ : α → Option ξ),
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, ∀ (A : V), IsTransitive A →
      ∀ (e : Fin n → V) (ε : ξ → V), (∀ i, e i ∈ A) → (∀ i, ε i ∈ A) →
        (Semiformula.Evalm V e ((setRelativizedAssignment A ε ∘ σ)) φ ↔ evalInSet A e ε ψ) := by
  induction hφ with
  | verum => intro σ; exact ⟨⊤,fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | falsum => intro σ; exact ⟨⊥,fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | rel r v =>
    intro σ
    cases r with
    | eq => exact ⟨_,fun _ hA e ε he hε ↦ (eval_carrierEliminationAtomAlong σ hA e ε he hε .eq v).symm⟩
    | mem => exact ⟨_,fun _ hA e ε he hε ↦ (eval_carrierEliminationAtomAlong σ hA e ε he hε .mem v).symm⟩
  | nrel r v =>
    intro σ
    cases r with
    | eq =>
      refine ⟨∼ carrierEliminationAtom .eq (eraseCarrierTermAlong σ (v 0)) (eraseCarrierTermAlong σ (v 1)),?_⟩
      intro A hA e ε he hε
      rw [eval_carrierAtom_neg]
      exact not_congr (eval_carrierEliminationAtomAlong σ hA e ε he hε .eq v).symm
    | mem =>
      refine ⟨∼ carrierEliminationAtom .mem (eraseCarrierTermAlong σ (v 0)) (eraseCarrierTermAlong σ (v 1)),?_⟩
      intro A hA e ε he hε
      rw [eval_carrierAtom_neg]
      exact not_congr (eval_carrierEliminationAtomAlong σ hA e ε he hε .mem v).symm
  | and _ _ ih₁ ih₂ =>
    intro σ
    obtain ⟨ψ,hψ⟩ := ih₁ σ
    obtain ⟨χ,hχ⟩ := ih₂ σ
    exact ⟨ψ ⋏ χ,fun A hA e ε he hε ↦ and_congr (hψ A hA e ε he hε) (hχ A hA e ε he hε)⟩
  | or _ _ ih₁ ih₂ =>
    intro σ
    obtain ⟨ψ,hψ⟩ := ih₁ σ
    obtain ⟨χ,hχ⟩ := ih₂ σ
    exact ⟨ψ ⋎ χ,fun A hA e ε he hε ↦ or_congr (hψ A hA e ε he hε) (hχ A hA e ε he hε)⟩
  | @ball _ n t φ _ ih =>
    intro σ
    obtain ⟨ψ,hψ⟩ := ih σ
    cases ht : eraseCarrierTermAlong σ t with
    | none =>
      refine ⟨∀⁰ ψ,?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBall,evalInSet_all_iff]
      have hTerm : t.valm V e ((setRelativizedAssignment A ε ∘ σ)) = A := by
        rw [← erasedCarrierValue_termAlong σ A e ε t,ht]
        rfl
      rw [hTerm]
      exact forall_congr' (fun x ↦ forall_congr' (fun hx ↦ hψ A hA (x :> e) ε (Fin.cases hx he) hε))
    | some u =>
      refine ⟨membershipBall u ψ,?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBall,evalInSet_carrierBall]
      have hTerm : t.valm V e ((setRelativizedAssignment A ε ∘ σ)) = u.valm V e ε := by
        rw [← erasedCarrierValue_termAlong σ A e ε t,ht]
        rfl
      rw [hTerm]
      constructor
      · intro h x hxA hxu
        exact (hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mp (h x hxu)
      · intro h x hxu
        have hxA := hA.transitive _ (ordinaryTerm_value_mem e ε he hε u) x hxu
        exact (hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mpr (h x hxA hxu)
  | @bex _ n t φ _ ih =>
    intro σ
    obtain ⟨ψ,hψ⟩ := ih σ
    cases ht : eraseCarrierTermAlong σ t with
    | none =>
      refine ⟨∃⁰ ψ,?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBex,evalInSet_exs_iff]
      have hTerm : t.valm V e ((setRelativizedAssignment A ε ∘ σ)) = A := by
        rw [← erasedCarrierValue_termAlong σ A e ε t,ht]
        rfl
      rw [hTerm]
      exact exists_congr (fun x ↦ and_congr_right (fun hx ↦ hψ A hA (x :> e) ε (Fin.cases hx he) hε))
    | some u =>
      refine ⟨membershipBex u ψ,?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBex,evalInSet_carrierBex]
      have hTerm : t.valm V e ((setRelativizedAssignment A ε ∘ σ)) = u.valm V e ε := by
        rw [← erasedCarrierValue_termAlong σ A e ε t,ht]
        rfl
      rw [hTerm]
      constructor
      · rintro ⟨x,hxu,hx⟩
        have hxA := hA.transitive _ (ordinaryTerm_value_mem e ε he hε u) x hxu
        exact ⟨x,hxA,hxu,(hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mp hx⟩
      · rintro ⟨x,hxA,hxu,hx⟩
        exact ⟨x,hxu,(hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mpr hx⟩

/-- Remove every occurrence of the extra free carrier name from a
bounded formula. The resulting formula has free-name type ξ, not Option ξ.
Bounds by the carrier become unrestricted quantifiers in its induced
structure; ordinary bounds remain membership-bounded. Empty carriers
are permitted and no nonemptiness premise on A is used. -/
theorem IsMembershipBounded.exists_carrierElimination {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ (Option ξ) n} (hφ : IsMembershipBounded φ) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, ∀ (A : V), IsTransitive A →
      ∀ (e : Fin n → V) (ε : ξ → V), (∀ i, e i ∈ A) → (∀ i, ε i ∈ A) →
        (Semiformula.Evalm V e (setRelativizedAssignment A ε) φ ↔ evalInSet A e ε ψ) := by
  simpa only [Function.comp_id] using exists_carrierEliminationAlong (V := V) hφ id

/-- A selected carrier-free target formula, uniform in the transitive
carrier. The only choice here selects external syntax from the proved
existence theorem; it is not an axiom of choice inside the set model. -/
noncomputable def membershipBoundedCarrierElimination {ξ : Type*} {n : ℕ}
    (φ : Semiformula ℒₛₑₜ (Option ξ) n) (hφ : IsMembershipBounded φ) :
    Semiformula ℒₛₑₜ ξ n :=
  Classical.choose (hφ.exists_carrierElimination (V := V))

theorem eval_membershipBoundedCarrierElimination {ξ : Type*} {n : ℕ}
    (φ : Semiformula ℒₛₑₜ (Option ξ) n) (hφ : IsMembershipBounded φ)
    {A : V} (hA : IsTransitive A) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) :
    Semiformula.Evalm V e (setRelativizedAssignment A ε) φ ↔
      evalInSet A e ε (membershipBoundedCarrierElimination (V := V) φ hφ) :=
  Classical.choose_spec (hφ.exists_carrierElimination (V := V)) A hA e ε he hε

end LO.FirstOrder.SetTheory
