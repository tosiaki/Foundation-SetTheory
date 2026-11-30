module

public import Foundation.FirstOrder.SetTheory.MembershipBoundedFunctionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

/-- Bounded membership and bounded element enumeration are the primitive
data needed to eliminate an operation from arbitrary bounded formulas.
This is stronger than merely supplying a bounded graph. -/
structure MembershipBoundedOperationPresentation (ξ : Type*) {k : ℕ}
    (F : (Fin k → V) → V) where
  mem : {n : ℕ} → Semiterm ℒₛₑₜ ξ n →
    (Fin k → Semiterm ℒₛₑₜ ξ n) → Semiformula ℒₛₑₜ ξ n
  mem_bounded : ∀ {n : ℕ} (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n), IsMembershipBounded (mem z t)
  eval_mem : ∀ {n : ℕ} (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V),
    Semiformula.Evalm V e ε (mem z t) ↔
      z.valm V e ε ∈ F (fun i ↦ (t i).valm V e ε)
  bex : {n : ℕ} → (Fin k → Semiterm ℒₛₑₜ ξ n) →
    Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n
  bex_bounded : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
      IsMembershipBounded (bex t φ)
  eval_bex : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
    ∀ (e : Fin n → V) (ε : ξ → V),
      Semiformula.Evalm V e ε (bex t φ) ↔
        ∃ z ∈ F (fun i ↦ (t i).valm V e ε), Semiformula.Evalm V (z :> e) ε φ

namespace MembershipBoundedOperationPresentation
variable {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}

def ball (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n := ∼ P.bex t (∼ φ)

theorem ball_bounded (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (P.ball t φ) :=
  (P.bex_bounded t (∼ φ) hφ.neg).neg

theorem eval_ball (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (P.ball t φ) ↔
      ∀ z ∈ F (fun i ↦ (t i).valm V e ε), Semiformula.Evalm V (z :> e) ε φ := by
  classical
  simp [ball,P.eval_bex t (∼ φ) hφ.neg]

def graph (P : MembershipBoundedOperationPresentation ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (P.mem #0 (fun i ↦ Rew.bShift (t i))) ⋏
    ∼ P.bex t (.nrel Language.Set.Rel.mem ![#0,Rew.bShift z])

theorem graph_bounded (P : MembershipBoundedOperationPresentation ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (P.graph z t) :=
  .and (.ball z (P.mem_bounded #0 _)) (P.bex_bounded t _ (.nrel _ _)).neg

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_graph (P : MembershipBoundedOperationPresentation ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (P.graph z t) ↔
      z.valm V e ε = F (fun i ↦ (t i).valm V e ε) := by
  classical
  have hEval : Semiformula.Evalm V e ε (P.graph z t) ↔
      (∀ x ∈ z.valm V e ε, x ∈ F (fun i ↦ (t i).valm V e ε)) ∧
      ¬ ∃ x ∈ F (fun i ↦ (t i).valm V e ε), x ∉ z.valm V e ε := by
    simp only [graph,LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_neg,
      LogicalConnective.Prop.and_eq,LogicalConnective.Prop.neg_eq,eval_membershipBall,
      P.eval_bex t _ (.nrel _ _),P.eval_mem,Semiformula.eval_nrel₂,
      Semiterm.val_bvar,Semiterm.val_bShift,Matrix.cons_val_zero]
    rfl
  rw [hEval,mem_ext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ x
    exact ⟨h₁ x,fun hx ↦ by_contra (fun hnx ↦ h₂ ⟨x,hx,hnx⟩)⟩
  · intro h
    exact ⟨fun x hx ↦ (h x).mp hx,fun ⟨x,hx,hnx⟩ ↦ hnx ((h x).mpr hx)⟩

end MembershipBoundedOperationPresentation

private def partialSetTerm {α ξ : Type*} {n m : ℕ}
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) :
    Semiterm ℒₛₑₜ α n → Option (Semiterm ℒₛₑₜ ξ m)
  | .bvar i => b i
  | .fvar i => f i
  | .func r _ => Empty.elim r

private def partialSetValue {ξ : Type*} {m : ℕ} (a : V)
    (e : Fin m → V) (ε : ξ → V) : Option (Semiterm ℒₛₑₜ ξ m) → V
  | none => a
  | some t => t.valm V e ε

private theorem eval_partialSetTerm {α ξ : Type*} {n m : ℕ}
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) (a : V)
    (e : Fin m → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ α n) :
    partialSetValue a e ε (partialSetTerm b f t) =
      t.valm V (fun i ↦ partialSetValue a e ε (b i))
        (fun i ↦ partialSetValue a e ε (f i)) := by
  cases t with
  | bvar i => rfl
  | fvar i => rfl
  | func r _ => exact Empty.elim r

private theorem partialSetValue_shift {ξ : Type*} {m : ℕ} (a x : V)
    (e : Fin m → V) (ε : ξ → V) (q : Option (Semiterm ℒₛₑₜ ξ m)) :
    partialSetValue a (x :> e) ε (q.map Rew.bShift) = partialSetValue a e ε q := by
  cases q with
  | none => rfl
  | some t => exact Semiterm.val_bShift x t

private def partialSetEnvironment {ι ξ : Type*} {m : ℕ} (a : V)
    (b : ι → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) : ι → V :=
  fun i ↦ partialSetValue a e ε (b i)

private theorem eval_partialSetTerm_environment {α ξ : Type*} {n m : ℕ}
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) (a : V)
    (e : Fin m → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ α n) :
    partialSetValue a e ε (partialSetTerm b f t) =
      t.valm V (partialSetEnvironment a b e ε) (partialSetEnvironment a f e ε) :=
  eval_partialSetTerm b f a e ε t

private theorem partialSetEnvironment_shift {ι ξ : Type*} {m : ℕ} (a x : V)
    (b : ι → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) :
    partialSetEnvironment a (fun i ↦ (b i).map Rew.bShift) (x :> e) ε =
      partialSetEnvironment a b e ε := by
  funext i
  exact partialSetValue_shift a x e ε (b i)

private theorem partialSetEnvironment_cons {ξ : Type*} {n m : ℕ} (a x : V)
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) :
    partialSetEnvironment a (some #0 :> fun i ↦ (b i).map Rew.bShift) (x :> e) ε =
      x :> partialSetEnvironment a b e ε := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [partialSetEnvironment,Matrix.cons_val_zero,partialSetValue,Semiterm.val_bvar]
  · exact partialSetValue_shift a x e ε (b j)

namespace MembershipBoundedOperationPresentation
variable {ξ : Type*} {k m : ℕ} {F : (Fin k → V) → V}

private def partialAtom (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ m))
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) : Semiformula ℒₛₑₜ ξ m :=
  match r,u,v with
  | .eq,none,none => ⊤
  | .eq,some u,some v => .rel .eq ![u,v]
  | .eq,some u,none => P.graph u t
  | .eq,none,some v => P.graph v t
  | .mem,none,none => ⊥
  | .mem,some u,some v => .rel .mem ![u,v]
  | .mem,some u,none => P.mem u t
  | .mem,none,some v => membershipBex v (P.graph #0 (fun i ↦ Rew.bShift (t i)))

private theorem partialAtom_bounded (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ m))
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) : IsMembershipBounded (P.partialAtom r u v t) := by
  cases r <;> cases u <;> cases v
  · exact .verum
  · exact P.graph_bounded _ _
  · exact P.graph_bounded _ _
  · exact .rel _ _
  · exact .falsum
  · exact .bex _ (P.graph_bounded _ _)
  · exact P.mem_bounded _ _
  · exact .rel _ _

variable [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem eval_partialAtom (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ m))
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) (e : Fin m → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (P.partialAtom r u v t) ↔
      (standardStructure V).rel r
        ![partialSetValue (F (fun i ↦ (t i).valm V e ε)) e ε u,
          partialSetValue (F (fun i ↦ (t i).valm V e ε)) e ε v] := by
  cases r <;> cases u <;> cases v
  · simp [partialAtom,partialSetValue,standardStructure]
  · rw [partialAtom,P.eval_graph]
    exact eq_comm
  · exact P.eval_graph _ _ e ε
  · rfl
  · change False ↔ F (fun i ↦ (t i).valm V e ε) ∈ F (fun i ↦ (t i).valm V e ε)
    exact ⟨False.elim,fun h ↦ (ne_of_mem h) rfl⟩
  · simp only [partialAtom,eval_membershipBex,P.eval_graph,
      Semiterm.val_bvar,Semiterm.val_bShift,Matrix.cons_val_zero]
    change (∃ z ∈ _, z = F (fun i ↦ (t i).valm V e ε)) ↔ _
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro h
      exact ⟨_,h,rfl⟩
  · exact P.eval_mem _ _ e ε
  · rfl

private theorem eval_partialRel {α : Type*} {n : ℕ}
    (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (v : Fin 2 → Semiterm ℒₛₑₜ α n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ m)
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε
      (P.partialAtom r (partialSetTerm b f (v 0)) (partialSetTerm b f (v 1)) t) ↔
    Semiformula.Evalm V
      (partialSetEnvironment (F (fun i ↦ (t i).valm V e ε)) b e ε)
      (partialSetEnvironment (F (fun i ↦ (t i).valm V e ε)) f e ε) (.rel r v) := by
  rw [P.eval_partialAtom,Semiformula.eval_rel]
  apply iff_of_eq
  apply congrArg ((standardStructure V).rel r)
  funext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ Fin.elim0 l) j) i
  · exact eval_partialSetTerm b f _ e ε (v 0)
  · exact eval_partialSetTerm b f _ e ε (v 1)

/-- A partial rewriting may substitute the operation value for any
number of source variables, while substituting ordinary terms for the
others. Binder steps shift only the ordinary terms, never bind an
unbounded intermediate operation value. -/
private theorem exists_partial_elimination {α : Type*} {n : ℕ}
    (P : MembershipBoundedOperationPresentation ξ F)
    {φ : Semiformula ℒₛₑₜ α n} (hφ : IsMembershipBounded φ) :
    ∀ {m : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ m)
      (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
      (f : α → Option (Semiterm ℒₛₑₜ ξ m)),
    ∃ ψ : Semiformula ℒₛₑₜ ξ m, IsMembershipBounded ψ ∧
      ∀ (e : Fin m → V) (ε : ξ → V), Semiformula.Evalm V e ε ψ ↔
        Semiformula.Evalm V
          (partialSetEnvironment (F (fun i ↦ (t i).valm V e ε)) b e ε)
          (partialSetEnvironment (F (fun i ↦ (t i).valm V e ε)) f e ε) φ := by
  induction hφ with
  | verum =>
    intro m t b f
    exact ⟨⊤,.verum,fun _ _ ↦ Iff.rfl⟩
  | falsum =>
    intro m t b f
    exact ⟨⊥,.falsum,fun _ _ ↦ Iff.rfl⟩
  | rel r v =>
    intro m t b f
    cases r with
    | eq =>
      exact ⟨_,P.partialAtom_bounded .eq _ _ t,P.eval_partialRel .eq v t b f⟩
    | mem =>
      exact ⟨_,P.partialAtom_bounded .mem _ _ t,P.eval_partialRel .mem v t b f⟩
  | nrel r v =>
    intro m t b f
    cases r with
    | eq =>
      refine ⟨∼ P.partialAtom .eq (partialSetTerm b f (v 0)) (partialSetTerm b f (v 1)) t,
        (P.partialAtom_bounded .eq _ _ t).neg,?_⟩
      intro e ε
      simpa using not_congr (P.eval_partialRel .eq v t b f e ε)
    | mem =>
      refine ⟨∼ P.partialAtom .mem (partialSetTerm b f (v 0)) (partialSetTerm b f (v 1)) t,
        (P.partialAtom_bounded .mem _ _ t).neg,?_⟩
      intro e ε
      simpa using not_congr (P.eval_partialRel .mem v t b f e ε)
  | and _ _ ih₁ ih₂ =>
    intro m t b f
    obtain ⟨ψ,hψ,heψ⟩ := ih₁ t b f
    obtain ⟨χ,hχ,heχ⟩ := ih₂ t b f
    exact ⟨ψ ⋏ χ,.and hψ hχ,fun e ε ↦ and_congr (heψ e ε) (heχ e ε)⟩
  | or _ _ ih₁ ih₂ =>
    intro m t b f
    obtain ⟨ψ,hψ,heψ⟩ := ih₁ t b f
    obtain ⟨χ,hχ,heχ⟩ := ih₂ t b f
    exact ⟨ψ ⋎ χ,.or hψ hχ,fun e ε ↦ or_congr (heψ e ε) (heχ e ε)⟩
  | ball u _ ih =>
    intro m t b f
    obtain ⟨ψ,hψ,heψ⟩ := ih (fun i ↦ Rew.bShift (t i))
      (some #0 :> fun i ↦ (b i).map Rew.bShift) (fun i ↦ (f i).map Rew.bShift)
    have heBody (e : Fin m → V) (ε : ξ → V) (x : V) := heψ (x :> e) ε
    simp only [Semiterm.val_bShift,partialSetEnvironment_cons,partialSetEnvironment_shift] at heBody
    cases hU : partialSetTerm b f u with
    | none =>
      refine ⟨P.ball t ψ,P.ball_bounded t ψ hψ,?_⟩
      intro e ε
      rw [P.eval_ball t ψ hψ,eval_membershipBall,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).valm V e ε)) e ε u,hU]
      change (∀ x ∈ _, _) ↔ (∀ x ∈ _, _)
      exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ heBody e ε x))
    | some v =>
      refine ⟨membershipBall v ψ,.ball v hψ,?_⟩
      intro e ε
      rw [eval_membershipBall,eval_membershipBall,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).valm V e ε)) e ε u,hU]
      exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ heBody e ε x))
  | bex u _ ih =>
    intro m t b f
    obtain ⟨ψ,hψ,heψ⟩ := ih (fun i ↦ Rew.bShift (t i))
      (some #0 :> fun i ↦ (b i).map Rew.bShift) (fun i ↦ (f i).map Rew.bShift)
    have heBody (e : Fin m → V) (ε : ξ → V) (x : V) := heψ (x :> e) ε
    simp only [Semiterm.val_bShift,partialSetEnvironment_cons,partialSetEnvironment_shift] at heBody
    cases hU : partialSetTerm b f u with
    | none =>
      refine ⟨P.bex t ψ,P.bex_bounded t ψ hψ,?_⟩
      intro e ε
      rw [P.eval_bex t ψ hψ,eval_membershipBex,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).valm V e ε)) e ε u,hU]
      change (∃ x ∈ _, _) ↔ (∃ x ∈ _, _)
      exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ heBody e ε x))
    | some v =>
      refine ⟨membershipBex v ψ,.bex v hψ,?_⟩
      intro e ε
      rw [eval_membershipBex,eval_membershipBex,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).valm V e ε)) e ε u,hU]
      exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ heBody e ε x))

theorem exists_transform (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) (φ : Semiformula ℒₛₑₜ ξ (m + 1))
    (hφ : IsMembershipBounded φ) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ m, IsMembershipBounded ψ ∧
      ∀ (e : Fin m → V) (ε : ξ → V), Semiformula.Evalm V e ε ψ ↔
        Semiformula.Evalm V (F (fun i ↦ (t i).valm V e ε) :> e) ε φ := by
  obtain ⟨ψ,hψ,hEval⟩ := P.exists_partial_elimination hφ t
    (none :> fun i ↦ some (.bvar i)) (fun i ↦ some (.fvar i))
  refine ⟨ψ,hψ,?_⟩
  intro e ε
  have hb : partialSetEnvironment (F (fun i ↦ (t i).valm V e ε))
      (none :> fun i ↦ some (Semiterm.bvar i)) e ε =
      F (fun i ↦ (t i).valm V e ε) :> e := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hf : partialSetEnvironment (F (fun i ↦ (t i).valm V e ε))
      (fun i ↦ some (Semiterm.fvar i)) e ε = ε := rfl
  simpa only [hb,hf] using hEval e ε

/-- Bounded membership plus bounded enumeration yields a full syntax
eliminator for the operation, including nested quantification over its
value and occurrences on either side of membership or equality. -/
noncomputable def certificate (P : MembershipBoundedOperationPresentation ξ F) :
    MembershipBoundedFunctionCertificate ξ F where
  transform t φ := by
    classical
    exact if hφ : IsMembershipBounded φ then
      Classical.choose (exists_transform P t φ hφ) else ⊤
  bounded t φ hφ := by
    classical
    simpa only [dif_pos hφ] using
      (Classical.choose_spec (exists_transform P t φ hφ)).1
  eval t φ hφ e ε := by
    classical
    simpa only [dif_pos hφ] using
      (Classical.choose_spec (exists_transform P t φ hφ)).2 e ε

end MembershipBoundedOperationPresentation
end LO.FirstOrder.SetTheory
