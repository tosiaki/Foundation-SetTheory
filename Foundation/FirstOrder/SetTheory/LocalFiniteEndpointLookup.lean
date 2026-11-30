module

public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Generic endpoint lookup for histories whose value at the last index
is a relation. Matrix slots F,k,K,T,p,q,U,Z, followed by the parameters. -/
def localEndpointGuard (n : ℕ) : Semisentence ℒₛₑₜ (n+8) :=
  boundedNaturalGraph #1 ⋏ (boundedInsertGraph #2 #1 #1 ⋏
    (boundedPairMemGraph #0 #1 #3 ⋏ boundedPairMemGraph #3 #4 #5))

theorem localEndpointGuard_membershipBounded (n : ℕ) : IsMembershipBounded (localEndpointGuard n) :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _) (boundedPairMemGraph_membershipBounded _ _ _)))

def localEndpointHistoryArgs (n : ℕ) : Fin (n+5) → Semiterm ℒₛₑₜ Empty (n+8) :=
  Fin.cases #0 (Fin.cases #1 (Fin.cases #2 (Fin.cases #6 (Fin.cases #7
    (fun i ↦ #(i.succ.succ.succ.succ.succ.succ.succ.succ))))))

/-- The input slots are p,q,U,Z and the fixed parameters. Only an index,
its successor, the finite history and its final relation are quantified. -/
def localEndpointLookup {n : ℕ} (φ : Semisentence ℒₛₑₜ (n+5)) : Semisentence ℒₛₑₜ (n+4) :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ (localEndpointGuard n ⋏ φ.subst (localEndpointHistoryArgs n))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem evalInSet_localEndpointLookup_iff {n : ℕ} {M p q U Z : V}
    (hM : IsTransitive M) (hNat : (ω : V) ⊆ M) (φ : Semisentence ℒₛₑₜ (n+5))
    (e : Fin n → V) (he : ∀ i, (p :> q :> U :> Z :> e) i ∈ M) :
    evalInSet M (p :> q :> U :> Z :> e) Empty.elim (localEndpointLookup φ) ↔
      ∃ k ∈ (ω : V), ∃ F ∈ M, ∃ T ∈ M, (⟨k,T⟩ₖ : V) ∈ F ∧ (⟨p,q⟩ₖ : V) ∈ T ∧
        evalInSet M (F :> k :> succ k :> U :> Z :> e) Empty.elim φ := by
  let args := p :> q :> U :> Z :> e
  have hMatrix (T K k F : V) (hT : T ∈ M) (hK : K ∈ M) (hk : k ∈ M) (hF : F ∈ M) :
      evalInSet M (F :> k :> K :> T :> args) Empty.elim
        (localEndpointGuard n ⋏ φ.subst (localEndpointHistoryArgs n)) ↔
        (k ∈ (ω : V) ∧ K = succ k ∧ (⟨k,T⟩ₖ : V) ∈ F ∧ (⟨p,q⟩ₖ : V) ∈ T) ∧
        evalInSet M (F :> k :> K :> U :> Z :> e) Empty.elim φ := by
    let w := F :> k :> K :> T :> args
    have hw : ∀ i, w i ∈ M := Fin.cases hF (Fin.cases hk (Fin.cases hK (Fin.cases hT he)))
    have hGuard := (localEndpointGuard_membershipBounded n).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) w Empty.elim hw (fun i ↦ nomatch i)
    have hSub := evalInSet_closed_subst M φ (localEndpointHistoryArgs n) w hw
    have hEnv : (fun i ↦ (localEndpointHistoryArgs n i).valm V w Empty.elim) =
        F :> k :> K :> U :> Z :> e := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun _ ↦ rfl))))) i
    rw [hEnv] at hSub
    change evalInSet M w Empty.elim _ ↔ _
    rw [evalInSet_and_iff,hGuard,hSub]
    simp only [localEndpointGuard,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      eval_boundedNaturalGraph_iff,eval_boundedInsertGraph_iff,eval_boundedPairMemGraph_iff,Semiterm.val_bvar]
    rfl
  simp only [localEndpointLookup,evalInSet_exs_iff]
  constructor
  · rintro ⟨T,hT,K,hK,k,hk,F,hF,h⟩
    obtain ⟨⟨hkω,rfl,hRow,hPair⟩,hCheck⟩ := (hMatrix T K k F hT hK hk hF).mp h
    exact ⟨k,hkω,F,hF,T,hT,hRow,hPair,hCheck⟩
  · rintro ⟨k,hk,F,hF,T,hT,hRow,hPair,hCheck⟩
    exact ⟨T,hT,succ k,hNat _ (ω_succ_closed hk),k,hNat _ hk,F,hF,
      (hMatrix T (succ k) k F hT (hNat _ (ω_succ_closed hk)) (hNat _ hk) hF).mpr
        ⟨⟨hk,rfl,hRow,hPair⟩,hCheck⟩⟩

end LO.FirstOrder.SetTheory
