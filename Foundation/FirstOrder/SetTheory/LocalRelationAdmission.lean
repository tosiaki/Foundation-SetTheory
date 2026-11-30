module

public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation
public import Foundation.FirstOrder.SetTheory.DefinablePowerSet

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Define an actual set of pair rows over a named carrier. The binary
test receives exactly the original parameters, not the candidate row. -/
def localRelationRow {n : ℕ} (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+2)) : Semisentence ℒₛₑₜ (n+1) :=
  membershipBex (Rew.bShift B) (membershipBex (Rew.bShift (Rew.bShift B))
    (boundedKPairGraph #2 #1 #0 ⋏
      φ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem evalInSet_localRelationRow_iff {n : ℕ} {M z : V}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+2)) (e : Fin n → V) (he : ∀ i, e i ∈ M) (hz : z ∈ M) :
    evalInSet M (z :> e) Empty.elim (localRelationRow B φ) ↔
      ∃ x ∈ B.valm V e Empty.elim, ∃ y ∈ B.valm V e Empty.elim,
        z = ⟨x,y⟩ₖ ∧ evalInSet M (x :> y :> e) Empty.elim φ := by
  have hB := closedSetTerm_mem_of_assignment e he B
  rw [localRelationRow,evalInSet_membershipBex hM _ (Fin.cases hz he)]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun x ↦ and_congr_right (fun hx ↦ ?_))
  have hxM := hM.transitive _ hB x hx
  rw [evalInSet_membershipBex hM _ (Fin.cases hxM (Fin.cases hz he))]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun y ↦ and_congr_right (fun hy ↦ ?_))
  have hyM := hM.transitive _ hB y hy
  let w := y :> x :> z :> e
  have hw : ∀ i, w i ∈ M := Fin.cases hyM (Fin.cases hxM (Fin.cases hz he))
  have hPair := (boundedKPairGraph_membershipBounded
    (#2 : Semiterm ℒₛₑₜ Empty (n+3)) #1 #0).evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) w Empty.elim hw (fun i ↦ nomatch i)
  let σ : Fin (n+2) → Semiterm ℒₛₑₜ Empty (n+3) :=
    Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ)))
  have hEnv : (fun i ↦ (σ i).valm V w Empty.elim) = x :> y :> e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  change evalInSet M w Empty.elim (boundedKPairGraph #2 #1 #0 ⋏ φ.subst σ) ↔ _
  rw [evalInSet_and_iff,hPair,eval_boundedKPairGraph_iff,evalInSet_closed_subst M φ σ w hw,hEnv]
  rfl

variable [V ⊧ₘ* 𝗭𝗙]

/-- Separation over M admits the whole ambient relation in Def(M).
It is enough that the rows (not the relation itself) already belong to M. -/
theorem mem_definablePowerSet_of_localRelation {n : ℕ} {M T : V}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+2)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (hSub : T ⊆ B.valm V e Empty.elim ×ˢ B.valm V e Empty.elim) (hRows : T ⊆ M)
    (hExact : ∀ x ∈ B.valm V e Empty.elim, ∀ y ∈ B.valm V e Empty.elim,
      evalInSet M (x :> y :> e) Empty.elim φ ↔ ⟨x,y⟩ₖ ∈ T) : T ∈ definablePowerSet M := by
  apply mem_definablePowerSet_of_evalInSet (localRelationRow B φ) e he hRows
  intro z hz
  rw [evalInSet_localRelationRow_iff hM B φ e he hz]
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub z h)
    exact ⟨x,hx,y,hy,rfl,(hExact x hx y hy).mpr h⟩
  · rintro ⟨x,hx,y,hy,rfl,h⟩
    exact (hExact x hx y hy).mp h

end LO.FirstOrder.SetTheory
