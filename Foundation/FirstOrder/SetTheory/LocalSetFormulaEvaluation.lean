module

public import Foundation.FirstOrder.SetTheory.BoundedWellOrderOperations
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalGeneration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

/-- Set-language terms without free names are assigned members whenever
their bound-variable assignment consists of members. No set axioms enter. -/
theorem closedSetTerm_mem_of_assignment {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (t : Semiterm ℒₛₑₜ Empty n) :
    t.valm V e Empty.elim ∈ M := by
  cases t with
  | bvar i => exact he i
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

/-- Membership bounds range over all their actual elements in a
transitive carrier, even when the body is not membership bounded. -/
theorem evalInSet_membershipBall_of_bound_mem {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+1)) (ht : t.valm V e Empty.elim ∈ M) :
    evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ t.valm V e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have hRaw : evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ M, x ∈ t.valm V e Empty.elim → evalInSet M (x :> e) Empty.elim φ := by
    simp only [membershipBall,evalInSet_all_iff,evalInSet_or_iff,evalInSet_nrel_iff]
    simp [Semiformula.eval_nrel,standardStructure,Semiterm.val_bShift,← imp_iff_not_or]
  rw [hRaw]
  exact ⟨fun h x hx ↦ h x (hM.transitive _ ht x hx) hx,fun h x _ hx ↦ h x hx⟩

theorem evalInSet_membershipBex_of_bound_mem {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+1)) (ht : t.valm V e Empty.elim ∈ M) :
    evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ t.valm V e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have hRaw : evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ M, x ∈ t.valm V e Empty.elim ∧ evalInSet M (x :> e) Empty.elim φ := by
    simp only [membershipBex,evalInSet_exs_iff,evalInSet_and_iff,evalInSet_rel_iff]
    simp [Semiformula.eval_rel,standardStructure,Semiterm.val_bShift]
  rw [hRaw]
  exact ⟨fun ⟨x,_hx,hxt,hφ⟩ ↦ ⟨x,hxt,hφ⟩,
    fun ⟨x,hxt,hφ⟩ ↦ ⟨x,hM.transitive _ ht x hxt,hxt,hφ⟩⟩

theorem evalInSet_membershipBall {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n+1)) :
    evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ t.valm V e Empty.elim, evalInSet M (x :> e) Empty.elim φ :=
  evalInSet_membershipBall_of_bound_mem hM e t φ (closedSetTerm_mem_of_assignment e he t)

theorem evalInSet_membershipBex {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n+1)) :
    evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ t.valm V e Empty.elim, evalInSet M (x :> e) Empty.elim φ :=
  evalInSet_membershipBex_of_bound_mem hM e t φ (closedSetTerm_mem_of_assignment e he t)

/-- Propositional combinations retain their usual local semantics for
arbitrary formulas; the induced carrier need not satisfy any theory. -/
theorem evalInSet_neg_iff {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (φ : Semisentence ℒₛₑₜ n) :
    evalInSet M e Empty.elim (∼ φ) ↔ ¬ evalInSet M e Empty.elim φ := by
  letI : SetStructure {x : V // x ∈ M} := submodel (fun x : V ↦ x ∈ M)
  let eM : Fin n → {x : V // x ∈ M} := fun i ↦ ⟨e i,he i⟩
  have hBridge (θ : Semisentence ℒₛₑₜ n) :
      Semiformula.Evalm {x : V // x ∈ M} eM Empty.elim θ ↔
        evalInSet M e Empty.elim θ := by
    simpa only [Function.comp_def,Empty.eq_elim] using
      evalInSet_iff_subtype M θ eM Empty.elim
  rw [← hBridge φ,← hBridge (∼ φ)]
  simp only [LogicalConnective.HomClass.map_neg,LogicalConnective.Prop.neg_eq]

theorem evalInSet_imply_iff {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (φ ψ : Semisentence ℒₛₑₜ n) :
    evalInSet M e Empty.elim (φ ➝ ψ) ↔
      (evalInSet M e Empty.elim φ → evalInSet M e Empty.elim ψ) := by
  change evalInSet M e Empty.elim ((∼ φ) ⋎ ψ) ↔ _
  rw [evalInSet_or_iff,evalInSet_neg_iff e he φ]
  exact imp_iff_not_or.symm

theorem evalInSet_iff_iff {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (φ ψ : Semisentence ℒₛₑₜ n) :
    evalInSet M e Empty.elim (φ ⭤ ψ) ↔
      (evalInSet M e Empty.elim φ ↔ evalInSet M e Empty.elim ψ) := by
  letI : SetStructure {x : V // x ∈ M} := submodel (fun x : V ↦ x ∈ M)
  let eM : Fin n → {x : V // x ∈ M} := fun i ↦ ⟨e i,he i⟩
  have hBridge (θ : Semisentence ℒₛₑₜ n) :
      Semiformula.Evalm {x : V // x ∈ M} eM Empty.elim θ ↔
        evalInSet M e Empty.elim θ := by
    simpa only [Function.comp_def,Empty.eq_elim] using
      evalInSet_iff_subtype M θ eM Empty.elim
  rw [← hBridge φ,← hBridge ψ,← hBridge (φ ⭤ ψ)]
  simp only [LogicalConnective.HomClass.map_iff,LogicalConnective.Prop.iff_eq]

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Structural local semantics for relation comprehension with an
arbitrary body. Bounded absoluteness is used only for the literal pair
checks, never for the possibly unbounded supplied predicate. -/
theorem evalInSet_boundedBinaryRelationGraph {M : V} {n : ℕ}
    (hM : IsTransitive M) (T B : Semiterm ℒₛₑₜ Empty n)
    (ψ : Semisentence ℒₛₑₜ (n+2)) (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedBinaryRelationGraph T B ψ) ↔
      (∀ p ∈ T.valm V e Empty.elim, ∃ x ∈ B.valm V e Empty.elim,
        ∃ y ∈ B.valm V e Empty.elim, p = ⟨x,y⟩ₖ ∧
          evalInSet M (x :> y :> e) Empty.elim ψ) ∧
      ∀ x ∈ B.valm V e Empty.elim, ∀ y ∈ B.valm V e Empty.elim,
        evalInSet M (x :> y :> e) Empty.elim ψ → ⟨x,y⟩ₖ ∈ T.valm V e Empty.elim := by
  have hT := closedSetTerm_mem_of_assignment e he T
  have hB := closedSetTerm_mem_of_assignment e he B
  have hRow (p x y : V) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
      evalInSet M (y :> x :> p :> e) Empty.elim
        (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))) ↔
      evalInSet M (x :> y :> e) Empty.elim ψ := by
    rw [evalInSet_closed_subst M _ _ _ (Fin.cases hy (Fin.cases hx (Fin.cases hp he)))]
    have hValues : (fun i : Fin (n+2) ↦
      ((Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ.succ))) :
        Fin (n+2) → Semiterm ℒₛₑₜ Empty (n+3)) i).valm V (y :> x :> p :> e) Empty.elim) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [hValues]
  have hReverse (x y : V) (hx : x ∈ M) (hy : y ∈ M) :
      evalInSet M (y :> x :> e) Empty.elim
        (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))) ↔
      evalInSet M (x :> y :> e) Empty.elim ψ := by
    rw [evalInSet_closed_subst M _ _ _ (Fin.cases hy (Fin.cases hx he))]
    have hValues : (fun i : Fin (n+2) ↦
      ((Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ))) :
        Fin (n+2) → Semiterm ℒₛₑₜ Empty (n+2)) i).valm V (y :> x :> e) Empty.elim) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [hValues]
  rw [boundedBinaryRelationGraph,evalInSet_and_iff]
  apply and_congr
  · rw [evalInSet_membershipBall_of_bound_mem hM e T _ hT]
    apply forall_congr' (fun p ↦ imp_congr_right (fun hp ↦ ?_))
    have hpM := hM.transitive _ hT p hp
    rw [evalInSet_membershipBex_of_bound_mem hM (p :> e) (Rew.bShift B) _
      (by simpa only [Semiterm.val_bShift] using hB)]
    simp only [Semiterm.val_bShift]
    apply exists_congr (fun x ↦ and_congr_right (fun hx ↦ ?_))
    have hxM := hM.transitive _ hB x hx
    rw [evalInSet_membershipBex_of_bound_mem hM (x :> p :> e)
      (Rew.bShift (Rew.bShift B)) _ (by simpa only [Semiterm.val_bShift] using hB)]
    simp only [Semiterm.val_bShift]
    apply exists_congr (fun y ↦ and_congr_right (fun hy ↦ ?_))
    have hyM := hM.transitive _ hB y hy
    have hEnv : ∀ i, (y :> x :> p :> e) i ∈ M :=
      Fin.cases hyM (Fin.cases hxM (Fin.cases hpM he))
    have hPair := (boundedKPairGraph_membershipBounded
      (#2 : Semiterm ℒₛₑₜ Empty (n+3)) #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    rw [evalInSet_and_iff,hPair,hRow p x y hpM hxM hyM,
      eval_boundedKPairGraph_iff]
    rfl
  · rw [evalInSet_membershipBall_of_bound_mem hM e B _ hB]
    apply forall_congr' (fun x ↦ imp_congr_right (fun hx ↦ ?_))
    have hxM := hM.transitive _ hB x hx
    rw [evalInSet_membershipBall_of_bound_mem hM (x :> e) (Rew.bShift B) _
      (by simpa only [Semiterm.val_bShift] using hB)]
    simp only [Semiterm.val_bShift]
    apply forall_congr' (fun y ↦ imp_congr_right (fun hy ↦ ?_))
    have hyM := hM.transitive _ hB y hy
    have hEnv : ∀ i, (y :> x :> e) i ∈ M := Fin.cases hyM (Fin.cases hxM he)
    have hPair := (boundedPairMemGraph_membershipBounded
      (Rew.bShift (Rew.bShift T)) (#1 : Semiterm ℒₛₑₜ Empty (n+2)) #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    rw [evalInSet_imply_iff _ hEnv,hReverse x y hxM hyM,hPair,eval_boundedPairMemGraph_iff]
    simp only [Semiterm.val_bShift,Semiterm.val_bvar,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- Relation comprehension identifies a named ambient relation from
pairwise local-body correctness. The relation need not itself be an
element of the local carrier for this semantic comparison. -/
theorem evalInSet_boundedBinaryRelationGraph_eq {M : V} {n : ℕ}
    (hM : IsTransitive M) (T B : Semiterm ℒₛₑₜ Empty n)
    (ψ : Semisentence ℒₛₑₜ (n+2)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (Q : V) (hSub : Q ⊆ B.valm V e Empty.elim ×ˢ B.valm V e Empty.elim)
    (hPair : ∀ x ∈ B.valm V e Empty.elim, ∀ y ∈ B.valm V e Empty.elim,
      evalInSet M (x :> y :> e) Empty.elim ψ ↔ ⟨x,y⟩ₖ ∈ Q) :
    evalInSet M e Empty.elim (boundedBinaryRelationGraph T B ψ) ↔
      T.valm V e Empty.elim = Q := by
  rw [evalInSet_boundedBinaryRelationGraph hM T B ψ e he]
  constructor
  · rintro ⟨hRows,hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x,hx,y,hy,rfl,hψ⟩ := hRows p hp
      exact (hPair x hx y hy).mp hψ
    · intro hp
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub p hp)
      exact hTotal x hx y hy ((hPair x hx y hy).mpr hp)
  · intro hT
    rw [hT]
    refine ⟨?_,fun x hx y hy hψ ↦ (hPair x hx y hy).mp hψ⟩
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨x,hx,y,hy,rfl,(hPair x hx y hy).mpr hp⟩

end LO.FirstOrder.SetTheory
