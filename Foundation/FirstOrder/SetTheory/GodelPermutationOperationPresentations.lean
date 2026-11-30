module

public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration
public import Foundation.FirstOrder.SetTheory.GodelPairFunctionCertificate
public import Foundation.FirstOrder.SetTheory.GodelOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

/-- A bounded element enumerator also supplies bounded membership by
using equality as its body. Every primitive below constructs this data
explicitly rather than assuming a comprehension or graph generator. -/
def MembershipBoundedOperationPresentation.of_bex {ξ : Type*} {k : ℕ}
    {F : (Fin k → V) → V}
    (B : {n : ℕ} → (Fin k → Semiterm ℒₛₑₜ ξ n) →
      Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n)
    (hB : ∀ {n} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ → IsMembershipBounded (B t φ))
    (hEval : ∀ {n} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
      ∀ (e : Fin n → V) (ε : ξ → V), Semiformula.Evalm V e ε (B t φ) ↔
        ∃ z ∈ F (fun i ↦ (t i).valm V e ε), Semiformula.Evalm V (z :> e) ε φ) :
    MembershipBoundedOperationPresentation ξ F where
  mem z t := B t (.rel Language.Eq.eq ![Rew.bShift z,#0])
  mem_bounded z t := hB t _ (.rel _ _)
  eval_mem z t e ε := by
    rw [hEval t _ (.rel _ _)]
    change (∃ w ∈ F (fun i ↦ (t i).valm V e ε),
      (Rew.bShift z).valm V (w :> e) ε = w) ↔ _
    simp only [Semiterm.val_bShift]
    constructor
    · rintro ⟨w,hw,h⟩
      change z.valm V e ε = w at h
      rw [h]
      exact hw
    · intro h
      exact ⟨_,h,rfl⟩
  bex := B
  bex_bounded := hB
  eval_bex := hEval

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Converse enumerates actual source rows, then substitutes their
reversed Kuratowski pair into the original bounded body. -/
noncomputable def godelInversePresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ (fun v : Fin 1 → V ↦ inverse (v 0)) := by
  let C := godelKPairFunctionCertificate (V := V) ξ
  let B : {n : ℕ} → (Fin 1 → Semiterm ℒₛₑₜ ξ n) →
      Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n :=
    fun {n} t φ ↦ boundedPairRows (t 0) (C.transform ![#1,#0] (boundedLiftBody 2 φ))
  have hB {n : ℕ} (t : Fin 1 → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (hφ : IsMembershipBounded φ) : IsMembershipBounded (B t φ) :=
    boundedPairRows_membershipBounded _ (C.bounded _ _ (boundedLiftBody_membershipBounded 2 hφ))
  apply MembershipBoundedOperationPresentation.of_bex B hB
  intro n t φ hφ e ε
  have hBody (x y : V) : Semiformula.Evalm V (x :> y :> e) ε
      (C.transform ![#1,#0] (boundedLiftBody 2 φ)) ↔
        Semiformula.Evalm V (⟨y,x⟩ₖ :> e) ε φ := by
    rw [C.eval _ _ (boundedLiftBody_membershipBounded 2 hφ)]
    exact eval_boundedLiftBody 2 φ ⟨y,x⟩ₖ ![x,y] e ε
  change Semiformula.Evalm V e ε (boundedPairRows (t 0) _) ↔ _
  rw [eval_boundedPairRows]
  simp only [hBody]
  constructor
  · rintro ⟨x,y,hxy,hφ⟩
    exact ⟨⟨y,x⟩ₖ,mem_inverse_iff.mpr ⟨x,y,hxy,rfl⟩,hφ⟩
  · rintro ⟨w,hw,hφ⟩
    obtain ⟨x,y,hxy,rfl⟩ := mem_inverse_iff.mp hw
    exact ⟨x,y,hxy,hφ⟩

/-- Nested pairing is finite certificate composition, allowing repeated
or unused input coordinates without any intermediate graph quantifier. -/
noncomputable def godelNestedKPairFunctionCertificate (ξ : Type*) {k : ℕ} (a b c : Fin k) :
    MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin k → V ↦ ⟨⟨v a,v b⟩ₖ,v c⟩ₖ) := by
  let C := godelKPairFunctionCertificate (V := V) ξ
  let G : Fin 2 → (Fin k → V) → V := ![(fun v ↦ v a),(fun v ↦ v b)]
  let D : ∀ i, MembershipBoundedFunctionCertificate ξ (G i) :=
    Fin.cases (.projection ξ a)
      (fun j ↦ Fin.cases (.projection ξ b) (fun l ↦ Fin.elim0 l) j)
  let H : Fin 2 → (Fin k → V) → V := ![(fun v ↦ ⟨v a,v b⟩ₖ),(fun v ↦ v c)]
  let E : ∀ i, MembershipBoundedFunctionCertificate ξ (H i) :=
    Fin.cases (C.comp D)
      (fun j ↦ Fin.cases (.projection ξ c) (fun l ↦ Fin.elim0 l) j)
  exact C.comp E

/-- Both triple permutations use the same bounded decomposition of an
actual left-nested triple. Only the finite output pair expression varies. -/
noncomputable def godelTriplePermutationPresentation (ξ : Type*) (cycle : Bool) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 1 → V ↦ if cycle then tripleCycle (v 0) else tripleSwap (v 0)) := by
  let D : MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin 4 → V ↦ if cycle then ⟨⟨v 3,v 0⟩ₖ,v 1⟩ₖ else ⟨⟨v 0,v 3⟩ₖ,v 1⟩ₖ) := by
    cases cycle
    · exact godelNestedKPairFunctionCertificate ξ 0 3 1
    · exact godelNestedKPairFunctionCertificate ξ 3 0 1
  let B : {n : ℕ} → (Fin 1 → Semiterm ℒₛₑₜ ξ n) →
      Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n :=
    fun {n} t φ ↦ boundedPairRows (t 0) (boundedPairComponents #0
      (D.transform ![#0,#1,#2,#3] (boundedLiftBody 4 φ)))
  have hB {n : ℕ} (t : Fin 1 → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (hφ : IsMembershipBounded φ) : IsMembershipBounded (B t φ) :=
    boundedPairRows_membershipBounded _ (boundedPairComponents_membershipBounded _
      (D.bounded _ _ (boundedLiftBody_membershipBounded 4 hφ)))
  apply MembershipBoundedOperationPresentation.of_bex B hB
  intro n t φ hφ e ε
  let out (x y z : V) := if cycle then ⟨⟨z,x⟩ₖ,y⟩ₖ else ⟨⟨x,z⟩ₖ,y⟩ₖ
  have hBody (x y u z : V) : Semiformula.Evalm V (x :> y :> u :> z :> e) ε
      (D.transform ![#0,#1,#2,#3] (boundedLiftBody 4 φ)) ↔
        Semiformula.Evalm V (out x y z :> e) ε φ := by
    rw [D.eval _ _ (boundedLiftBody_membershipBounded 4 hφ)]
    exact eval_boundedLiftBody 4 φ (out x y z) ![x,y,u,z] e ε
  have hComponents (u z : V) : Semiformula.Evalm V (u :> z :> e) ε
      (boundedPairComponents #0 (D.transform ![#0,#1,#2,#3] (boundedLiftBody 4 φ))) ↔
        ∃ x y : V, u = ⟨x,y⟩ₖ ∧ Semiformula.Evalm V (out x y z :> e) ε φ := by
    rw [eval_boundedPairComponents]
    simp only [hBody,Semiterm.val_bvar,Matrix.cons_val_zero]
  change Semiformula.Evalm V e ε (boundedPairRows (t 0) _) ↔ _
  rw [eval_boundedPairRows]
  simp only [hComponents]
  cases cycle
  · change (∃ u z, ⟨u,z⟩ₖ ∈ (t 0).valm V e ε ∧
      ∃ x y, u = ⟨x,y⟩ₖ ∧ Semiformula.Evalm V (⟨⟨x,z⟩ₖ,y⟩ₖ :> e) ε φ) ↔
        ∃ w ∈ tripleSwap ((t 0).valm V e ε), Semiformula.Evalm V (w :> e) ε φ
    constructor
    · rintro ⟨u,z,huz,x,y,rfl,hφ⟩
      exact ⟨⟨⟨x,z⟩ₖ,y⟩ₖ,mem_tripleSwap_iff.mpr ⟨x,y,z,huz,rfl⟩,hφ⟩
    · rintro ⟨w,hw,hφ⟩
      obtain ⟨x,y,z,hxyz,rfl⟩ := mem_tripleSwap_iff.mp hw
      exact ⟨⟨x,y⟩ₖ,z,hxyz,x,y,rfl,hφ⟩
  · change (∃ u z, ⟨u,z⟩ₖ ∈ (t 0).valm V e ε ∧
      ∃ x y, u = ⟨x,y⟩ₖ ∧ Semiformula.Evalm V (⟨⟨z,x⟩ₖ,y⟩ₖ :> e) ε φ) ↔
        ∃ w ∈ tripleCycle ((t 0).valm V e ε), Semiformula.Evalm V (w :> e) ε φ
    constructor
    · rintro ⟨u,z,huz,x,y,rfl,hφ⟩
      exact ⟨⟨⟨z,x⟩ₖ,y⟩ₖ,mem_tripleCycle_iff.mpr ⟨x,y,z,huz,rfl⟩,hφ⟩
    · rintro ⟨w,hw,hφ⟩
      obtain ⟨x,y,z,hxyz,rfl⟩ := mem_tripleCycle_iff.mp hw
      exact ⟨⟨x,y⟩ₖ,z,hxyz,x,y,rfl,hφ⟩

noncomputable def godelTripleCyclePresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ (fun v : Fin 1 → V ↦ tripleCycle (v 0)) :=
  godelTriplePermutationPresentation ξ true

noncomputable def godelTripleSwapPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ (fun v : Fin 1 → V ↦ tripleSwap (v 0)) :=
  godelTriplePermutationPresentation ξ false

end LO.FirstOrder.SetTheory

