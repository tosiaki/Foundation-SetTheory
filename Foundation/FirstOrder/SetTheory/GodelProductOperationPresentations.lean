module

public import Foundation.FirstOrder.SetTheory.GodelPairFunctionCertificate
public import Foundation.FirstOrder.SetTheory.GodelOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory

def boundedProductMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift B)
    (boundedKPairGraph (boundedLiftTerm 2 z) #1 #0))

theorem boundedProductMember_membershipBounded {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedProductMember z A B) :=
  .bex A (.bex _ (boundedKPairGraph_membershipBounded _ _ _))

def boundedMembershipRestrictionMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift B)
    ((.rel Language.Set.Rel.mem ![#1,#0]) ⋏
      boundedKPairGraph (boundedLiftTerm 2 z) #1 #0))

theorem boundedMembershipRestrictionMember_membershipBounded {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedMembershipRestrictionMember z A B) :=
  .bex A (.bex _ (.and (.rel _ _) (boundedKPairGraph_membershipBounded _ _ _)))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedProductMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedProductMember z A B) ↔
      z.valm V e ε ∈ A.valm V e ε ×ˢ B.valm V e ε := by
  have hLift (x y : V) : (boundedLiftTerm 2 z).valm V (y :> x :> e) ε = z.valm V e ε :=
    eval_boundedLiftTerm 2 ![y,x] e ε z
  have hRaw : Semiformula.Evalm V e ε (boundedProductMember z A B) ↔
      ∃ x ∈ A.valm V e ε, ∃ y ∈ B.valm V e ε, z.valm V e ε = ⟨x,y⟩ₖ := by
    simp [boundedProductMember,eval_boundedKPairGraph_iff,hLift]
  exact hRaw.trans mem_prod_iff.symm

theorem eval_boundedMembershipRestrictionMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedMembershipRestrictionMember z A B) ↔
      z.valm V e ε ∈ membershipRestriction (A.valm V e ε) (B.valm V e ε) := by
  have hLift (x y : V) : (boundedLiftTerm 2 z).valm V (y :> x :> e) ε = z.valm V e ε :=
    eval_boundedLiftTerm 2 ![y,x] e ε z
  have hAtom (x y : V) : Semiformula.Evalm V (y :> x :> e) ε
      (.rel Language.Set.Rel.mem ![#1,#0] : Semiformula ℒₛₑₜ ξ _) ↔ x ∈ y := Iff.rfl
  have hRaw : Semiformula.Evalm V e ε (boundedMembershipRestrictionMember z A B) ↔
      ∃ x ∈ A.valm V e ε, ∃ y ∈ B.valm V e ε, x ∈ y ∧ z.valm V e ε = ⟨x,y⟩ₖ := by
    simp [boundedMembershipRestrictionMember,eval_boundedKPairGraph_iff,hLift,hAtom]
  exact hRaw.trans mem_membershipRestriction_iff.symm

/-- Enumerate pairs from the two input carriers and substitute the formed
pair into the body through the genuine pair function certificate. -/
noncomputable def godelProdPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ v 0 ×ˢ v 1) where
  mem z t := boundedProductMember z (t 0) (t 1)
  mem_bounded z t := boundedProductMember_membershipBounded z (t 0) (t 1)
  eval_mem z t e ε := eval_boundedProductMember z (t 0) (t 1) e ε
  bex t φ := membershipBex (t 0) (membershipBex (Rew.bShift (t 1))
    ((godelKPairFunctionCertificate (V := V) ξ).transform ![#1,#0] (boundedLiftBody 2 φ)))
  bex_bounded t φ hφ := .bex _ (.bex _
    ((godelKPairFunctionCertificate (V := V) ξ).bounded _ _ (boundedLiftBody_membershipBounded 2 hφ)))
  eval_bex t φ hφ e ε := by
    have hBody (x y : V) : Semiformula.Evalm V (y :> x :> e) ε
        ((godelKPairFunctionCertificate (V := V) ξ).transform ![#1,#0] (boundedLiftBody 2 φ)) ↔
          Semiformula.Evalm V (⟨x,y⟩ₖ :> e) ε φ := by
      rw [(godelKPairFunctionCertificate (V := V) ξ).eval _ _ (boundedLiftBody_membershipBounded 2 hφ)]
      exact eval_boundedLiftBody 2 φ ⟨x,y⟩ₖ ![y,x] e ε
    simp only [eval_membershipBex,Semiterm.val_bShift,hBody]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      exact ⟨⟨x,y⟩ₖ,kpair_mem_iff.mpr ⟨hx,hy⟩,h⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hp
      exact ⟨x,hx,y,hy,h⟩

noncomputable def godelMembershipRestrictionPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ membershipRestriction (v 0) (v 1)) where
  mem z t := boundedMembershipRestrictionMember z (t 0) (t 1)
  mem_bounded z t := boundedMembershipRestrictionMember_membershipBounded z (t 0) (t 1)
  eval_mem z t e ε := eval_boundedMembershipRestrictionMember z (t 0) (t 1) e ε
  bex t φ := membershipBex (t 0) (membershipBex (Rew.bShift (t 1))
    ((.rel Language.Set.Rel.mem ![#1,#0]) ⋏
      (godelKPairFunctionCertificate (V := V) ξ).transform ![#1,#0] (boundedLiftBody 2 φ)))
  bex_bounded t φ hφ := .bex _ (.bex _ (.and (.rel _ _)
    ((godelKPairFunctionCertificate (V := V) ξ).bounded _ _ (boundedLiftBody_membershipBounded 2 hφ))))
  eval_bex t φ hφ e ε := by
    have hBody (x y : V) : Semiformula.Evalm V (y :> x :> e) ε
        ((godelKPairFunctionCertificate (V := V) ξ).transform ![#1,#0] (boundedLiftBody 2 φ)) ↔
          Semiformula.Evalm V (⟨x,y⟩ₖ :> e) ε φ := by
      rw [(godelKPairFunctionCertificate (V := V) ξ).eval _ _ (boundedLiftBody_membershipBounded 2 hφ)]
      exact eval_boundedLiftBody 2 φ ⟨x,y⟩ₖ ![y,x] e ε
    have hMem (x y : V) : Semiformula.Evalm V (y :> x :> e) ε
        (.rel Language.Set.Rel.mem ![#1,#0] : Semiformula ℒₛₑₜ ξ _) ↔ x ∈ y := Iff.rfl
    simp only [eval_membershipBex,Semiterm.val_bShift,LogicalConnective.HomClass.map_and,hMem,hBody]
    constructor
    · rintro ⟨x,hx,y,hy,hxy,h⟩
      exact ⟨⟨x,y⟩ₖ,kpair_mem_membershipRestriction_iff.mpr ⟨hx,hy,hxy⟩,h⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_membershipRestriction_iff.mp hp
      exact ⟨x,hx,y,hy,hxy,h⟩

end LO.FirstOrder.SetTheory
