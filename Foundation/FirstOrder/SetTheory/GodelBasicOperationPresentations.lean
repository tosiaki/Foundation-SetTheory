module

public import Foundation.FirstOrder.SetTheory.MembershipBoundedOperationPresentation
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations

@[expose] public section
namespace LO.FirstOrder.SetTheory

def boundedInstantiateBody {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  φ.subst (t :> Semiterm.bvar)

theorem boundedInstantiateBody_membershipBounded {ξ : Type*} {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedInstantiateBody t φ) :=
  hφ.subst _

variable {V : Type*} [SetStructure V]

theorem eval_boundedInstantiateBody {ξ : Type*} {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedInstantiateBody t φ) ↔
      Semiformula.Evalm V (t.valm V e ε :> e) ε φ := by
  rw [boundedInstantiateBody,Semiformula.eval_substs]
  have hv : (fun j ↦ ((t :> Semiterm.bvar) j).valm V e ε) = (t.valm V e ε :> e) := by
    funext j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [hv]

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Pairing enumerates its two actual elements, without a graph witness. -/
noncomputable def godelDoubletonPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ doubleton (v 0) (v 1)) where
  mem z t := (.rel Language.Eq.eq ![z,t 0]) ⋎ (.rel Language.Eq.eq ![z,t 1])
  mem_bounded _ _ := .or (.rel _ _) (.rel _ _)
  eval_mem z t e ε := by
    change (z.valm V e ε = (t 0).valm V e ε ∨ z.valm V e ε = (t 1).valm V e ε) ↔ _
    exact mem_doubleton_iff.symm
  bex t φ := boundedInstantiateBody (t 0) φ ⋎ boundedInstantiateBody (t 1) φ
  bex_bounded t φ hφ := .or (boundedInstantiateBody_membershipBounded _ hφ)
    (boundedInstantiateBody_membershipBounded _ hφ)
  eval_bex t φ _hφ e ε := by
    change (Semiformula.Evalm V e ε (boundedInstantiateBody (t 0) φ) ∨
      Semiformula.Evalm V e ε (boundedInstantiateBody (t 1) φ)) ↔ _
    rw [eval_boundedInstantiateBody,eval_boundedInstantiateBody]
    constructor
    · intro h
      exact h.elim
        (fun h ↦ ⟨_,mem_doubleton_iff.mpr (.inl rfl),h⟩)
        (fun h ↦ ⟨_,mem_doubleton_iff.mpr (.inr rfl),h⟩)
    · rintro ⟨z,hz,h⟩
      rcases mem_doubleton_iff.mp hz with he | he
      · subst z; exact .inl h
      · subst z; exact .inr h

noncomputable def godelDiffPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ v 0 \ v 1) where
  mem z t := (.rel Language.Set.Rel.mem ![z,t 0]) ⋏ (.nrel Language.Set.Rel.mem ![z,t 1])
  mem_bounded _ _ := .and (.rel _ _) (.nrel _ _)
  eval_mem z t e ε := by
    change (z.valm V e ε ∈ (t 0).valm V e ε ∧ z.valm V e ε ∉ (t 1).valm V e ε) ↔ _
    exact mem_sdiff_iff.symm
  bex t φ := membershipBex (t 0) (φ ⋏ (.nrel Language.Set.Rel.mem ![#0,Rew.bShift (t 1)]))
  bex_bounded t φ hφ := .bex _ (.and hφ (.nrel _ _))
  eval_bex t φ _hφ e ε := by
    have hAtom (z : V) : Semiformula.Evalm V (z :> e) ε
        (.nrel Language.Set.Rel.mem ![#0,Rew.bShift (t 1)]) ↔ z ∉ (t 1).valm V e ε := by
      simp [Semiformula.eval_nrel,standardStructure]
    simp only [eval_membershipBex,LogicalConnective.HomClass.map_and,hAtom,mem_sdiff_iff]
    change (∃ z, z ∈ (t 0).valm V e ε ∧
      (Semiformula.Evalm V (z :> e) ε φ ∧ z ∉ (t 1).valm V e ε)) ↔ _
    exact ⟨fun ⟨z,hz,hφ,hNot⟩ ↦ ⟨z,⟨hz,hNot⟩,hφ⟩,
      fun ⟨z,⟨hz,hNot⟩,hφ⟩ ↦ ⟨z,hz,hφ,hNot⟩⟩

noncomputable def godelInterPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ v 0 ∩ v 1) where
  mem z t := (.rel Language.Set.Rel.mem ![z,t 0]) ⋏ (.rel Language.Set.Rel.mem ![z,t 1])
  mem_bounded _ _ := .and (.rel _ _) (.rel _ _)
  eval_mem z t e ε := by
    change (z.valm V e ε ∈ (t 0).valm V e ε ∧ z.valm V e ε ∈ (t 1).valm V e ε) ↔ _
    exact mem_inter_iff.symm
  bex t φ := membershipBex (t 0) (φ ⋏ (.rel Language.Set.Rel.mem ![#0,Rew.bShift (t 1)]))
  bex_bounded t φ hφ := .bex _ (.and hφ (.rel _ _))
  eval_bex t φ _hφ e ε := by
    have hAtom (z : V) : Semiformula.Evalm V (z :> e) ε
        (.rel Language.Set.Rel.mem ![#0,Rew.bShift (t 1)]) ↔ z ∈ (t 1).valm V e ε := by
      simp [Semiformula.eval_rel,standardStructure]
    simp only [eval_membershipBex,LogicalConnective.HomClass.map_and,hAtom,mem_inter_iff]
    change (∃ z, z ∈ (t 0).valm V e ε ∧
      (Semiformula.Evalm V (z :> e) ε φ ∧ z ∈ (t 1).valm V e ε)) ↔ _
    exact ⟨fun ⟨z,hz,hφ,hIn⟩ ↦ ⟨z,⟨hz,hIn⟩,hφ⟩,
      fun ⟨z,⟨hz,hIn⟩,hφ⟩ ↦ ⟨z,hz,hφ,hIn⟩⟩

noncomputable def godelSUnionPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 1 → V ↦ ⋃ˢ (v 0)) where
  mem z t := boundedSUnionMem z (t 0)
  mem_bounded z t := boundedSUnionMem_membershipBounded z (t 0)
  eval_mem z t e ε := eval_boundedSUnionMem_iff z (t 0) e ε
  bex t φ := membershipBex (t 0) (membershipBex #0 (boundedLiftBody 1 φ))
  bex_bounded t φ hφ := .bex _ (.bex #0 (boundedLiftBody_membershipBounded 1 hφ))
  eval_bex t φ _hφ e ε := by
    have hBody (v z : V) :
        Semiformula.Evalm V (z :> v :> e) ε (boundedLiftBody 1 φ) ↔
          Semiformula.Evalm V (z :> e) ε φ :=
      eval_boundedLiftBody 1 φ z ![v] e ε
    simp only [eval_membershipBex,Semiterm.val_bvar,Matrix.cons_val_zero,hBody]
    change (∃ v ∈ (t 0).valm V e ε, ∃ z ∈ v, Semiformula.Evalm V (z :> e) ε φ) ↔ _
    exact ⟨fun ⟨v,hv,z,hz,hφ⟩ ↦ ⟨z,mem_sUnion_iff.mpr ⟨v,hv,hz⟩,hφ⟩,
      fun ⟨z,hz,hφ⟩ ↦ by obtain ⟨v,hv,hzv⟩ := mem_sUnion_iff.mp hz; exact ⟨v,hv,z,hzv,hφ⟩⟩

/-- A domain element is enumerated through an actual row and one of
its members. The bounded membership test discards malformed rows. -/
noncomputable def godelDomainPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 1 → V ↦ domain (v 0)) where
  mem z t := boundedDomainMemGraph z (t 0)
  mem_bounded z t := boundedDomainMemGraph_membershipBounded z (t 0)
  eval_mem z t e ε := eval_boundedDomainMemGraph_iff z (t 0) e ε
  bex t φ := membershipBex (t 0) (membershipBex #0 (membershipBex #0
    (boundedDomainMemGraph #0 (boundedLiftTerm 3 (t 0)) ⋏ boundedLiftBody 2 φ)))
  bex_bounded t φ hφ := .bex _ (.bex #0 (.bex #0
    (.and (boundedDomainMemGraph_membershipBounded _ _) (boundedLiftBody_membershipBounded 2 hφ))))
  eval_bex t φ _hφ e ε := by
    have hMem (p u x : V) : Semiformula.Evalm V (x :> u :> p :> e) ε
        (boundedDomainMemGraph #0 (boundedLiftTerm 3 (t 0))) ↔
          x ∈ domain ((t 0).valm V e ε) := by
      rw [eval_boundedDomainMemGraph_iff]
      have hLift : (boundedLiftTerm 3 (t 0)).valm V (x :> u :> p :> e) ε =
          (t 0).valm V e ε := eval_boundedLiftTerm 3 ![x,u,p] e ε (t 0)
      rw [hLift]
      rfl
    have hBody (p u x : V) :
        Semiformula.Evalm V (x :> u :> p :> e) ε (boundedLiftBody 2 φ) ↔
          Semiformula.Evalm V (x :> e) ε φ := eval_boundedLiftBody 2 φ x ![u,p] e ε
    simp only [eval_membershipBex,LogicalConnective.HomClass.map_and,
      Semiterm.val_bvar,Matrix.cons_val_zero,hMem,hBody]
    change (∃ p ∈ (t 0).valm V e ε, ∃ u ∈ p, ∃ x ∈ u,
      x ∈ domain ((t 0).valm V e ε) ∧ Semiformula.Evalm V (x :> e) ε φ) ↔ _
    constructor
    · rintro ⟨_p,_hp,_u,_hu,x,_hx,hDom,hφ⟩
      exact ⟨x,hDom,hφ⟩
    · rintro ⟨x,hDom,hφ⟩
      obtain ⟨y,hxy⟩ := mem_domain_iff.mp hDom
      refine ⟨⟨x,y⟩ₖ,hxy,doubleton x y,?_,x,by simp,hDom,hφ⟩
      simp [kpair,← pair_eq_doubleton]

end LO.FirstOrder.SetTheory
