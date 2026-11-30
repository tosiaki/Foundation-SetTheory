module

public import Foundation.FirstOrder.SetTheory.LocalRepresentedRelation

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- If a presentation pool covers D, local equality-to-a-named-value and
comparison tests put the actual restriction of R in Def(M). Neither the
denotation function nor R is a parameter of the formula. -/
theorem mem_definablePowerSet_of_presentedRelation {n : ℕ} {M R : V}
    (hM : IsTransitive M) (D P : Semiterm ℒₛₑₜ Empty n)
    (matchVal compare : Semisentence ℒₛₑₜ (n+2)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (v : V → V)
    (hRows : D.valm V e Empty.elim ×ˢ D.valm V e Empty.elim ⊆ M)
    (hOnto : ∀ x ∈ D.valm V e Empty.elim, ∃ p ∈ P.valm V e Empty.elim, v p = x)
    (hMatch : ∀ p ∈ P.valm V e Empty.elim, ∀ x ∈ D.valm V e Empty.elim,
      evalInSet M (p :> x :> e) Empty.elim matchVal ↔ v p = x)
    (hCompare : ∀ p ∈ P.valm V e Empty.elim, ∀ q ∈ P.valm V e Empty.elim,
      evalInSet M (p :> q :> e) Empty.elim compare ↔ (⟨v p,v q⟩ₖ : V) ∈ R) :
    R ∩ (D.valm V e Empty.elim ×ˢ D.valm V e Empty.elim) ∈ definablePowerSet M := by
  have hSub : R ∩ (D.valm V e Empty.elim ×ˢ D.valm V e Empty.elim) ⊆
      D.valm V e Empty.elim ×ˢ D.valm V e Empty.elim := fun _ hz ↦ (mem_inter_iff.mp hz).2
  apply mem_definablePowerSet_of_localRelation hM D (localRepresentedRelation P matchVal compare)
    e he hSub (subset_trans hSub hRows)
  intro x hx y hy
  have hD := closedSetTerm_mem_of_assignment e he D
  rw [evalInSet_localRepresentedRelation_iff hM P matchVal compare e he
    (hM.transitive _ hD x hx) (hM.transitive _ hD y hy),mem_inter_iff,kpair_mem_iff]
  constructor
  · rintro ⟨p,hp,q,hq,hpx,hqy,hpq⟩
    have h := (hCompare p hp q hq).mp hpq
    rw [(hMatch p hp x hx).mp hpx,(hMatch q hq y hy).mp hqy] at h
    exact ⟨h,hx,hy⟩
  · rintro ⟨hxy,_,_⟩
    obtain ⟨p,hp,hpx⟩ := hOnto x hx
    obtain ⟨q,hq,hqy⟩ := hOnto y hy
    exact ⟨p,hp,q,hq,(hMatch p hp x hx).mpr hpx,(hMatch q hq y hy).mpr hqy,
      (hCompare p hp q hq).mpr (by simpa only [hpx,hqy] using hxy)⟩

end LO.FirstOrder.SetTheory
