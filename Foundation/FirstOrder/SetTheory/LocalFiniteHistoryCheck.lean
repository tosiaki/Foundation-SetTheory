module

public import Foundation.FirstOrder.SetTheory.LocalFiniteHistoryRows
public import Foundation.FirstOrder.SetTheory.FiniteHistoryInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Exactness of a local finite certificate needs the transition law only
on correct previous values. No correctness hypothesis on spurious tables
or local instance of Replacement is required. -/
theorem evalInSet_localFiniteHistoryCheck_eq {n : ℕ} {M F k U : V}
    (hM : IsTransitive M) (init : Semisentence ℒₛₑₜ (n+1)) (step : Semisentence ℒₛₑₜ (n+4))
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (hk : k ∈ (ω : V)) (hF : F ∈ M)
    (hkM : k ∈ M) (hK : succ k ∈ M) (hU : U ∈ M) (hZ : (0 : V) ∈ M)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    (hInit : ∀ t ∈ M, evalInSet M (t :> e) Empty.elim init ↔ t = G 0)
    (hStep : ∀ i ∈ k, G i ∈ M → ∀ y ∈ M,
      evalInSet M (y :> i :> succ i :> G i :> e) Empty.elim step ↔ y = G (succ i)) :
    evalInSet M (F :> k :> succ k :> U :> (0 : V) :> e) Empty.elim (localFiniteHistoryCheck init step) ↔
      F ∈ U ^ succ k ∧ F = classFunctionRestriction G hG (succ k) := by
  rw [evalInSet_localFiniteHistoryCheck_rows hM init step e he hF hkM hK hU hZ]
  apply and_congr_right
  intro hf
  have hFun := IsFunction.of_mem hf
  have hd := domain_eq_of_mem_function hf
  letI := IsOrdinal.nat hk
  have h0 : (0 : V) ∈ succ k := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k,mem_succ_self k⟩
  have hSucc {i : V} (hi : i ∈ k) : succ i ∈ succ k := by
    letI := IsOrdinal.of_mem hi
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))
  have hValueM {i : V} (hi : i ∈ succ k) : F ‘ i ∈ M :=
    hM.transitive _ hU _ (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  constructor
  · rintro ⟨⟨t,ht,hzt,hInitT⟩,hRows⟩
    apply classFunctionRestriction_eq_of_finite_recursion G hG hk hFun hd
      ((value_eq_of_kpair_mem hf hzt).trans ((hInit t ht).mp hInitT))
    intro i hi hOld
    obtain ⟨j,_,x,hx,y,hy,rfl,hxRow,hyRow,hAccept⟩ := hRows i hi
    have hxG := (value_eq_of_kpair_mem hf hxRow).symm.trans hOld
    rw [hxG] at hAccept hx
    exact (value_eq_of_kpair_mem hf hyRow).trans ((hStep i hi hx y hy).mp hAccept)
  · intro hGraph
    have hRow {i : V} (hi : i ∈ succ k) : (⟨i,G i⟩ₖ : V) ∈ F := by
      rw [hGraph]
      exact kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩
    have hGM {i : V} (hi : i ∈ succ k) : G i ∈ M :=
      (value_eq_of_kpair_mem hf (hRow hi)) ▸ hValueM hi
    refine ⟨⟨G 0,hGM h0,hRow h0,(hInit _ (hGM h0)).mpr rfl⟩,?_⟩
    intro i hi
    have hiK := mem_succ_iff.mpr (Or.inr hi)
    have hsK := hSucc hi
    exact ⟨succ i,hM.transitive _ hK _ hsK,G i,hGM hiK,G (succ i),hGM hsK,rfl,hRow hiK,hRow hsK,
      (hStep i hi (hGM hiK) _ (hGM hsK)).mpr rfl⟩

end LO.FirstOrder.SetTheory
