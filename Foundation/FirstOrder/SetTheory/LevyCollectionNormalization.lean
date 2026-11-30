module

public import Foundation.FirstOrder.SetTheory.LevyDefinability
public import Foundation.FirstOrder.SetTheory.Collection

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Collection packages all existential witnesses over a bounded domain
into one set. This equivalence does not require a choice function. -/
theorem collection_exists_iff (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (A : V) :
    (∀ x ∈ A, ∃ y : V, R x y) ↔
      ∃ B : V, ∀ x ∈ A, ∃ y ∈ B, R x y := by
  constructor
  · exact collection_of_total R hR
  · rintro ⟨B, hB⟩ x hx
    obtain ⟨y, _, hy⟩ := hB x hx
    exact ⟨y, hy⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem definable_witness_relation {R : (Fin (k + 2) → V) → Prop}
    (hR : Language.Definable ℒₛₑₜ R) (v : Fin k → V) :
    ℒₛₑₜ-relation[V] (fun x y ↦ R (y :> x :> v)) := by
  let f : Fin (k + 2) → (Fin 2 → V) → V :=
    Fin.cases (fun w ↦ w 1) (Fin.cases (fun w ↦ w 0) (fun i _ ↦ v i))
  have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · exact Language.DefinableFunction.projection 1
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (v l)
  apply (hR.substitution hf).of_iff
  intro w
  apply iff_of_eq
  change R (w 1 :> w 0 :> v) = R (fun j ↦ f j w)
  apply congrArg R
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i

/-- The Collection step in Levy normalization. Assuming bounded closure
at the preceding Pi level, bounded universal quantification preserves a
positive Sigma level. All input arities and all witnesses are arbitrary;
no choice of one witness for each member of the bounded domain is made. -/
theorem levySigmaSuccessor_ball {s : ℕ}
    (hBall : ∀ {l : ℕ} {P : (Fin (l + 1) → V) → Prop},
      IsPiDefinable s P → ∀ i : Fin l,
        IsPiDefinable s (fun v : Fin l → V ↦ ∀ x ∈ v i, P (x :> v)))
    (hBex : ∀ {l : ℕ} {P : (Fin (l + 1) → V) → Prop},
      IsPiDefinable s P → ∀ i : Fin l,
        IsPiDefinable s (fun v : Fin l → V ↦ ∃ x ∈ v i, P (x :> v)))
    {P : (Fin (k + 1) → V) → Prop} (hP : IsSigmaDefinable (s + 1) P)
    (i : Fin k) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∀ x ∈ v i, P (x :> v)) := by
  obtain ⟨R, hR, hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  let S : (Fin (k + 3) → V) → Prop :=
    fun w ↦ R (w 0 :> w 1 :> fun j ↦ w j.succ.succ.succ)
  have hS : IsPiDefinable s S := by
    apply (hR.reindex (Fin.cases 0 (Fin.cases 1 (fun j ↦ j.succ.succ.succ)))).of_iff
    intro w
    apply iff_of_eq
    congr 1
    funext j
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) j
  have hMatrix := hBall (hBex hS (1 : Fin (k + 2))) i.succ
  have hNormal : IsSigmaDefinable (s + 1)
      (fun v : Fin k → V ↦ ∃ B : V, ∀ x ∈ v i,
        ∃ y ∈ B, R (y :> x :> v)) := by
    exact hMatrix.exists
  apply hNormal.of_iff
  intro v
  rw [← collection_exists_iff (fun x y ↦ R (y :> x :> v))
    (definable_witness_relation hR.to_definable v) (v i)]
  constructor
  · intro h x hx
    exact (hPR (x :> v)).mpr (h x hx)
  · intro h x hx
    exact (hPR (x :> v)).mp (h x hx)

end LO.FirstOrder.SetTheory
