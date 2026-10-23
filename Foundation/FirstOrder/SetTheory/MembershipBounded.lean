module

public import Foundation.FirstOrder.SetTheory.Basic
public import Foundation.FirstOrder.SetTheory.Ordinal

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Universal membership-bounded quantification. The bounding term is
shifted, so it is evaluated before the new variable is introduced. -/
def membershipBall (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n :=
  ∀⁰ (Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift t] ⋎ φ)

/-- Existential membership-bounded quantification. -/
def membershipBex (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n :=
  ∃⁰ (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift t] ⋏ φ)

/-- The membership-bounded (Delta-zero) fragment of the existing syntax.
This is a syntactic predicate, not a claim that all formulas are absolute. -/
inductive IsMembershipBounded : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → Prop
  | verum : IsMembershipBounded (⊤ : Semiformula ℒₛₑₜ ξ n)
  | falsum : IsMembershipBounded (⊥ : Semiformula ℒₛₑₜ ξ n)
  | rel (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsMembershipBounded (.rel r v)
  | nrel (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsMembershipBounded (.nrel r v)
  | and {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsMembershipBounded φ → IsMembershipBounded ψ → IsMembershipBounded (φ ⋏ ψ)
  | or {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsMembershipBounded φ → IsMembershipBounded ψ → IsMembershipBounded (φ ⋎ ψ)
  | ball (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsMembershipBounded φ → IsMembershipBounded (membershipBall t φ)
  | bex (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsMembershipBounded φ → IsMembershipBounded (membershipBex t φ)

namespace IsMembershipBounded

theorem neg {φ : Semiformula ℒₛₑₜ ξ n} (h : IsMembershipBounded φ) :
    IsMembershipBounded (∼ φ) := by
  induction h with
  | verum => exact .falsum
  | falsum => exact .verum
  | rel r v => exact .nrel r v
  | nrel r v => exact .rel r v
  | and _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | ball t _ ih => exact .bex t ih
  | bex t _ ih => exact .ball t ih

theorem imp {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (φ ➝ ψ) := .or hφ.neg hψ

theorem iff {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (φ ⭤ ψ) := .and (hφ.imp hψ) (hψ.imp hφ)

end IsMembershipBounded

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_membershipBall (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula.Evalm V e ε (membershipBall t φ) ↔
      ∀ x ∈ t.valm V e ε, Semiformula.Evalm V (x :> e) ε φ := by
  simp [membershipBall, Semiformula.eval_all, Semiformula.eval_nrel,
    standardStructure, Semiterm.val_bShift, ← imp_iff_not_or]

@[simp] theorem eval_membershipBex (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula.Evalm V e ε (membershipBex t φ) ↔
      ∃ x ∈ t.valm V e ε, Semiformula.Evalm V (x :> e) ε φ := by
  simp [membershipBex, Semiformula.eval_ex, Semiformula.eval_rel,
    standardStructure, Semiterm.val_bShift]

/-- The set-theoretic language has no function symbols, so its terms
commute with the inclusion of every induced membership substructure. -/
theorem setTerm_val_subtype {U : Set V} (e : Fin n → U) (ε : ξ → U)
    (t : Semiterm ℒₛₑₜ ξ n) :
    (t.valm U e ε).val = t.valm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) := by
  cases t with
  | bvar i => rfl
  | fvar i => rfl
  | func f _ => exact Empty.elim f

omit [SetStructure V] in
private theorem subtype_cons_values {U : Set V} (e : Fin n → U) (x : U) :
    (fun i ↦ ((x :> e) i).val) = (x.val :> fun i ↦ (e i).val) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Membership-bounded formulas are absolute for every transitive class
with inherited membership. The class is an arbitrary Lean predicate:
it need not be an internal set, definable, or a model of ZF. -/
theorem IsMembershipBounded.eval_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → U) (ε : ξ → U) :
    Semiformula.Evalm U e ε φ ↔
      Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ := by
  induction hφ with
  | verum => simp
  | falsum => simp
  | rel r v =>
    cases r with
    | eq =>
      change (v 0).valm U e ε = (v 1).valm U e ε ↔ _
      rw [Subtype.ext_iff, setTerm_val_subtype, setTerm_val_subtype]
      rfl
    | mem =>
      change ((v 0).valm U e ε).val ∈ ((v 1).valm U e ε).val ↔ _
      rw [setTerm_val_subtype, setTerm_val_subtype]
      rfl
  | nrel r v =>
    cases r with
    | eq =>
      change ¬ (v 0).valm U e ε = (v 1).valm U e ε ↔ _
      rw [Subtype.ext_iff, setTerm_val_subtype, setTerm_val_subtype]
      rfl
    | mem =>
      change ((v 0).valm U e ε).val ∉ ((v 1).valm U e ε).val ↔ _
      rw [setTerm_val_subtype, setTerm_val_subtype]
      rfl
  | and _ _ ihφ ihψ => exact and_congr (ihφ e ε) (ihψ e ε)
  | or _ _ ihφ ihψ => exact or_congr (ihφ e ε) (ihψ e ε)
  | @ball ξ n t φ _ ih =>
    rw [eval_membershipBall, eval_membershipBall]
    constructor
    · intro h x hx
      have hxMem : x ∈ (t.valm U e ε).val := (setTerm_val_subtype e ε t).symm ▸ hx
      have hxU := hU _ (t.valm U e ε).property x hxMem
      have hh := (ih (e := (⟨x, hxU⟩ : U) :> e) ε).mp (h ⟨x, hxU⟩ hxMem)
      simpa only [subtype_cons_values] using hh
    · intro h x hx
      apply (ih (e := x :> e) ε).mpr
      have hxMem : x.val ∈ t.valm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) :=
        (setTerm_val_subtype e ε t) ▸ hx
      simpa only [subtype_cons_values] using h x.val hxMem
  | @bex ξ n t φ _ ih =>
    rw [eval_membershipBex, eval_membershipBex]
    constructor
    · rintro ⟨x, hx, hBody⟩
      refine ⟨x.val, (setTerm_val_subtype e ε t) ▸ hx, ?_⟩
      simpa only [subtype_cons_values] using (ih (e := x :> e) ε).mp hBody
    · rintro ⟨x, hx, hBody⟩
      have hxMem : x ∈ (t.valm U e ε).val := (setTerm_val_subtype e ε t).symm ▸ hx
      have hxU := hU _ (t.valm U e ε).property x hxMem
      refine ⟨⟨x, hxU⟩, hxMem, (ih (e := (⟨x, hxU⟩ : U) :> e) ε).mpr ?_⟩
      simpa only [subtype_cons_values] using hBody

section InternalSet
variable (A : V)
local instance : SetStructure {x : V // x ∈ A} := submodel (fun x : V ↦ x ∈ A)

/-- The internal-set version of bounded absoluteness. -/
theorem IsMembershipBounded.eval_transitive_set_iff [Nonempty V] [V ⊧ₘ* 𝗭]
    (hA : IsTransitive A) {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ)
    (e : Fin n → {x : V // x ∈ A}) (ε : ξ → {x : V // x ∈ A}) :
    Semiformula.Evalm {x : V // x ∈ A} e ε φ ↔
      Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ :=
  hφ.eval_subtype_iff (fun a ha b hb ↦ hA.transitive a ha b hb) e ε

end InternalSet

end LO.FirstOrder.SetTheory

