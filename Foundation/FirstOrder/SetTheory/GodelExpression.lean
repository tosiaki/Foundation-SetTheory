module

public import Foundation.FirstOrder.SetTheory.GodelOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Finite expressions in exactly the ten Gödel operations, with any
external type of input labels. There are no implicit set constants. -/
inductive GodelExpr (ι : Type*) : Type _
  | var : ι → GodelExpr ι
  | doubleton : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | prod : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | membershipRestriction : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | diff : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | inter : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | sUnion : GodelExpr ι → GodelExpr ι
  | domain : GodelExpr ι → GodelExpr ι
  | inverse : GodelExpr ι → GodelExpr ι
  | tripleCycle : GodelExpr ι → GodelExpr ι
  | tripleSwap : GodelExpr ι → GodelExpr ι

namespace GodelExpr

variable {ι κ η : Type*}

/-- Simultaneous replacement of input variables by finite expressions. -/
def subst (E : GodelExpr ι) (σ : ι → GodelExpr κ) : GodelExpr κ :=
  match E with
  | .var i => σ i
  | .doubleton E F => .doubleton (E.subst σ) (F.subst σ)
  | .prod E F => .prod (E.subst σ) (F.subst σ)
  | .membershipRestriction E F => .membershipRestriction (E.subst σ) (F.subst σ)
  | .diff E F => .diff (E.subst σ) (F.subst σ)
  | .inter E F => .inter (E.subst σ) (F.subst σ)
  | .sUnion E => .sUnion (E.subst σ)
  | .domain E => .domain (E.subst σ)
  | .inverse E => .inverse (E.subst σ)
  | .tripleCycle E => .tripleCycle (E.subst σ)
  | .tripleSwap E => .tripleSwap (E.subst σ)

/-- Relabeling inputs is the variable-only case of substitution. -/
def rename (E : GodelExpr ι) (f : ι → κ) : GodelExpr κ :=
  E.subst (fun i ↦ .var (f i))

@[simp] theorem subst_var (E : GodelExpr ι) : E.subst .var = E := by
  induction E <;> simp_all [subst]

theorem subst_subst (E : GodelExpr ι) (σ : ι → GodelExpr κ) (τ : κ → GodelExpr η) :
    (E.subst σ).subst τ = E.subst (fun i ↦ (σ i).subst τ) := by
  induction E <;> simp_all [subst]

@[simp] theorem rename_id (E : GodelExpr ι) : E.rename id = E := subst_var E

theorem rename_rename (E : GodelExpr ι) (f : ι → κ) (g : κ → η) :
    (E.rename f).rename g = E.rename (g ∘ f) := by
  simp only [rename,subst_subst,subst,Function.comp_apply]

def singleton (E : GodelExpr ι) : GodelExpr ι := .doubleton E E
def binaryUnion (E F : GodelExpr ι) : GodelExpr ι := .sUnion (.doubleton E F)
def kpair (E F : GodelExpr ι) : GodelExpr ι := .doubleton E.singleton (.doubleton E F)
def range (E : GodelExpr ι) : GodelExpr ι := .domain (.inverse E)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Evaluation uses the existing set operations unchanged. -/
noncomputable def eval (E : GodelExpr ι) (v : ι → V) : V :=
  match E with
  | .var i => v i
  | .doubleton E F => SetTheory.doubleton (E.eval v) (F.eval v)
  | .prod E F => E.eval v ×ˢ F.eval v
  | .membershipRestriction E F => SetTheory.membershipRestriction (E.eval v) (F.eval v)
  | .diff E F => E.eval v \ F.eval v
  | .inter E F => E.eval v ∩ F.eval v
  | .sUnion E => ⋃ˢ E.eval v
  | .domain E => SetTheory.domain (E.eval v)
  | .inverse E => SetTheory.inverse (E.eval v)
  | .tripleCycle E => SetTheory.tripleCycle (E.eval v)
  | .tripleSwap E => SetTheory.tripleSwap (E.eval v)

@[simp] theorem eval_subst (E : GodelExpr ι) (σ : ι → GodelExpr κ) (v : κ → V) :
    (E.subst σ).eval v = E.eval (fun i ↦ (σ i).eval v) := by
  induction E <;> simp_all [subst,eval]

@[simp] theorem eval_rename (E : GodelExpr ι) (f : ι → κ) (v : κ → V) :
    (E.rename f).eval v = E.eval (v ∘ f) := by
  simp only [rename,eval_subst,eval,Function.comp_def]

@[simp] theorem eval_singleton (E : GodelExpr ι) (v : ι → V) :
    E.singleton.eval v = {E.eval v} := rfl

@[simp] theorem eval_binaryUnion (E F : GodelExpr ι) (v : ι → V) :
    (E.binaryUnion F).eval v = E.eval v ∪ F.eval v := rfl

@[simp] theorem eval_kpair (E F : GodelExpr ι) (v : ι → V) :
    (E.kpair F).eval v = ⟨E.eval v,F.eval v⟩ₖ := by
  change SetTheory.doubleton ({E.eval v} : V)
    (SetTheory.doubleton (E.eval v) (F.eval v)) = ⟨E.eval v,F.eval v⟩ₖ
  unfold SetTheory.kpair
  rw [pair_eq_doubleton,pair_eq_doubleton]

@[simp] theorem eval_range (E : GodelExpr ι) (v : ι → V) :
    E.range.eval v = SetTheory.range (E.eval v) := by
  simp only [range,eval,domain_inverse]

end GodelExpr

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Closure under the ten operations is a purely closure-theoretic
condition: the class need not be transitive or definable. -/
structure IsClosedUnderGodelOperations (U : V → Prop) : Prop where
  doubleton : ∀ {x y}, U x → U y → U (SetTheory.doubleton x y)
  prod : ∀ {x y}, U x → U y → U (x ×ˢ y)
  membershipRestriction : ∀ {x y}, U x → U y → U (SetTheory.membershipRestriction x y)
  diff : ∀ {x y}, U x → U y → U (x \ y)
  inter : ∀ {x y}, U x → U y → U (x ∩ y)
  sUnion : ∀ {x}, U x → U (⋃ˢ x)
  domain : ∀ {x}, U x → U (SetTheory.domain x)
  inverse : ∀ {x}, U x → U (SetTheory.inverse x)
  tripleCycle : ∀ {x}, U x → U (SetTheory.tripleCycle x)
  tripleSwap : ∀ {x}, U x → U (SetTheory.tripleSwap x)

theorem IsClosedUnderGodelOperations.expression_mem {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {ι : Type*}
    (E : GodelExpr ι) (v : ι → V) (hv : ∀ i, U (v i)) : U (E.eval v) := by
  induction E with
  | var i => exact hv i
  | doubleton E F hE hF => exact hU.doubleton hE hF
  | prod E F hE hF => exact hU.prod hE hF
  | membershipRestriction E F hE hF => exact hU.membershipRestriction hE hF
  | diff E F hE hF => exact hU.diff hE hF
  | inter E F hE hF => exact hU.inter hE hF
  | sUnion E hE => exact hU.sUnion hE
  | domain E hE => exact hU.domain hE
  | inverse E hE => exact hU.inverse hE
  | tripleCycle E hE => exact hU.tripleCycle hE
  | tripleSwap E hE => exact hU.tripleSwap hE

end LO.FirstOrder.SetTheory
