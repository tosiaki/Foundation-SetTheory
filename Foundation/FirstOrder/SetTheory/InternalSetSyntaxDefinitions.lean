module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntax
public import Foundation.FirstOrder.SetTheory.SetCodeNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! Parameter-free graph formulas for the exact native syntax trees.
The output is always the first variable. Numeral tags are formula-named
sets; no closed terms are added to the pure membership language. -/

def internalSetBvar.dfn : Semisentence ℒₛₑₜ 2 := f“p i.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ !kpair.dfn p z i”

def internalSetFvar.dfn : Semisentence ℒₛₑₜ 2 := f“p x.
  ∃ z, !((SetCodeExpr.nat 1).name) z ∧ !kpair.dfn p z x”

def internalSetRel.dfn : Semisentence ℒₛₑₜ 4 := f“p r t u.
  ∃ z a e, !((SetCodeExpr.nat 0).name) z ∧ !((SetCodeExpr.nat 2).name) a ∧
    !(SetCodeExpr.empty.name) e ∧
    !kpair.dfn p z (!kpair.dfn a (!kpair.dfn r (!kpair.dfn t (!kpair.dfn u e))))”

def internalSetNRel.dfn : Semisentence ℒₛₑₜ 4 := f“p r t u.
  ∃ z a e, !((SetCodeExpr.nat 1).name) z ∧ !((SetCodeExpr.nat 2).name) a ∧
    !(SetCodeExpr.empty.name) e ∧
    !kpair.dfn p z (!kpair.dfn a (!kpair.dfn r (!kpair.dfn t (!kpair.dfn u e))))”

def internalSetVerum.dfn : Semisentence ℒₛₑₜ 1 :=
  (SetCodeExpr.pair (SetCodeExpr.nat 2) SetCodeExpr.empty).name

def internalSetFalsum.dfn : Semisentence ℒₛₑₜ 1 :=
  (SetCodeExpr.pair (SetCodeExpr.nat 3) SetCodeExpr.empty).name

def internalSetAnd.dfn : Semisentence ℒₛₑₜ 3 := f“p a b.
  ∃ z, !((SetCodeExpr.nat 4).name) z ∧ !kpair.dfn p z (!kpair.dfn a b)”

def internalSetOr.dfn : Semisentence ℒₛₑₜ 3 := f“p a b.
  ∃ z, !((SetCodeExpr.nat 5).name) z ∧ !kpair.dfn p z (!kpair.dfn a b)”

def internalSetAll.dfn : Semisentence ℒₛₑₜ 2 := f“p a.
  ∃ z, !((SetCodeExpr.nat 6).name) z ∧ !kpair.dfn p z a”

def internalSetExs.dfn : Semisentence ℒₛₑₜ 2 := f“p a.
  ∃ z, !((SetCodeExpr.nat 7).name) z ∧ !kpair.dfn p z a”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance internalSetBvar.defined :
    ℒₛₑₜ-function₁[V] internalSetBvar via internalSetBvar.dfn :=
  ⟨fun v ↦ by simp [internalSetBvar.dfn, internalSetBvar]⟩

instance internalSetFvar.defined :
    ℒₛₑₜ-function₁[V] internalSetFvar via internalSetFvar.dfn :=
  ⟨fun v ↦ by simp [internalSetFvar.dfn, internalSetFvar]⟩

instance internalSetRel.defined :
    ℒₛₑₜ-function₃[V] internalSetRel via internalSetRel.dfn :=
  ⟨fun v ↦ by simp [internalSetRel.dfn, internalSetRel, SetCodeExpr.value]⟩

instance internalSetNRel.defined :
    ℒₛₑₜ-function₃[V] internalSetNRel via internalSetNRel.dfn :=
  ⟨fun v ↦ by simp [internalSetNRel.dfn, internalSetNRel, SetCodeExpr.value]⟩

instance internalSetVerum.defined :
    ℒₛₑₜ-function₀[V] (internalSetVerum : V) via internalSetVerum.dfn :=
  ⟨fun v ↦ by simp [internalSetVerum.dfn, internalSetVerum, SetCodeExpr.value]⟩

instance internalSetFalsum.defined :
    ℒₛₑₜ-function₀[V] (internalSetFalsum : V) via internalSetFalsum.dfn :=
  ⟨fun v ↦ by simp [internalSetFalsum.dfn, internalSetFalsum, SetCodeExpr.value]⟩

instance internalSetAnd.defined :
    ℒₛₑₜ-function₂[V] internalSetAnd via internalSetAnd.dfn :=
  ⟨fun v ↦ by simp [internalSetAnd.dfn, internalSetAnd]⟩

instance internalSetOr.defined :
    ℒₛₑₜ-function₂[V] internalSetOr via internalSetOr.dfn :=
  ⟨fun v ↦ by simp [internalSetOr.dfn, internalSetOr]⟩

instance internalSetAll.defined :
    ℒₛₑₜ-function₁[V] internalSetAll via internalSetAll.dfn :=
  ⟨fun v ↦ by simp [internalSetAll.dfn, internalSetAll]⟩

instance internalSetExs.defined :
    ℒₛₑₜ-function₁[V] internalSetExs via internalSetExs.dfn :=
  ⟨fun v ↦ by simp [internalSetExs.dfn, internalSetExs]⟩

end LO.FirstOrder.SetTheory
