module

public import Foundation.FirstOrder.SetTheory.Basic.Misc

@[expose] public section
namespace LO.FirstOrder.Language

/-- Expand the pure membership language by a family of relation symbols.
There are no new functions, hence every term remains a variable. -/
@[reducible] def setWithRelations (E : ℕ → Type) : Language where
  Func := Language.Set.Func
  Rel n := Language.Set.Rel n ⊕ E n

instance (E : ℕ → Type) : (setWithRelations E).Relational := ⟨fun _ ↦ inferInstanceAs (IsEmpty Empty)⟩

instance (E : ℕ → Type) [∀ n, DecidableEq (E n)] : (setWithRelations E).DecidableEq :=
  ⟨fun _ ↦ inferInstanceAs (DecidableEq Empty),fun n ↦ inferInstanceAs (DecidableEq (Set.Rel n ⊕ E n))⟩

instance (E : ℕ → Type) [∀ n, Encodable (E n)] : (setWithRelations E).Encodable :=
  ⟨fun _ ↦ inferInstanceAs (Encodable Empty),fun n ↦ inferInstanceAs (Encodable (Set.Rel n ⊕ E n))⟩

instance (E : ℕ → Type) : (setWithRelations E).Eq := ⟨Sum.inl Set.Rel.eq⟩
instance (E : ℕ → Type) : (setWithRelations E).Mem := ⟨Sum.inl Set.Rel.mem⟩

/-- The pure-language inclusion does not relabel variables. -/
def toSetWithRelations (E : ℕ → Type) : ℒₛₑₜ →ᵥ setWithRelations E :=
  ⟨id, Sum.inl⟩

/-- One distinguished predicate of arity r; empty at all other arities. -/
abbrev SingleSetRelation (r n : ℕ) := PLift (r = n)

def singleSetRelationSymbol (r : ℕ) : (setWithRelations (SingleSetRelation r)).Rel r :=
  Sum.inr ⟨rfl⟩

end LO.FirstOrder.Language
