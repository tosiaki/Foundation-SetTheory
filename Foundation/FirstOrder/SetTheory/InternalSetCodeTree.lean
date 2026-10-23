module

public import Foundation.FirstOrder.SetTheory.SetSentenceNames
public import Foundation.FirstOrder.SetTheory.InternalSetSyntax

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed recognition of actual native Kuratowski pairs, including pairs
whose components are not grammatical syntax or finite ordinals. -/
def IsKPair.dfn : Semisentence ℒₛₑₜ 1 := f“p. ∃ x y, !kpair.dfn p x y”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def IsKPair (p : V) : Prop := ∃ x y, p = ⟨x,y⟩ₖ

instance IsKPair.defined : ℒₛₑₜ-predicate[V] IsKPair via IsKPair.dfn :=
  ⟨fun v ↦ by simp [IsKPair.dfn, IsKPair]⟩

instance IsKPair.definable : ℒₛₑₜ-predicate[V] IsKPair := IsKPair.defined.to_definable

@[simp] theorem isKPair_kpair (x y : V) : IsKPair ⟨x,y⟩ₖ := ⟨x,y,rfl⟩

theorem isKPair_iff_eq_kpair_proj {p : V} :
    IsKPair p ↔ p = ⟨kpair.π₁ p,kpair.π₂ p⟩ₖ := by
  constructor
  · rintro ⟨x,y,rfl⟩
    simp
  · intro h
    exact ⟨kpair.π₁ p,kpair.π₂ p,h⟩

theorem IsKPair.eq_kpair_proj {p : V} (hp : IsKPair p) :
    p = ⟨kpair.π₁ p,kpair.π₂ p⟩ₖ := isKPair_iff_eq_kpair_proj.mp hp

theorem IsKPair.not_isOrdinal {p : V} (hp : IsKPair p) : ¬ IsOrdinal p := by
  obtain ⟨x,y,rfl⟩ := hp
  exact SetSyntaxQuotation.pair_not_isOrdinal x y

theorem IsKPair.ne_empty {p : V} (hp : IsKPair p) : p ≠ ∅ := by
  intro h
  apply hp.not_isOrdinal
  rw [h]
  infer_instance

/-- The natural-successor and pair branches of the canonical parser are
disjoint in every native model; no external standardness is required. -/
theorem IsKPair.not_nat_successor {p : V} (hp : IsKPair p) :
    ¬ ∃ i ∈ (ω : V), p = succ i := by
  rintro ⟨i,hi,h⟩
  apply hp.not_isOrdinal
  rw [h]
  letI := IsOrdinal.nat hi
  infer_instance

@[simp] theorem succ_ne_empty (x : V) : succ x ≠ ∅ :=
  fun h ↦ not_mem_empty (h ▸ mem_succ_self x)

/-- Taking the union recovers the predecessor of any transitive set's
successor, not just the successor of a quoted standard natural number. -/
theorem IsTransitive.sUnion_succ {x : V} (hx : IsTransitive x) : ⋃ˢ (SetTheory.succ x) = x := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨y,hy,hzy⟩ := mem_sUnion_iff.mp hz
    rcases mem_succ_iff.mp hy with rfl | hy
    · exact hzy
    · exact hx.transitive y hy z hzy
  · intro hz
    exact mem_sUnion_iff.mpr ⟨x,mem_succ_self x,hz⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem IsKPair.rank_fst_lt {p : V} (hp : IsKPair p) :
    rank (kpair.π₁ p) ∈ rank p := by
  obtain ⟨x,y,rfl⟩ := hp
  simpa only [kpair.π₁_kpair] using rank_lt_kpair_left x y

theorem IsKPair.rank_snd_lt {p : V} (hp : IsKPair p) :
    rank (kpair.π₂ p) ∈ rank p := by
  obtain ⟨x,y,rfl⟩ := hp
  simpa only [kpair.π₂_kpair] using rank_lt_kpair_right x y

theorem rank_sUnion_lt_of_nat_successor {p : V}
    (hp : ∃ i ∈ (ω : V), p = succ i) : rank (⋃ˢ p) ∈ rank p := by
  obtain ⟨i,hi,rfl⟩ := hp
  rw [(IsOrdinal.nat hi).toIsTransitive.sUnion_succ]
  exact rank_lt_of_mem (mem_succ_self i)

end LO.FirstOrder.SetTheory

namespace LO.FirstOrder.SetTheory.SetCodeExpr

/-- Canonical value trees use natural-number leaves and Kuratowski pairs.
An arbitrary successor of a pair is deliberately not a constructor here. -/
inductive IsTree : SetCodeExpr → Prop
  | nat (n : ℕ) : IsTree (SetCodeExpr.nat n)
  | pair {a b : SetCodeExpr} : IsTree a → IsTree b → IsTree (.pair a b)

theorem IsTree.list {xs : List SetCodeExpr} (h : ∀ a ∈ xs, IsTree a) :
    IsTree (SetCodeExpr.list xs) := by
  induction xs with
  | nil => exact .nat 0
  | cons a xs ih =>
    exact .pair (h a (by simp)) (ih (fun b hb ↦ h b (by simp [hb])))

theorem IsTree.vector {k : ℕ} (v : Fin k → SetCodeExpr) (h : ∀ i, IsTree (v i)) :
    IsTree (SetCodeExpr.vector v) := by
  apply IsTree.list
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h i

end LO.FirstOrder.SetTheory.SetCodeExpr

namespace LO.FirstOrder.SetTheory

theorem setTermCodeExpr_isTree {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    SetCodeExpr.IsTree (setTermCodeExpr t) := by
  cases t with
  | bvar i => exact .pair (.nat 0) (.nat i.val)
  | fvar x => exact Empty.elim x
  | func f _ => exact Empty.elim f

theorem setRelCodeExpr_isTree {k : ℕ} (r : (ℒₛₑₜ).Rel k) :
    SetCodeExpr.IsTree (setRelCodeExpr k r) := by
  cases r
  · exact .nat 0
  · exact .nat 1

/-- The existing external quotation expressions are canonical value
trees. This is not a claim about arbitrary successor expressions. -/
theorem setFormulaCodeExpr_isTree {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    SetCodeExpr.IsTree (setFormulaCodeExpr φ) := by
  induction φ with
  | rel r v =>
    exact .pair (.nat _) (.pair (.nat _)
      (.pair (setRelCodeExpr_isTree r)
        (SetCodeExpr.IsTree.vector _ (fun i ↦ setTermCodeExpr_isTree (v i)))))
  | nrel r v =>
    exact .pair (.nat _) (.pair (.nat _)
      (.pair (setRelCodeExpr_isTree r)
        (SetCodeExpr.IsTree.vector _ (fun i ↦ setTermCodeExpr_isTree (v i)))))
  | verum => exact .pair (.nat 2) (.nat 0)
  | falsum => exact .pair (.nat 3) (.nat 0)
  | and p q ihp ihq => exact .pair (.nat 4) (.pair ihp ihq)
  | or p q ihp ihq => exact .pair (.nat 5) (.pair ihp ihq)
  | all p ih => exact .pair (.nat 6) ih
  | exs p ih => exact .pair (.nat 7) ih

end LO.FirstOrder.SetTheory
