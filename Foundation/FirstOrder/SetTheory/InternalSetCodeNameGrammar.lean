module

public import Foundation.FirstOrder.SetTheory.InternalSetCodeName
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A native set of parser nodes certifies that every node is either a
natural-number leaf or a Kuratowski pair whose components are also nodes.
This does not identify arbitrary hereditarily finite sets with code trees. -/
def IsInternalSetCodeTree.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ H, p ∈ H ∧ ∀ q ∈ H,
    q ∈ !isω ∨ (!IsKPair.dfn q ∧ !kpair.π₁.dfn q ∈ H ∧ !kpair.π₂.dfn q ∈ H)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def IsInternalSetCodeTree (p : V) : Prop :=
  ∃ H : V, p ∈ H ∧ ∀ q ∈ H,
    q ∈ (ω : V) ∨ (IsKPair q ∧ kpair.π₁ q ∈ H ∧ kpair.π₂ q ∈ H)

instance IsInternalSetCodeTree.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetCodeTree via IsInternalSetCodeTree.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetCodeTree.dfn, IsInternalSetCodeTree]⟩

instance IsInternalSetCodeTree.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetCodeTree :=
  IsInternalSetCodeTree.defined.to_definable

theorem IsInternalSetCodeTree.nat {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetCodeTree n := by
  refine ⟨{n}, by simp, ?_⟩
  intro q hq
  have hqn : q = n := by simpa using hq
  subst q
  exact Or.inl hn

theorem IsInternalSetCodeTree.kpair {x y : V}
    (hx : IsInternalSetCodeTree x) (hy : IsInternalSetCodeTree y) :
    IsInternalSetCodeTree ⟨x,y⟩ₖ := by
  obtain ⟨H,hxH,hH⟩ := hx
  obtain ⟨K,hyK,hK⟩ := hy
  refine ⟨insert ⟨x,y⟩ₖ (H ∪ K), by simp, ?_⟩
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact Or.inr ⟨isKPair_kpair x y, by simp [hxH], by simp [hyK]⟩
  · rcases mem_union_iff.mp hq with hq | hq
    · rcases hH q hq with hn | ⟨hp,h₁,h₂⟩
      · exact Or.inl hn
      · exact Or.inr ⟨hp, by simp [h₁], by simp [h₂]⟩
    · rcases hK q hq with hn | ⟨hp,h₁,h₂⟩
      · exact Or.inl hn
      · exact Or.inr ⟨hp, by simp [h₁], by simp [h₂]⟩

/-- Every certified native tree has one of its two genuine parser forms.
The child certificates use the same native node set, not an external tree. -/
theorem IsInternalSetCodeTree.cases {p : V} (hp : IsInternalSetCodeTree p) :
    p ∈ (ω : V) ∨ ∃ x y, p = ⟨x,y⟩ₖ ∧
      IsInternalSetCodeTree x ∧ IsInternalSetCodeTree y := by
  obtain ⟨H,hpH,hH⟩ := hp
  rcases hH p hpH with hn | ⟨hPair,h₁,h₂⟩
  · exact Or.inl hn
  · exact Or.inr ⟨kpair.π₁ p,kpair.π₂ p,hPair.eq_kpair_proj,
      ⟨H,h₁,hH⟩,⟨H,h₂,hH⟩⟩

/-- Free names need only be native code trees, not necessarily ordinals. -/
theorem IsInternalSetTerm.codeTree_of_free_codes {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : ∀ x ∈ X, IsInternalSetCodeTree x) :
    IsInternalSetCodeTree t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 0)).kpair
      (.nat (IsOrdinal.ω.transitive n ht.1 i hi))
  · exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 1)).kpair (hX x hx)

theorem IsInternalSetTerm.codeTree_of_free_subset {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : X ⊆ (ω : V)) :
    IsInternalSetCodeTree t :=
  ht.codeTree_of_free_codes (fun x hx ↦ .nat (hX x hx))

theorem IsInternalSetTerm.codeTree {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) : IsInternalSetCodeTree t :=
  ht.codeTree_of_free_subset (subset_refl _)

variable [V ⊧ₘ* 𝗭𝗙]

/-- Internal rank induction for native code trees. Only the induction
property must be definable; native nodes need not be externally standard. -/
theorem IsInternalSetCodeTree.induction (P : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P)
    (hNat : ∀ n ∈ (ω : V), P n)
    (hPair : ∀ x y, IsInternalSetCodeTree x → IsInternalSetCodeTree y →
      P x → P y → P ⟨x,y⟩ₖ) {p : V} (hp : IsInternalSetCodeTree p) : P p := by
  letI := hP
  have hAll : ∀ p : V, True → IsInternalSetCodeTree p → P p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ IsInternalSetCodeTree p → P p) (by definability)
    intro p _ ih hp
    rcases hp.cases with hn | ⟨x,y,rfl,hx,hy⟩
    · exact hNat p hn
    · exact hPair x y hx hy
        (ih x trivial (rank_lt_kpair_left x y) hx)
        (ih y trivial (rank_lt_kpair_right x y) hy)
  exact hAll p trivial hp

theorem IsInternalSetCodeTree.mem_cumulativeHierarchy_omega {p : V}
    (hp : IsInternalSetCodeTree p) : p ∈ cumulativeHierarchy (ω : V) := by
  exact hp.induction (fun p ↦ p ∈ cumulativeHierarchy (ω : V)) (by definability)
    (fun _ hn ↦ mem_cumulativeHierarchy_omega_of_mem_omega hn)
    (fun _ _ _ _ hx hy ↦ isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hx hy)

/-- All native formulas with code-tree free names have code-tree values.
The proof is native grammar induction, not external syntax decoding. -/
theorem IsInternalSetFormula.codeTree_of_free_codes {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : ∀ x ∈ X, IsInternalSetCodeTree x) :
    IsInternalSetCodeTree p := by
  refine IsInternalSetFormula.induction (fun _ p ↦ IsInternalSetCodeTree p)
    (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _hn hr ht hu
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 0)).kpair
      ((IsInternalSetCodeTree.nat (ofNat_mem_ω 2)).kpair
        ((IsInternalSetCodeTree.nat (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)).kpair
          ((ht.codeTree_of_free_codes hX).kpair
            ((hu.codeTree_of_free_codes hX).kpair (.nat empty_mem_ω)))))
  · intro n r t u _hn hr ht hu
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 1)).kpair
      ((IsInternalSetCodeTree.nat (ofNat_mem_ω 2)).kpair
        ((IsInternalSetCodeTree.nat (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)).kpair
          ((ht.codeTree_of_free_codes hX).kpair
            ((hu.codeTree_of_free_codes hX).kpair (.nat empty_mem_ω)))))
  · intro _n _hn
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 2)).kpair (.nat empty_mem_ω)
  · intro _n _hn
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 3)).kpair (.nat empty_mem_ω)
  · intro _n _p _q _hp _hq ihp ihq
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 4)).kpair (ihp.kpair ihq)
  · intro _n _p _q _hp _hq ihp ihq
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 5)).kpair (ihp.kpair ihq)
  · intro _n _p _hn _hp ih
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 6)).kpair ih
  · intro _n _p _hn _hp ih
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 7)).kpair ih

theorem IsInternalSetFormula.codeTree_of_free_subset {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ (ω : V)) :
    IsInternalSetCodeTree p :=
  hp.codeTree_of_free_codes (fun x hx ↦ .nat (hX x hx))

theorem IsInternalSetFormula.codeTree {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) : IsInternalSetCodeTree p :=
  hp.codeTree_of_free_subset (subset_refl _)

theorem IsInternalSetSentence.codeTree {p : V} (hp : IsInternalSetSentence p) :
    IsInternalSetCodeTree p :=
  IsInternalSetFormula.codeTree_of_free_subset hp (empty_subset _)

/-- Native natural-number leaves include internally nonstandard indices. -/
theorem internalSetCodeName_formula_of_nat {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName n) := by
  apply naturalNumber_induction
    (P := fun n ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName n))
    (by definability) ?_ ?_ n hn
  · simpa only [zero_def, internalSetCodeName_empty] using internalSetEmptyName_formula (V := V)
  · intro i hi ih
    rw [internalSetCodeName_succ hi]
    exact ih.succName

/-- The total compiler always returns a closed unary native formula,
including on raw inputs outside the canonical-tree domain. This is only
a grammar theorem, not a naming-correctness claim on malformed inputs. -/
theorem internalSetCodeName_formula (p : V) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName p) := by
  have hAll : ∀ p : V, True →
      IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName p) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName p)) (by definability)
    intro p _ ih
    by_cases hn : p ∈ (ω : V)
    · exact internalSetCodeName_formula_of_nat hn
    · by_cases hp : IsKPair p
      · obtain ⟨x,y,rfl⟩ := hp
        rw [internalSetCodeName_kpair]
        exact (ih x trivial (rank_lt_kpair_left x y)).pairName
          (ih y trivial (rank_lt_kpair_right x y))
      · have h0 : p ≠ ∅ := fun h ↦ hn (h ▸ empty_mem_ω)
        rw [internalSetCodeName_of_invalid h0 hn hp]
        exact internalSetEmptyName_formula
  exact hAll p trivial

end LO.FirstOrder.SetTheory
