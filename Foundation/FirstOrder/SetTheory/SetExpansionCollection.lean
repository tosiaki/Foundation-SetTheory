module

public import Foundation.FirstOrder.SetTheory.SetLanguageWithRelations
public import Foundation.FirstOrder.SetTheory.Collection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
local notation "L" => Language.setWithRelations E

/-- Transfer a pure definition, with its actual parameters unchanged, to
an expansion whose reduct is the given membership structure. -/
theorem definable_in_setExpansion [s : Structure L V]
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    {k : ℕ} {P : (Fin k → V) → Prop} (h : Language.Definable ℒₛₑₜ P) : Language.Definable L P := by
  obtain ⟨φ,hφ⟩ := h.definable
  refine ⟨φ.lMap (Language.toSetWithRelations E),fun e ↦ ?_⟩
  change Semiformula.Eval s e id _ ↔ P e
  rw [Semiformula.eval_lMap,hred]
  exact hφ e

variable [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A class of ordinals has a least member as soon as its traces on
ordinal successors are sets. It need not be definable in the pure language. -/
theorem exists_least_ordinal_of_set_traces (P : V → Prop)
    (hsep : ∀ β : V, IsOrdinal β → ∃ B : V, ∀ ξ : V, ξ ∈ B ↔ ξ ∈ succ β ∧ P ξ)
    (hex : ∃ α : V, IsOrdinal α ∧ P α) :
    ∃ α : V, IsOrdinal α ∧ P α ∧ ∀ ξ : V, IsOrdinal ξ → P ξ → α ⊆ ξ := by
  obtain ⟨β,hβ,hP⟩ := hex
  obtain ⟨B,hB⟩ := hsep β hβ
  have hβB := (hB β).mpr ⟨mem_succ_self _,hP⟩
  obtain ⟨α,hα,hαB,hle⟩ := exists_least_ordinal_of_exists (fun ξ : V ↦ ξ ∈ B)
    ⟨“#0 ∈ &B”,fun _ ↦ Iff.rfl⟩ ⟨β,hβ,hβB⟩
  refine ⟨α,hα,((hB α).mp hαB).2,fun ξ hξ hx ↦ ?_⟩
  letI := hβ
  letI := hξ
  rcases IsOrdinal.subset_or_supset (α := β) (β := ξ) with h | h
  · exact subset_trans (hle β hβ hβB) h
  · exact hle ξ hξ ((hB ξ).mpr ⟨mem_succ_iff.mpr (IsOrdinal.subset_iff.mp h),hx⟩)

/-- Collection for classes definable in an expanded language. The two
schema operations below are for the expansion, not for all external predicates.
No definability of the new symbols in the reduct, nor any choice, is needed. -/
theorem collection_rank_bound_in_setExpansion [s : Structure L V] [Structure.Eq L V]
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (sepE : ∀ (P : V → Prop), (L-predicate[V] P) → ∀ A : V,
      ∃ B : V, ∀ x : V, x ∈ B ↔ x ∈ A ∧ P x)
    (repE : ∀ (Q : V → V → Prop), (L-relation[V] Q) → (∀ x, ∃! y, Q x y) →
      ∀ A : V, ∃ B : V, ∀ y : V, y ∈ B ↔ ∃ x ∈ A, Q x y)
    (R : V → V → Prop) (hR : L-relation[V] R) (A : V) :
    ∃ γ : V, IsOrdinal γ ∧ ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ cumulativeHierarchy γ, R x y := by
  letI := hR
  letI : L-function₁[V] rank := definable_in_setExpansion hred rank.definable
  letI : L-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  letI : L-relation[V] (fun a b : V ↦ a ⊆ b) := definable_in_setExpansion hred (by definability)
  let W (x α : V) := ∃ y : V, R x y ∧ rank y = α
  have hW : L-relation[V] W := by unfold W; definability
  let Q (x α : V) := IsOrdinal α ∧ ((W x α ∧ ∀ β : V, IsOrdinal β → W x β → α ⊆ β) ∨
    ((¬ ∃ y : V, R x y) ∧ α = (∅ : V)))
  have hQ : L-relation[V] Q := by unfold Q; definability
  have hleast (x : V) (hx : ∃ y : V, R x y) :=
    exists_least_ordinal_of_set_traces (W x) (fun β _ ↦ sepE (W x) (by definability) (succ β))
      (let ⟨y,hy⟩ := hx; ⟨rank y,rank_isOrdinal y,y,hy,rfl⟩)
  have hfun (x : V) : ∃! α : V, Q x α := by
    by_cases hx : ∃ y : V, R x y
    · obtain ⟨α,ho,hw,hl⟩ := hleast x hx
      refine ⟨α,⟨ho,.inl ⟨hw,hl⟩⟩,fun β hb ↦ ?_⟩
      rcases hb.2 with ⟨hbW,hbL⟩ | ⟨hn,_⟩
      · exact subset_antisymm (hbL α ho hw) (hl β hb.1 hbW)
      · exact (hn hx).elim
    · refine ⟨∅,⟨by infer_instance,.inr ⟨hx,rfl⟩⟩,fun β hb ↦ ?_⟩
      rcases hb.2 with ⟨⟨y,hy,_⟩,_⟩ | ⟨_,he⟩
      · exact (hx ⟨y,hy⟩).elim
      · exact he
  obtain ⟨S,hS⟩ := repE Q hQ hfun A
  have hOrd : IsOrdinal (⋃ˢ S) := IsOrdinal.sUnion (fun α ha ↦ by
    obtain ⟨x,_,h⟩ := (hS α).mp ha
    exact h.1)
  refine ⟨succ (⋃ˢ S),hOrd.succ,fun x hA hx ↦ ?_⟩
  obtain ⟨α,ho,hw,hl⟩ := hleast x hx
  have hmem := (hS α).mpr ⟨x,hA,ho,.inl ⟨hw,hl⟩⟩
  obtain ⟨y,hy,hr⟩ := hw
  refine ⟨y,?_,hy⟩
  rw [cumulativeHierarchy_succ hOrd,mem_power_iff,subset_cumulativeHierarchy_iff_rank_le hOrd,hr]
  exact subset_sUnion_of_mem hmem

end LO.FirstOrder.SetTheory
