module

public import Foundation.FirstOrder.SetTheory.ConstructibleTarskiFragmentComparison
public import Foundation.FirstOrder.SetTheory.InternalSetPartialTruthStep
public import Foundation.FirstOrder.SetTheory.ConstructibleNativeBoundedSchemas

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
local notation "L[" E "]" => Language.setWithRelations E
variable [s : Structure L[E] V] [Structure.Eq L[E] V] [Structure.Mem L[E] V]
    [V ⊧ₘ* (expandedSetZFAxioms E).toTheory] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Only tuples of constructible values are tested. There is no requirement
that the fixed free environment itself be constructible. -/
def ConstructibleFragmentLaws (R : V → V → Prop) (D ε : V) : Prop :=
  ∀ δ, IsLimitOrdinal δ → ∀ n v, IsInternalAssignment (constructibleHierarchy δ) n v →
    NativeFragmentClausesAt IsConstructible R D (ω : V) ε n v

private theorem stage_cover_and_compare
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    {ε : V} (hLaw : ConstructibleFragmentLaws R D ε) (B : V) (hB : ∀ x ∈ B, IsConstructible x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ B ⊆ constructibleHierarchy δ ∧
      ∀ n p v, p ∈ D → IsInternalSetFormula (ω : V) n p →
        IsInternalAssignment (constructibleHierarchy δ) n v →
        (R v p ↔ InternalSetEval (constructibleHierarchy δ) (ω : V) ε v p) := by
  obtain ⟨β,hβ,hBβ⟩ := exists_constructibleHierarchy_stage_of_subset hB
  obtain ⟨δ,hδ,hβδ,h⟩ := expandedSetZF_constructible_fragment_comparison hred R hR D hD ω ε hβ
  exact ⟨δ,hδ,subset_trans hBβ (constructibleHierarchy_mono hβ hδ.1 (hδ.1.transitive _ hβδ)),h (hLaw δ hδ)⟩

theorem expandedSetZF_fragment_separation
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    {X ε p : V} (hLaws : ConstructibleFragmentLaws R D ε) (hX : IsConstructible X)
    (hε : ε ∈ range ε ^ (ω : V)) (hεL : ∀ z ∈ range ε, IsConstructible z)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hDp : p ∈ D) :
    ∃ Y : V, IsConstructible Y ∧ ∀ z : V, z ∈ Y ↔ z ∈ X ∧ R (quoteNativeTuple ![z]) p := by
  have hB (z : V) (hz : z ∈ insert X (range ε)) : IsConstructible z := by
    rcases mem_insert.mp hz with rfl | hr
    · exact hX
    · exact hεL z hr
  obtain ⟨δ,hδ,hBδ,hAgree⟩ := stage_cover_and_compare hred R hR D hD hLaws _ hB
  let A := constructibleHierarchy δ
  have hXA := hBδ X (mem_insert.mpr (.inl rfl))
  have hεA := mem_function_of_mem_function_of_subset hε (fun z hz ↦ hBδ z (mem_insert.mpr (.inr hz)))
  obtain ⟨Y,hY,hSpec⟩ := exists_constructibleHierarchy_succ_native_separation hδ.1 hXA hp hεA
  refine ⟨Y,isConstructible_of_mem_constructibleHierarchy hδ.1.succ hY,fun z ↦ ?_⟩
  rw [hSpec]
  apply and_congr_right
  intro hz
  have hs : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A :=
    Fin.forall_fin_succ.mpr ⟨(constructibleHierarchy_isTransitive hδ.1).transitive X hXA z hz,fun i ↦ i.elim0⟩
  exact ((hAgree _ p _ hDp hp (quoteNativeTuple_valid _ hs)).trans
    (by rw [quoteNativeTuple_eq_quoteInternalAssignment _ hs])).symm

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem native_pair_tuple_definable :
    ℒₛₑₜ-function₂[V] (fun x y : V ↦ quoteNativeTuple ![x,y]) := by
  have h : (fun x y : V ↦ quoteNativeTuple ![x,y]) =
      (fun x y : V ↦ doubleton ⟨(0 : V),x⟩ₖ ⟨(1 : V),y⟩ₖ) := by
    funext x y
    apply mem_ext
    intro z
    simp [mem_quoteNativeTuple,Fin.exists_fin_succ]
  rw [h]
  definability

theorem expandedSetZF_fragment_range
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    {X ε p : V} (hLaws : ConstructibleFragmentLaws R D ε) (hX : IsConstructible X)
    (hε : ε ∈ range ε ^ (ω : V)) (hεL : ∀ z ∈ range ε, IsConstructible z)
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hDp : p ∈ D)
    (hUnique : ∀ x ∈ X, ∀ y z : V, IsConstructible y → IsConstructible z →
      R (quoteNativeTuple ![x,y]) p → R (quoteNativeTuple ![x,z]) p → y = z) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V, y ∈ Y ↔ IsConstructible y ∧
      ∃ x ∈ X, R (quoteNativeTuple ![x,y]) p := by
  let Q (x y : V) := R (quoteNativeTuple ![x,y]) p
  have hQ : L[E]-relation[V] Q := by
    letI := hR
    have ht : L[E]-function₂[V] (fun x y : V ↦ quoteNativeTuple ![x,y]) :=
      definable_in_setExpansion hred native_pair_tuple_definable
    exact Language.DefinableRel.comp (P := R) ht (.const p)
  obtain ⟨γ,hγ,hOut⟩ := expandedSetZF_constructible_witness_stage hred Q hQ X
  let B := insert (constructibleHierarchy γ) (insert X (range ε))
  have hB (z : V) (hz : z ∈ B) : IsConstructible z := by
    rcases mem_insert.mp hz with rfl | hr
    · exact isConstructible_constructibleHierarchy hγ
    rcases mem_insert.mp hr with rfl | hr
    · exact hX
    · exact hεL z hr
  obtain ⟨δ,hδ,hBδ,hAgree⟩ := stage_cover_and_compare hred R hR D hD hLaws B hB
  let A := constructibleHierarchy δ
  have ht := constructibleHierarchy_isTransitive hδ.1
  have hγA := hBδ _ (mem_insert.mpr (.inl rfl))
  have hXA := hBδ X (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))
  have hεA := mem_function_of_mem_function_of_subset hε (fun z hz ↦ hBδ z (mem_insert.mpr (.inr (mem_insert.mpr (.inr hz)))))
  obtain ⟨Y,hY,hSpec⟩ := exists_constructibleHierarchy_succ_native_range hδ.1 hXA hp hεA
  have heq {x y : V} (hx : x ∈ X) (hy : y ∈ A) :
      R (quoteNativeTuple ![x,y]) p ↔ InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,y]) p := by
    have hs : ∀ i : Fin 2, (![x,y] : Fin 2 → V) i ∈ A :=
      Fin.forall_fin_succ.mpr ⟨ht.transitive X hXA x hx,Fin.forall_fin_succ.mpr ⟨hy,fun i ↦ i.elim0⟩⟩
    exact (hAgree _ p _ hDp hp (quoteNativeTuple_valid _ hs)).trans (by rw [quoteNativeTuple_eq_quoteInternalAssignment _ hs])
  refine ⟨Y,isConstructible_of_mem_constructibleHierarchy hδ.1.succ hY,fun y ↦ ?_⟩
  rw [hSpec]
  constructor
  · rintro ⟨hy,x,hx,he⟩
    exact ⟨isConstructible_of_mem_constructibleHierarchy hδ.1 hy,x,hx,(heq hx hy).mpr he⟩
  · rintro ⟨hy,x,hx,he⟩
    obtain ⟨z,hzγ,hz⟩ := hOut x hx ⟨y,hy,he⟩
    obtain rfl := hUnique x hx z y (isConstructible_of_mem_constructibleHierarchy hγ hzγ) hy hz he
    have hyA := ht.transitive _ hγA z hzγ
    exact ⟨hyA,x,hx,(heq hx hyA).mp he⟩

theorem NativePartialTruthCoherent.constructibleFragmentLaws {ε κ : V} {R : V → V → Prop}
    (h : NativePartialTruthCoherent IsConstructible ε R κ) (hκ : IsOrdinal κ) :
    ConstructibleFragmentLaws R (cumulativeHierarchy κ) ε := fun _ _ n v _ ↦ h.clauses hκ _ n v

end LO.FirstOrder.SetTheory
