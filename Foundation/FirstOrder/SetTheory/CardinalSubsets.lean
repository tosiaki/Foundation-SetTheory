module

public import Foundation.FirstOrder.SetTheory.CardinalChoice
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Subsets of prescribed cardinality

`subsetsOfCardinality X K` is the usual `[X]^K`: subsets equinumerous with
`K`. Using equinumerosity avoids the default branch of `card` in ZF. The
parameter may be any set, although the usual application takes a cardinal.

Graph coding gives one inequality whenever `K × X` injects into `X`.
For the other inequality, AC chooses one enumeration for each subset from a
single set of candidates. Hence `[X]^K ≋ X^K` for infinite `X` and `K ≤# X`.
The empty index is included without a separate case in this construction.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def subsetsOfCardinality (X K : V) : V := {A ∈ ℘ X ; A ≋ K}

def subsetsOfCardinality.dfn : Semisentence ℒₛₑₜ 3 := f“S X K.
  ∀ A, A ∈ S ↔ A ⊆ X ∧ !CardEQ.dfn A K”

instance subsetsOfCardinality.defined : ℒₛₑₜ-function₂[V] subsetsOfCardinality via subsetsOfCardinality.dfn :=
  ⟨fun v ↦ by
    simp [subsetsOfCardinality.dfn, subsetsOfCardinality]
    simp only [mem_ext_iff, mem_sep_iff, mem_power_iff]⟩
instance subsetsOfCardinality.definable : ℒₛₑₜ-function₂[V] subsetsOfCardinality :=
  subsetsOfCardinality.defined.to_definable

@[simp] lemma mem_subsetsOfCardinality {X K A : V} :
    A ∈ subsetsOfCardinality X K ↔ A ⊆ X ∧ A ≋ K := by simp [subsetsOfCardinality]

lemma subsetsOfCardinality_subset_power (X K : V) : subsetsOfCardinality X K ⊆ ℘ X := sep_subset

@[simp] lemma subsetsOfCardinality_empty (X : V) : subsetsOfCardinality X ∅ = {∅} := by
  ext A
  simp only [mem_subsetsOfCardinality, mem_singleton_iff]
  constructor
  · rintro ⟨_hAX, hA⟩
    rcases hA.le with ⟨f, hf, _hInj⟩
    apply subset_empty_iff_eq_empty.mp
    intro a ha
    rcases exists_of_mem_function hf a ha with ⟨y, hy, _hay⟩
    exact (not_mem_empty hy).elim
  · rintro rfl
    exact ⟨by simp, CardEQ.refl _⟩

/-- There is a subset of the prescribed size exactly when that size
injects into the ambient set. This equivalence is already choice-free. -/
lemma isNonempty_subsetsOfCardinality_iff {X K : V} :
    IsNonempty (subsetsOfCardinality X K) ↔ K ≤# X := by
  constructor
  · rintro ⟨A, hA⟩
    have h := mem_subsetsOfCardinality.mp hA
    exact h.2.ge.trans (cardLE_of_subset h.1)
  · rintro ⟨f, hf, hInj⟩
    refine ⟨range f, mem_subsetsOfCardinality.mpr ⟨range_subset_of_mem_function hf, ?_⟩⟩
    exact (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hInj, rfl⟩).symm

/-- The graph of a function is equinumerous with its domain, via
`x ↦ ⟨x, f(x)⟩`. No injectivity of the function itself is needed. -/
lemma graph_cardEQ_domain_of_mem_function {f K X : V} (hf : f ∈ X ^ K) : f ≋ K := by
  have hValues : ∀ x ∈ K, ⟨x, f ‘ x⟩ₖ ∈ f := by
    intro x hx
    rcases exists_of_mem_function hf x hx with ⟨y, _hy, hxy⟩
    simpa [value_eq_of_kpair_mem hf hxy] using hxy
  rcases graph_exists_mem_function_of_definableFunction K f (fun x ↦ ⟨x, f ‘ x⟩ₖ)
    (by definability) hValues with ⟨g, hg, hGraph⟩
  have hInj : Injective g := by
    intro x y p hxp hyp
    have hx := (mem_of_mem_functions hg hxp).1
    have hy := (mem_of_mem_functions hg hyp).1
    exact (kpair_inj (((hGraph x hx p).mp hxp).symm.trans ((hGraph y hy p).mp hyp))).1
  have hRange : range g = f := by
    apply subset_antisymm (range_subset_of_mem_function hg)
    intro p hp
    rcases mem_prod_iff.mp (subset_prod_of_mem_function hf p hp) with ⟨x, hx, y, _hy, rfl⟩
    exact mem_range_of_kpair_mem ((hGraph x hx ⟨x, y⟩ₖ).mpr (by
      rw [value_eq_of_kpair_mem hf hp]))
  exact (CardEQ.of_bijective ⟨hg, hInj, hRange⟩).symm

/-- Every function is already a subset of the domain-codomain product of
exactly the cardinality of its domain. -/
lemma function_subset_subsetsOfCardinality (X K : V) :
    X ^ K ⊆ subsetsOfCardinality (K ×ˢ X) K := by
  intro f hf
  exact mem_subsetsOfCardinality.mpr ⟨subset_prod_of_mem_function hf, graph_cardEQ_domain_of_mem_function hf⟩

/-- Restricting an injection to a subset gives a bijection with its image. -/
lemma image_cardEQ_of_injective {e X Y A : V} (he : e ∈ Y ^ X) (heInj : Injective e)
    (hA : A ⊆ X) : (e “ A) ≋ A := by
  let r := e ↾ A
  letI : IsFunction e := IsFunction.of_mem he
  letI : IsFunction r := IsFunction.restrict e A
  have hDom : domain r = A := by
    rw [domain_restrict_eq, domain_eq_of_mem_function he]
    exact inter_eq_right_of_subset hA
  have hRange : range r = e “ A := by
    ext y
    simp only [mem_range_iff, r, kpair_mem_restrict_iff, mem_image_iff]
    constructor
    · rintro ⟨x, hxy, hx⟩
      exact ⟨x, hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hxy, hx⟩
  have hr : r ∈ (e “ A) ^ A := by simpa [hDom, hRange] using IsFunction.mem_function r
  have hInj : Injective r := fun x y z hx hy ↦
    heInj x y z (restrict_subset e A _ hx) (restrict_subset e A _ hy)
  exact (CardEQ.of_bijective ⟨hr, hInj, hRange⟩).symm

/-- Direct image embeds the families of subsets of the same prescribed
cardinality along any injection of their ambient sets. -/
lemma CardLE.sizedSubsets {X Y : V} (hXY : X ≤# Y) (K : V) :
    subsetsOfCardinality X K ≤# subsetsOfCardinality Y K := by
  rcases hXY with ⟨e, he, heInj⟩
  have hValues : ∀ A ∈ subsetsOfCardinality X K, (e “ A) ∈ subsetsOfCardinality Y K := by
    intro A hA
    have hAS := mem_subsetsOfCardinality.mp hA
    exact mem_subsetsOfCardinality.mpr ⟨image_subset_of_mem_function he,
      (image_cardEQ_of_injective he heInj hAS.1).trans hAS.2⟩
  rcases graph_exists_mem_function_of_definableFunction (subsetsOfCardinality X K)
    (subsetsOfCardinality Y K) (fun A ↦ e “ A) (by definability) hValues with ⟨F, hF, hGraph⟩
  refine ⟨F, hF, ?_⟩
  intro A B C hAC hBC
  have hA := (mem_of_mem_functions hF hAC).1
  have hB := (mem_of_mem_functions hF hBC).1
  have hEq : (e “ A) = (e “ B) := ((hGraph A hA C).mp hAC).symm.trans ((hGraph B hB C).mp hBC)
  have hSub : ∀ S T : V, S ⊆ X → (e “ S) = (e “ T) → S ⊆ T := by
    intro S T hSX hST x hx
    rcases exists_of_mem_function he x (hSX x hx) with ⟨y, _hy, hxy⟩
    have hyT : y ∈ (e “ T) := hST ▸ mem_image_iff.mpr ⟨x, hx, hxy⟩
    rcases mem_image_iff.mp hyT with ⟨z, hz, hzy⟩
    exact (heInj x z y hxy hzy).symm ▸ hz
  exact subset_antisymm (hSub A B (mem_subsetsOfCardinality.mp hA).1 hEq)
    (hSub B A (mem_subsetsOfCardinality.mp hB).1 hEq.symm)

/-- This graph-coding direction needs no choice. The precise requirement is
only that the domain-codomain product inject into the ambient set. -/
lemma function_cardLE_subsetsOfCardinality {X K : V} (hProd : K ×ˢ X ≤# X) :
    X ^ K ≤# subsetsOfCardinality X K :=
  (cardLE_of_subset (function_subset_subsetsOfCardinality X K)).trans (hProd.sizedSubsets K)

/-- All enumerations of one subset, bounded by the same function space. -/
noncomputable def subsetEnumerations (X K A : V) : V := {f ∈ X ^ K ; Bijective f K A}

def subsetEnumerations.dfn : Semisentence ℒₛₑₜ 4 := f“E X K A.
  ∀ f, f ∈ E ↔ f ∈ !function.dfn X K ∧ !Bijective.dfn f K A”

instance subsetEnumerations.defined : ℒₛₑₜ-function₃[V] subsetEnumerations via subsetEnumerations.dfn :=
  ⟨fun v ↦ by
    simp [subsetEnumerations.dfn, subsetEnumerations]; simp only [mem_ext_iff, mem_sep_iff]⟩
instance subsetEnumerations.definable : ℒₛₑₜ-function₃[V] subsetEnumerations :=
  subsetEnumerations.defined.to_definable

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

/-- Choose one bijection for each subset from a single set of functions.
Different subsets have different chosen functions because their ranges differ. -/
lemma HasChoice.subsetsOfCardinality_cardLE_function (hAC : HasChoice V) (X K : V) :
    subsetsOfCardinality X K ≤# X ^ K := by
  rcases hAC.exists_power_choiceFunction (X ^ K) with ⟨c, _hcFun, hc⟩
  have hChosen : ∀ A ∈ subsetsOfCardinality X K,
      c ‘ (subsetEnumerations X K A) ∈ X ^ K ∧ Bijective (c ‘ (subsetEnumerations X K A)) K A := by
    intro A hA
    have hAS := mem_subsetsOfCardinality.mp hA
    have hNe : IsNonempty (subsetEnumerations X K A) := by
      rcases hAS.2.symm.exists_bijective with ⟨f, hf⟩
      exact ⟨f, mem_sep_iff.mpr ⟨mem_function_of_mem_function_of_subset hf.1 hAS.1, hf⟩⟩
    exact mem_sep_iff.mp (hc _ sep_subset hNe)
  rcases graph_exists_mem_function_of_definableFunction (subsetsOfCardinality X K) (X ^ K)
    (fun A ↦ c ‘ (subsetEnumerations X K A)) (by definability) (fun A hA ↦ (hChosen A hA).1) with
    ⟨F, hF, hGraph⟩
  refine ⟨F, hF, ?_⟩
  intro A B f hAf hBf
  have hA := (mem_of_mem_functions hF hAf).1
  have hB := (mem_of_mem_functions hF hBf).1
  have hEq := ((hGraph A hA f).mp hAf).symm.trans ((hGraph B hB f).mp hBf)
  exact (hChosen A hA).2.range_eq.symm.trans ((congrArg range hEq).trans (hChosen B hB).2.range_eq)

theorem HasChoice.subsetsOfCardinality_cardEQ_function_of_prod (hAC : HasChoice V)
    {X K : V} (hProd : K ×ˢ X ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  ⟨hAC.subsetsOfCardinality_cardLE_function X K, function_cardLE_subsetsOfCardinality hProd⟩

/-- The square of any infinite set is equinumerous with that set under AC. -/
lemma HasChoice.prod_self_cardEQ_of_infinite (hAC : HasChoice V) {X : V} (hInf : ¬ IsFinite X) :
    (X ×ˢ X) ≋ X := by
  have hCard := hAC.card_spec X
  letI : IsOrdinal (card X) := hCard.1.1
  have hω : (ω : V) ⊆ card X := by
    rcases IsOrdinal.mem_trichotomy (α := card X) (β := (ω : V)) with hFin | hEq | hPos
    · exact (hInf ⟨card X, hFin, hCard.2.symm⟩).elim
    · rw [hEq]
    · exact hCard.1.1.transitive _ hPos
  exact (hCard.2.symm.prod hCard.2.symm).trans
    ((prod_cardEQ_self_of_isCardinal_of_ω_subset hCard.1 hω).trans hCard.2)

/-- For an infinite ambient set and an index of size at most that set,
`[X]^K` and `X^K` are equinumerous under AC. This includes `K = 0`.
No cardinality of a power set is assumed to be available in the proof. -/
theorem HasChoice.subsetsOfCardinality_cardEQ_function (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hKX : K ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  hAC.subsetsOfCardinality_cardEQ_function_of_prod
    ((hKX.prod (CardLE.refl X)).trans (hAC.prod_self_cardEQ_of_infinite hInf).le)

/-- An infinite index already forces the ambient set to be infinite. -/
theorem HasChoice.subsetsOfCardinality_cardEQ_function_of_infinite_index (hAC : HasChoice V)
    {X K : V} (hωK : (ω : V) ⊆ K) (hKX : K ≤# X) :
    subsetsOfCardinality X K ≋ X ^ K :=
  hAC.subsetsOfCardinality_cardEQ_function
    (fun hFinite ↦ hFinite.not_cardLE_of_omega_subset hωK hKX) hKX

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem subsetsOfCardinality_cardEQ_function_of_choice {X K : V}
    (hInf : ¬ IsFinite X) (hKX : K ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  (models_AC_iff.mp inferInstance).subsetsOfCardinality_cardEQ_function hInf hKX

theorem subsetsOfCardinality_cardEQ_function_of_infinite_index {X K : V}
    (hωK : (ω : V) ⊆ K) (hKX : K ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  (models_AC_iff.mp inferInstance).subsetsOfCardinality_cardEQ_function_of_infinite_index hωK hKX

end ZFC
end ZF
end LO.FirstOrder.SetTheory
