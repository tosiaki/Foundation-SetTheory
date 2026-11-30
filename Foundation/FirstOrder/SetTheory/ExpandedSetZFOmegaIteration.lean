module

public import Foundation.FirstOrder.SetTheory.ExpandedSetZFDefinableSchemas
public import Foundation.FirstOrder.SetTheory.SetExpansionCollection
public import Foundation.FirstOrder.SetTheory.OmegaClassIteration
public import Foundation.FirstOrder.SetTheory.FunctionSuccessorExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
variable [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "L" => Language.setWithRelations E

section
variable [s : Structure (Language.setWithRelations E) V] [V ⊧ₘ* (expandedSetZFAxioms E).toTheory]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Ordinary induction on the internal naturals for any expansion-definable
property. Separation produces an inductive set inside ω. -/
theorem expandedSetZF_natural_induction
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (P : V → Prop) (hP : (Language.setWithRelations E).DefinablePred P) (h0 : P 0)
    (hs : ∀ n ∈ (ω : V), P n → P (succ n)) : ∀ n ∈ (ω : V), P n := by
  obtain ⟨D,hD⟩ := expandedSetZF_separation_definable hred (ω : V) P hP
  have hI : IsInductive D :=
    ⟨(hD 0).mpr ⟨zero_mem_ω,h0⟩,fun n hn ↦
      (hD _).mpr ⟨ω_succ_closed ((hD n).mp hn).1,hs n ((hD n).mp hn).1 ((hD n).mp hn).2⟩⟩
  exact fun n hn ↦ ((hD n).mp (hI.ω_subset n hn)).2

end

private def FiniteHistory (F : V → V) (a n h : V) : Prop :=
  h ∈ range h ^ succ n ∧ h ‘ (0 : V) = a ∧ ∀ i ∈ n, h ‘ (succ i) = F (h ‘ i)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem zeroHistory (F : V → V) (a : V) : ∃ h, FiniteHistory F a 0 h := by
  let h := functionAppend (∅ : V) (0 : V) a
  have he : (∅ : V) ∈ ({a} : V) ^ (0 : V) := by simp [mem_function_iff,zero_def]
  have ha : a ∈ ({a} : V) := by simp
  exact ⟨h,mem_function_range_of_mem_function (functionAppend_mem_function he ha),
    functionAppend_value_last he ha,fun _ hi ↦ (not_mem_empty hi).elim⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem extendHistory {F : V → V} {a n h : V} (hn : n ∈ (ω : V)) (hh : FiniteHistory F a n h) :
    ∃ g, FiniteHistory F a (succ n) g ∧ g ‘ (succ n) = F (h ‘ n) := by
  let y := F (h ‘ n)
  let W := insert y (range h)
  have hy : y ∈ W := mem_insert.mpr (.inl rfl)
  have hf : h ∈ W ^ succ n := mem_function_of_mem_function_of_subset hh.1 (fun _ hx ↦ mem_insert.mpr (.inr hx))
  let g := functionAppend h (succ n) y
  have hlast : g ‘ (succ n) = y := functionAppend_value_last hf hy
  have hold {i : V} (hi : i ∈ succ n) : g ‘ i = h ‘ i := functionAppend_value_old hf hy hi
  letI := IsOrdinal.nat hn
  have hz : (0 : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  refine ⟨g,⟨mem_function_range_of_mem_function (functionAppend_mem_function hf hy),
    (hold hz).trans hh.2.1,?_⟩,hlast⟩
  intro i hi
  rcases mem_succ_iff.mp hi with rfl | hi
  · exact hlast.trans (congrArg F (hold (mem_succ_self _)).symm)
  · letI := (inferInstanceAs (IsOrdinal n)).of_mem hi
    have hsi : succ i ∈ succ n := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))
    rw [hold hsi,hold (mem_succ_iff.mpr (.inr hi)),hh.2.2 _ hi]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Comparison uses pure induction on two already existing set graphs;
the operation does not need to be definable in the reduct. -/
private theorem agreeHistory {F : V → V} {a n h g : V} (hn : n ∈ (ω : V))
    (hh : FiniteHistory F a n h) (hg : FiniteHistory F a n g) : h ‘ n = g ‘ n := by
  have hOrd := IsOrdinal.nat hn
  have H : ∀ i ∈ (ω : V), i ∈ succ n → h ‘ i = g ‘ i := by
    apply naturalNumber_induction (P := fun i ↦ i ∈ succ n → h ‘ i = g ‘ i) (by definability)
    · exact fun _ ↦ hh.2.1.trans hg.2.1.symm
    · intro i _ ih hs
      have hin : i ∈ n := by
        rcases mem_succ_iff.mp hs with h | h
        · exact h ▸ mem_succ_self i
        · exact hOrd.transitive _ h i (mem_succ_self i)
      rw [hh.2.2 _ hin,hg.2.2 _ hin,ih (mem_succ_iff.mpr (.inr hin))]
  exact H n hn (mem_succ_self n)

section
variable [s : Structure (Language.setWithRelations E) V] [V ⊧ₘ* (expandedSetZFAxioms E).toTheory]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Native ω-iteration of any total expansion-definable operation. Its
graph is a set in the reduct even when the operation is not reduct-definable. -/
theorem expandedSetZF_exists_omega_iteration
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (F : V → V) (hF : L-function₁[V] F) (a : V) : ∃ f, IsOmegaClassIteration F a f := by
  letI : Structure.Eq L V := setExpansion_standardEq hred
  letI : Structure.Mem L V := setExpansion_standardMem hred
  letI := hF
  letI : L-function₁[V] range := definable_in_setExpansion hred range.definable
  letI : L-function₂[V] (· ^ ·) := definable_in_setExpansion hred function.definable
  letI : L-function₁[V] succ := definable_in_setExpansion hred succ.definable
  letI : L-function₂[V] value := definable_in_setExpansion hred value.definable
  letI : L-function₂[V] kpair := definable_in_setExpansion hred kpair.definable
  letI : L-relation[V] (FiniteHistory F a) := by unfold FiniteHistory; definability
  have hExists : ∀ n ∈ (ω : V), ∃ h, FiniteHistory F a n h := by
    refine expandedSetZF_natural_induction hred (fun n ↦ ∃ h, FiniteHistory F a n h)
      (by definability) (zeroHistory F a) ?_
    rintro n hn ⟨h,hh⟩
    obtain ⟨g,hg,_⟩ := extendHistory hn hh
    exact ⟨g,hg⟩
  let R (n q : V) := ∃ h, FiniteHistory F a n h ∧ q = ⟨n,h ‘ n⟩ₖ
  have hR : L-relation[V] R := by unfold R; definability
  have hu (n : V) (hn : n ∈ (ω : V)) : ∃! q, R n q := by
    obtain ⟨h,hh⟩ := hExists n hn
    refine ⟨_,⟨h,hh,rfl⟩,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    rw [agreeHistory hn hg hh]
  obtain ⟨f,hf⟩ := expandedSetZF_replacement_definable hred (ω : V) R hR hu
  have pair_iff (n y : V) (hn : n ∈ (ω : V)) :
      ⟨n,y⟩ₖ ∈ f ↔ ∃ h, FiniteHistory F a n h ∧ y = h ‘ n := by
    constructor
    · intro hmem
      obtain ⟨m,_,h,hh,he⟩ := (hf _).mp hmem
      obtain ⟨rfl,hy⟩ := kpair_inj he
      exact ⟨h,hh,hy⟩
    · rintro ⟨h,hh,rfl⟩
      exact (hf _).mpr ⟨n,hn,h,hh,rfl⟩
  have hfFn : f ∈ range f ^ (ω : V) := by
    apply mem_function.intro
    · intro q hq
      obtain ⟨n,hn,h,_,rfl⟩ := (hf q).mp hq
      exact kpair_mem_iff.mpr ⟨hn,mem_range_of_kpair_mem hq⟩
    · intro n hn
      obtain ⟨h,hh⟩ := hExists n hn
      refine ⟨_,(pair_iff n _ hn).mpr ⟨h,hh,rfl⟩,?_⟩
      intro y hy
      obtain ⟨g,hg,rfl⟩ := (pair_iff n y hn).mp hy
      exact agreeHistory hn hg hh
  have val {n h : V} (hn : n ∈ (ω : V)) (hh : FiniteHistory F a n h) : f ‘ n = h ‘ n :=
    value_eq_of_kpair_mem hfFn ((pair_iff n _ hn).mpr ⟨h,hh,rfl⟩)
  obtain ⟨h0,hz⟩ := zeroHistory F a
  refine ⟨f,IsFunction.of_mem hfFn,domain_eq_of_mem_function hfFn,(val zero_mem_ω hz).trans hz.2.1,?_⟩
  intro n hn
  obtain ⟨h,hh⟩ := hExists n hn
  obtain ⟨g,hg,hgn⟩ := extendHistory hn hh
  rw [val (ω_succ_closed hn) hg,val hn hh,hgn]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- An arbitrarily late limit closed along the successive bounds. After
obtaining its iteration graph, all remaining induction is pure set theory. -/
theorem expandedSetZF_exists_limit_of_ordinal_step
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (g : V → V) (hg : L-function₁[V] g)
    (hStep : ∀ α, IsOrdinal α → IsOrdinal (g α) ∧ α ∈ g α) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ α ∈ δ, ∃ ξ ∈ δ, α ⊆ ξ ∧ g ξ ∈ δ := by
  obtain ⟨f,hf,hDom,hZero,hNext⟩ := expandedSetZF_exists_omega_iteration hred g hg β
  letI := hf
  have hff : f ∈ (range f) ^ (ω : V) := by
    rw [← hDom]
    exact IsFunction.mem_function f
  have hOrd : ∀ n ∈ (ω : V), IsOrdinal (f ‘ n) := by
    apply naturalNumber_induction (P := fun n ↦ IsOrdinal (f ‘ n)) (by definability)
    · exact hZero.symm ▸ hβ
    · intro n hn ih
      rw [hNext n hn]
      exact (hStep _ ih).1
  have hInc n (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) := by
    rw [hNext n hn]
    exact (hStep _ (hOrd n hn)).2
  let δ := ⋃ˢ range f
  have hRangeOrd : ∀ ξ ∈ range f, IsOrdinal ξ := by
    intro ξ hξ
    obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
    have hn := (mem_of_mem_functions hff hnξ).1
    exact (value_eq_of_kpair_mem hff hnξ) ▸ hOrd n hn
  have hδOrd : IsOrdinal δ := IsOrdinal.sUnion hRangeOrd
  have hMem n (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hff (ω_succ_closed hn), hInc n hn⟩
  have hδLim : IsLimitOrdinal δ := by
    refine ⟨hδOrd, ?_, ?_⟩
    · intro hδ
      have hz := hMem 0 zero_mem_ω
      rw [hδ] at hz
      exact not_mem_empty (by simpa only [zero_def] using hz)
    · rintro ⟨γ, he⟩
      have hγ : γ ∈ δ := he.symm ▸ mem_succ_self γ
      obtain ⟨ξ, hξ, hγξ⟩ := mem_sUnion_iff.mp hγ
      obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
      have hn := (mem_of_mem_functions hff hnξ).1
      have hξδ : ξ ∈ δ := (value_eq_of_kpair_mem hff hnξ) ▸ hMem n hn
      have hγOrd := hδOrd.of_mem hγ
      rw [he] at hξδ
      rcases mem_succ_iff.mp hξδ with hEq | hξγ
      · exact mem_irrefl γ (hEq ▸ hγξ)
      · exact mem_irrefl γ (hγOrd.transitive ξ hξγ γ hγξ)
  refine ⟨δ, hδLim, hZero ▸ hMem 0 zero_mem_ω, ?_⟩
  intro α hα
  obtain ⟨ξ, hξ, hαξ⟩ := mem_sUnion_iff.mp hα
  obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
  have hn := (mem_of_mem_functions hff hnξ).1
  have hEq := value_eq_of_kpair_mem hff hnξ
  refine ⟨ξ, hEq ▸ hMem n hn, (hRangeOrd ξ hξ).transitive α hαξ, ?_⟩
  rw [← hEq, ← hNext n hn]
  exact hMem (succ n) (ω_succ_closed hn)

end
end LO.FirstOrder.SetTheory
