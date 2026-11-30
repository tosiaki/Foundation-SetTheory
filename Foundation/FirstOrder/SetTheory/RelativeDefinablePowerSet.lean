module

public import Foundation.FirstOrder.SetTheory.SetLanguageWithPred
public import Foundation.FirstOrder.SetTheory.InternalGodelHullCharacterization
public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The relative definable power set `Def_A(M)`, defined as the collection of subsets
of `M` that are definable over the transitive adjunction `M ∪ {A ∩ M}`.
For transitive `M`, this coincides exactly with the subsets of `M` definable over
`(M, ∈, A ∩ M)` in the expanded language `ℒₛₑₜP` and with `godelClosure (M ∪ {M, A ∩ M}) ∩ ℘ M`. -/
noncomputable def relativeDefinablePowerSet (A M : V) : V :=
  { B ∈ definablePowerSet (M ∪ ({A ∩ M} : V)) ; B ⊆ M }

instance relativeDefinablePowerSet.definable :
    ℒₛₑₜ-function₂[V] (relativeDefinablePowerSet (V := V)) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D A M : V ↦ ∀ B : V,
      B ∈ D ↔ B ∈ definablePowerSet (M ∪ ({A ∩ M} : V)) ∧ B ⊆ M) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = relativeDefinablePowerSet (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, relativeDefinablePowerSet, mem_sep_iff]

@[simp] theorem mem_relativeDefinablePowerSet {A M B : V} :
    B ∈ relativeDefinablePowerSet A M ↔
      B ∈ definablePowerSet (M ∪ ({A ∩ M} : V)) ∧ B ⊆ M :=
  mem_sep_iff

theorem relativeDefinablePowerSet_subset_power (A M : V) :
    relativeDefinablePowerSet A M ⊆ ℘ M := fun _ hB ↦
  mem_power_iff.mpr (mem_relativeDefinablePowerSet.mp hB).2

/-- `Def_A(M)` depends on the predicate set `A` only through its trace `A ∩ M`. -/
theorem relativeDefinablePowerSet_congr {A A' M : V} (h : A ∩ M = A' ∩ M) :
    relativeDefinablePowerSet A M = relativeDefinablePowerSet A' M := by
  simp only [relativeDefinablePowerSet, h]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Adjoining `A ∩ M` to a transitive set `M` yields a transitive set `M ∪ {A ∩ M}`. -/
theorem adjoinInter_isTransitive {A M : V} (hM : IsTransitive M) :
    IsTransitive (M ∪ ({A ∩ M} : V)) := by
  refine ⟨?_⟩
  intro x hx y hy
  rcases mem_union_iff.mp hx with hxM | hxS
  · exact mem_union_iff.mpr (Or.inl (hM.transitive x hxM y hy))
  · rw [mem_singleton_iff.mp hxS] at hy
    exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mp hy).2)

/-- The Gödel closure of `(M ∪ {A ∩ M}) ∪ {M ∪ {A ∩ M}}` coincides with the Gödel
closure of `M ∪ {M, A ∩ M}`. -/
theorem godelClosure_adjoinInter_eq (A M : V) :
    godelClosure ((M ∪ ({A ∩ M} : V)) ∪ ({M ∪ ({A ∩ M} : V)} : V)) =
      godelClosure (M ∪ doubleton M (A ∩ M)) := by
  let N := M ∪ ({A ∩ M} : V)
  let S₁ := N ∪ ({N} : V)
  let S₂ := M ∪ doubleton M (A ∩ M)
  apply subset_antisymm
  · apply godelClosure_minimal _ (godelClosure_closed S₂)
    have hM_mem : M ∈ godelClosure S₂ :=
      subset_godelClosure S₂ M (mem_union_iff.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inl rfl))))
    have hI_mem : A ∩ M ∈ godelClosure S₂ :=
      subset_godelClosure S₂ (A ∩ M)
        (mem_union_iff.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inr rfl))))
    have hSing : ({A ∩ M} : V) ∈ godelClosure S₂ := by
      have hEq : ({A ∩ M} : V) = doubleton (A ∩ M) (A ∩ M) := by
        apply mem_ext; intro x; simp [mem_doubleton_iff]
      rw [hEq]
      exact (godelClosure_closed S₂).doubleton hI_mem hI_mem
    have hN_mem : N ∈ godelClosure S₂ := by
      have hEq : N = ⋃ˢ doubleton M ({A ∩ M} : V) := by
        apply mem_ext; intro x
        simp only [N, mem_union_iff, mem_sUnion_iff, mem_doubleton_iff]
        constructor
        · rintro (hx | hx)
          · exact ⟨M, Or.inl rfl, hx⟩
          · exact ⟨{A ∩ M}, Or.inr rfl, hx⟩
        · rintro ⟨y, rfl | rfl, hx⟩
          · exact Or.inl hx
          · exact Or.inr hx
      rw [hEq]
      exact (godelClosure_closed S₂).sUnion ((godelClosure_closed S₂).doubleton hM_mem hSing)
    intro x hx
    rcases mem_union_iff.mp hx with hxN | hxEq
    · rcases mem_union_iff.mp hxN with hxM | hxI
      · exact subset_godelClosure S₂ x (mem_union_iff.mpr (Or.inl hxM))
      · exact (mem_singleton_iff.mp hxI) ▸ hI_mem
    · exact (mem_singleton_iff.mp hxEq) ▸ hN_mem
  · apply godelClosure_minimal _ (godelClosure_closed S₁)
    have hN_mem : N ∈ godelClosure S₁ :=
      subset_godelClosure S₁ N (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
    have hI_mem : A ∩ M ∈ godelClosure S₁ :=
      subset_godelClosure S₁ (A ∩ M)
        (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))))
    have hM_mem : M ∈ godelClosure S₁ := by
      by_cases hIM : A ∩ M ∈ M
      · have hEq : M = N := by
          apply mem_ext; intro x
          simp only [N, mem_union_iff, mem_singleton_iff]
          exact ⟨Or.inl, fun h ↦ h.elim id (fun hx ↦ hx ▸ hIM)⟩
        exact hEq ▸ hN_mem
      · have hSing : ({A ∩ M} : V) ∈ godelClosure S₁ := by
          have hEq : ({A ∩ M} : V) = doubleton (A ∩ M) (A ∩ M) := by
            apply mem_ext; intro x; simp [mem_doubleton_iff]
          rw [hEq]
          exact (godelClosure_closed S₁).doubleton hI_mem hI_mem
        have hEq : M = N \ ({A ∩ M} : V) := by
          apply mem_ext; intro x
          simp only [N, mem_sdiff_iff, mem_union_iff, mem_singleton_iff]
          exact ⟨fun hx ↦ ⟨Or.inl hx, fun hEq ↦ hIM (hEq ▸ hx)⟩,
            fun ⟨h, hne⟩ ↦ h.elim id (fun hEq ↦ False.elim (hne hEq))⟩
        rw [hEq]
        exact (godelClosure_closed S₁).diff hN_mem hSing
    intro x hx
    rcases mem_union_iff.mp hx with hxM | hxD
    · exact subset_godelClosure S₁ x (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inl hxM))))
    · rcases mem_doubleton_iff.mp hxD with rfl | rfl
      · exact hM_mem
      · exact hI_mem

/-- Gödel-closure characterization of `Def_A(M)` for transitive `M`. -/
theorem mem_relativeDefinablePowerSet_iff_godelClosure {A M B : V} (hM : IsTransitive M) :
    B ∈ relativeDefinablePowerSet A M ↔
      B ∈ godelClosure (M ∪ doubleton M (A ∩ M)) ∧ B ⊆ M := by
  have hN := adjoinInter_isTransitive (A := A) hM
  rw [mem_relativeDefinablePowerSet, mem_definablePowerSet_iff_godelClosure hN,
    godelClosure_adjoinInter_eq]
  constructor
  · rintro ⟨⟨hB, _⟩, hBM⟩; exact ⟨hB, hBM⟩
  · rintro ⟨hB, hBM⟩
    exact ⟨⟨hB, fun x hx ↦ mem_union_iff.mpr (Or.inl (hBM x hx))⟩, hBM⟩

/-- Every pure-`ℒₛₑₜ` definable subset of a transitive set `M` lies in `Def_A(M)`. -/
theorem definablePowerSet_subset_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    definablePowerSet M ⊆ relativeDefinablePowerSet A M := by
  intro B hB
  obtain ⟨hBG, hBM⟩ := (mem_definablePowerSet_iff_godelClosure hM).mp hB
  apply (mem_relativeDefinablePowerSet_iff_godelClosure hM).mpr
  refine ⟨godelClosure_mono ?_ B hBG, hBM⟩
  intro x hx
  rcases mem_union_iff.mp hx with hxM | hxEq
  · exact mem_union_iff.mpr (Or.inl hxM)
  · rw [mem_singleton_iff.mp hxEq]
    exact mem_union_iff.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inl rfl)))

/-- The trace `A ∩ M` always belongs to `Def_A(M)` when `M` is transitive. -/
theorem inter_mem_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    A ∩ M ∈ relativeDefinablePowerSet A M := by
  have hN := adjoinInter_isTransitive (A := A) hM
  apply mem_relativeDefinablePowerSet.mpr
  exact ⟨hN.subset_definablePowerSet (A ∩ M)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))),
    fun _ hx ↦ (mem_inter_iff.mp hx).2⟩

theorem IsTransitive.subset_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    M ⊆ relativeDefinablePowerSet A M :=
  subset_trans hM.subset_definablePowerSet
    (definablePowerSet_subset_relativeDefinablePowerSet hM)

theorem mem_relativeDefinablePowerSet_self {A M : V} (hM : IsTransitive M) :
    M ∈ relativeDefinablePowerSet A M :=
  definablePowerSet_subset_relativeDefinablePowerSet hM M (mem_definablePowerSet_self M)

theorem empty_mem_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    (∅ : V) ∈ relativeDefinablePowerSet A M :=
  definablePowerSet_subset_relativeDefinablePowerSet hM ∅ (empty_mem_definablePowerSet M)

theorem relativeDefinablePowerSet_isTransitive {A M : V} (hM : IsTransitive M) :
    IsTransitive (relativeDefinablePowerSet A M) := by
  refine ⟨?_⟩
  intro B hB x hx
  exact hM.subset_relativeDefinablePowerSet x ((mem_relativeDefinablePowerSet.mp hB).2 x hx)

/-- With empty predicate `A = ∅`, `Def_∅(M)` agrees with `Def(M)` on every transitive `M`. -/
theorem relativeDefinablePowerSet_empty {M : V} (hM : IsTransitive M) :
    relativeDefinablePowerSet (∅ : V) M = definablePowerSet M := by
  have hInter : (∅ : V) ∩ M = ∅ := by
    apply mem_ext; intro x; simp
  apply subset_antisymm
  · by_cases hEmpty : M = ∅
    · subst hEmpty
      intro B hB
      have hBSub : B ⊆ (∅ : V) := (mem_relativeDefinablePowerSet.mp hB).2
      have hBeq : B = ∅ := by
        apply mem_ext; intro x
        exact ⟨fun hx ↦ hBSub x hx, fun hx ↦ False.elim (not_mem_empty hx)⟩
      exact hBeq ▸ empty_mem_definablePowerSet (∅ : V)
    · have hEmptyMem : (∅ : V) ∈ M := by
        letI : IsNonempty M := ne_empty_iff_isNonempty.mp hEmpty
        obtain ⟨x, hxM, hMin⟩ := foundation M
        have hxEmpty : x = ∅ := by
          apply mem_ext; intro y
          exact ⟨fun hy ↦ False.elim (hMin y (hM.transitive x hxM y hy) hy),
            fun hy ↦ False.elim (not_mem_empty hy)⟩
        exact hxEmpty ▸ hxM
      have hNM : M ∪ ({(∅ : V) ∩ M} : V) = M := by
        rw [hInter]
        apply mem_ext; intro x
        simp only [mem_union_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ hEmptyMem), Or.inl⟩
      intro B hB
      have hBD := (mem_relativeDefinablePowerSet.mp hB).1
      rwa [hNM] at hBD
  · exact definablePowerSet_subset_relativeDefinablePowerSet hM

/-- On any internally finite transitive set `M`, `Def_A(M) = ℘ M`. -/
theorem IsTransitive.relativeDefinablePowerSet_eq_power_of_finite {A M : V}
    (hM : IsTransitive M) (hFin : IsFinite M) :
    relativeDefinablePowerSet A M = ℘ M := by
  apply subset_antisymm (relativeDefinablePowerSet_subset_power A M)
  rw [← hM.definablePowerSet_eq_power_of_finite hFin]
  exact definablePowerSet_subset_relativeDefinablePowerSet hM

/-- Every subset of `M` definable over `(M, ∈, A ∩ M)` by a fixed `ℒₛₑₜP`-formula with
parameters in `M` belongs to `relativeDefinablePowerSet A M`. -/
theorem mem_relativeDefinablePowerSet_of_evalInSetWithPred {A M B : V} {n : ℕ}
    (φ : Semisentence ℒₛₑₜP (n + 1)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (hBM : B ⊆ M)
    (hDef : ∀ x ∈ M, x ∈ B ↔ evalInSetWithPred M A (x :> e) Empty.elim φ) :
    B ∈ relativeDefinablePowerSet A M := by
  let N := M ∪ ({A ∩ M} : V)
  have hBN : B ⊆ N := fun x hx ↦ mem_union_iff.mpr (Or.inl (hBM x hx))
  have hsSpec : ∀ x ∈ M, x ∈ A ∩ M ↔ x ∈ A := fun x hx ↦
    ⟨fun h ↦ (mem_inter_iff.mp h).1, fun h ↦ mem_inter_iff.mpr ⟨h, hx⟩⟩
  let f : Fin (n + 1) → Fin (n + 2) := Fin.cons 0 (fun i ↦ i.succ.succ)
  let e' : Fin (n + 1) → V := (A ∩ M) :> e
  have he'N : ∀ i, e' i ∈ N := fun i ↦ Fin.cases
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
    (fun j ↦ mem_union_iff.mpr (Or.inl (he j))) i
  have hComp (x : V) : ((x :> e') ∘ f) = (x :> e) := by
    funext i; cases i using Fin.cases <;> rfl
  apply mem_relativeDefinablePowerSet.mpr
  refine ⟨?_, hBM⟩
  by_cases hsM : A ∩ M ∈ M
  · have hNM : N = M := by
      apply mem_ext; intro x
      simp only [N, mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ hsM), Or.inl⟩
    let ψ : Semisentence ℒₛₑₜ (n + 2) := translatePredToSetUnrestricted f #1 φ
    apply mem_definablePowerSet_of_evalInSet ψ e' he'N hBN
    intro x hxN
    have hxM : x ∈ M := hNM ▸ hxN
    have hEval : evalInSet N (x :> e') Empty.elim ψ ↔
        evalInSetWithPred M A (x :> e) Empty.elim φ := by
      rw [hNM]
      simpa only [hComp x] using evalInSet_translatePredToSetUnrestricted f #1 φ
        (x :> e') Empty.elim hsSpec
        (fun i ↦ Fin.cases hxM he i) (fun a ↦ nomatch a)
    exact (hDef x hxM).trans hEval.symm
  · let ψ : Semisentence ℒₛₑₜ (n + 2) :=
      (.nrel Language.Set.Rel.eq ![#0, #1]) ⋏ translatePredToSetGuarded f #1 φ
    have hMSpec : ∀ x, x ∈ M ↔ x ∈ N ∧ x ≠ A ∩ M := by
      intro x
      simp only [N, mem_union_iff, mem_singleton_iff]
      exact ⟨fun hxM ↦ ⟨Or.inl hxM, fun hEq ↦ hsM (hEq ▸ hxM)⟩,
        fun ⟨hx, hne⟩ ↦ hx.elim id (fun hEq ↦ False.elim (hne hEq))⟩
    apply mem_definablePowerSet_of_evalInSet ψ e' he'N hBN
    intro x hxN
    rw [evalInSet_and_iff, evalInSet_nrel_iff]
    change x ∈ B ↔ x ≠ A ∩ M ∧ evalInSet N (x :> e') Empty.elim (translatePredToSetGuarded f #1 φ)
    constructor
    · intro hxB
      have hxM : x ∈ M := hBM x hxB
      have hxNe : x ≠ A ∩ M := ((hMSpec x).mp hxM).2
      refine ⟨hxNe, ?_⟩
      have hEval : evalInSet N (x :> e') Empty.elim (translatePredToSetGuarded f #1 φ) ↔
          evalInSetWithPred M A (x :> e) Empty.elim φ := by
        simpa only [hComp x] using evalInSet_translatePredToSetGuarded f #1 φ
          (x :> e') Empty.elim hMSpec hsSpec
          (fun i ↦ Fin.cases hxM he i) (fun a ↦ nomatch a)
      exact hEval.mpr ((hDef x hxM).mp hxB)
    · rintro ⟨hxNe, hGuard⟩
      have hxM : x ∈ M := (hMSpec x).mpr ⟨hxN, hxNe⟩
      have hEval : evalInSet N (x :> e') Empty.elim (translatePredToSetGuarded f #1 φ) ↔
          evalInSetWithPred M A (x :> e) Empty.elim φ := by
        simpa only [hComp x] using evalInSet_translatePredToSetGuarded f #1 φ
          (x :> e') Empty.elim hMSpec hsSpec
          (fun i ↦ Fin.cases hxM he i) (fun a ↦ nomatch a)
      exact (hDef x hxM).mpr (hEval.mp hGuard)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Conversely, for a transitive carrier `M`, every subset `B ⊆ M` that is externally
definable over `M ∪ {A ∩ M}` in `ℒₛₑₜ` is externally definable over `(M, ∈, A ∩ M)`
in `ℒₛₑₜP` using parameters strictly from `M`. -/
theorem exists_evalInSetWithPred_of_evalInSet_adjoin {A M B : V} {n : ℕ}
    (hM : IsTransitive M) (_hBM : B ⊆ M)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, e i ∈ M ∪ ({A ∩ M} : V))
    (hDef : ∀ x ∈ M ∪ ({A ∩ M} : V), x ∈ B ↔ evalInSet (M ∪ ({A ∩ M} : V)) (x :> e) Empty.elim φ) :
    ∃ (m : ℕ) (ψ : Semisentence ℒₛₑₜP (m + 1)) (eM : Fin m → V),
      (∀ i, eM i ∈ M) ∧
        ∀ x ∈ M, x ∈ B ↔ evalInSetWithPred M A (x :> eM) Empty.elim ψ := by
  classical
  by_cases hsM : A ∩ M ∈ M
  · have hNM : M ∪ ({A ∩ M} : V) = M := by
      apply mem_ext; intro x
      simp only [mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ hsM), Or.inl⟩
    refine ⟨n, Semiformula.lMap toSetPred φ, e, fun i ↦ hNM ▸ he i, ?_⟩
    intro x hxM
    rw [evalInSetWithPred_lMap]
    exact hNM ▸ hDef x (hNM.symm ▸ hxM)
  · by_cases hMEmpty : M = ∅
    · refine ⟨0, ⊥, ![], fun i ↦ Fin.elim0 i, ?_⟩
      intro x hxM
      rw [hMEmpty] at hxM
      exact False.elim (not_mem_empty hxM)
    · obtain ⟨m₀, hm₀⟩ := ne_empty_iff_isNonempty.mp hMEmpty
      let s := A ∩ M
      let eM : Fin n → V := fun i ↦ if e i = s then m₀ else e i
      have heM : ∀ i, eM i ∈ M := by
        intro i
        dsimp only [eM]
        split_ifs with hEq
        · exact hm₀
        · rcases mem_union_iff.mp (he i) with hiM | hiS
          · exact hiM
          · exact False.elim (hEq (mem_singleton_iff.mp hiS))
      let mapB : Fin (n + 1) → Option (Fin (n + 1)) :=
        Fin.cons (some 0) (fun i ↦ if e i = s then none else some i.succ)
      let ψ : Semisentence ℒₛₑₜP (n + 1) :=
        eliminateAdjoinedPoint mapB (fun a ↦ nomatch a) φ
      refine ⟨n, ψ, eM, heM, ?_⟩
      intro x hxM
      have hElim := evalInSet_eliminateAdjoinedPoint (N := M ∪ ({A ∩ M} : V))
        hM (mem_irrefl s) hsM
        (fun z ↦ by simp only [s, mem_union_iff, mem_singleton_iff])
        (fun z hz ↦ ⟨fun h ↦ (mem_inter_iff.mp h).1, fun h ↦ mem_inter_iff.mpr ⟨h, hz⟩⟩)
        mapB (fun a ↦ nomatch a) φ (x :> e) (x :> eM) Empty.elim Empty.elim
        (by
          intro i
          cases i using Fin.cases with
          | zero => exact ⟨hxM, rfl⟩
          | succ j =>
            simp only [mapB, Fin.cons_succ]
            split_ifs with hEq
            · exact hEq
            · refine ⟨?_, ?_⟩
              · rcases mem_union_iff.mp (he j) with hjM | hjS
                · exact hjM
                · exact False.elim (hEq (mem_singleton_iff.mp hjS))
              · simp [eM, hEq])
        (fun a ↦ nomatch a)
      exact (hDef x (mem_union_iff.mpr (Or.inl hxM))).trans hElim

end LO.FirstOrder.SetTheory
