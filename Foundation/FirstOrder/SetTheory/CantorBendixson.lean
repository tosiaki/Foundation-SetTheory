module

public import Foundation.FirstOrder.SetTheory.TopologicalCardinality

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance derivedSet.definable : ℒₛₑₜ-function₂[V] derivedSet := by
  have hR : ℒₛₑₜ-relation₃[V] (fun D T A ↦ ∀ x : V, x ∈ D ↔ IsLimitPoint T A x) := by
    definability
  have hEq : (fun D T A : V ↦ D = derivedSet T A) =
      (fun D T A ↦ ∀ x : V, x ∈ D ↔ IsLimitPoint T A x) := by
    funext D T A
    apply propext
    constructor
    · rintro rfl x
      exact mem_derivedSet_iff
    · intro h
      ext x
      exact (h x).trans mem_derivedSet_iff.symm
  change ℒₛₑₜ-relation₃[V] (fun D T A ↦ D = derivedSet T A)
  exact hEq ▸ hR

lemma IsTopologicalSpace.open_of_local {T U : V} (hT : IsTopologicalSpace T)
    (hUX : U ⊆ Topology.space T)
    (hLocal : ∀ x ∈ U, ∃ O ∈ Topology.topology T, x ∈ O ∧ O ⊆ U) :
    U ∈ Topology.topology T := by
  apply hT.isTopologyOn.basisTopology_subset (fun _ h ↦ h)
  exact mem_basisTopology_iff.mpr ⟨hUX, hLocal⟩

lemma IsHausdorff.closed_singleton {T x : V} (hHaus : IsHausdorff T)
    (hT : IsTopologicalSpace T) (hx : x ∈ Topology.space T) :
    IsClosed T ({x} : V) := by
  refine ⟨by intro y hy; simpa using (show y ∈ Topology.space T from (mem_singleton_iff.mp hy) ▸ hx), ?_⟩
  apply hT.open_of_local (fun y hy ↦ (mem_sdiff_iff.mp hy).1)
  intro y hy
  rcases mem_sdiff_iff.mp hy with ⟨hyX, hyx⟩
  have hne : y ≠ x := by simpa using hyx
  rcases hHaus.exists_disjoint_open hyX hx hne with ⟨O, hO, hyO, W, _hW, hxW, hOW⟩
  refine ⟨O, hO, hyO, ?_⟩
  intro z hz
  refine mem_sdiff_iff.mpr ⟨hT.isTopologyOn.member_subset_space hO z hz, ?_⟩
  intro hzx
  have hxO : x ∈ O := (mem_singleton_iff.mp hzx) ▸ hz
  have hxOW := mem_inter_iff.mpr ⟨hxO, hxW⟩
  simp [hOW] at hxOW

lemma exists_isolating_open_of_not_limitPoint {T A x : V}
    (hx : x ∈ Topology.space T) (hNot : ¬ IsLimitPoint T A x) :
    ∃ O ∈ Topology.topology T, x ∈ O ∧ ∀ y ∈ O, y ∈ A → y = x := by
  classical
  have h : ¬ ∀ U : V, IsNeighborhood T x U → IsNonempty (U ∩ (A \ {x})) :=
    fun h ↦ hNot ⟨hx, h⟩
  rcases not_forall.mp h with ⟨U, hU⟩
  rcases _root_.not_imp.mp hU with ⟨hNU, hEmpty⟩
  rcases hNU.2 with ⟨O, hO, hxO, hOU⟩
  refine ⟨O, hO, hxO, ?_⟩
  intro y hyO hyA
  by_contra hne
  exact hEmpty ⟨y, mem_inter_iff.mpr
    ⟨hOU y hyO, mem_sdiff_iff.mpr ⟨hyA, by simpa using hne⟩⟩⟩

lemma IsClosed.derivedSet_subset {T A : V} (hA : IsClosed T A)
    (hT : IsTopologicalSpace T) : derivedSet T A ⊆ A := by
  intro x hx
  have hLP := mem_derivedSet_iff.mp hx
  by_contra hxA
  have hxComp := mem_sdiff_iff.mpr ⟨hLP.1, hxA⟩
  rcases hLP.2 _ (IsNeighborhood.of_open hT hA.complement_mem hxComp) with ⟨y, hy⟩
  exact (mem_sdiff_iff.mp (mem_inter_iff.mp hy).1).2
    (mem_sdiff_iff.mp (mem_inter_iff.mp hy).2).1

lemma IsHausdorff.derivedSet_isClosed {T A : V} (hHaus : IsHausdorff T)
    (hT : IsTopologicalSpace T) : IsClosed T (derivedSet T A) := by
  refine ⟨fun x hx ↦ (mem_derivedSet_iff.mp hx).1, ?_⟩
  apply hT.open_of_local (fun x hx ↦ (mem_sdiff_iff.mp hx).1)
  intro x hx
  rcases mem_sdiff_iff.mp hx with ⟨hxX, hxD⟩
  rcases exists_isolating_open_of_not_limitPoint hxX (fun h ↦ hxD (mem_derivedSet_iff.mpr h)) with
    ⟨O, hO, hxO, hIso⟩
  refine ⟨O, hO, hxO, ?_⟩
  intro y hyO
  refine mem_sdiff_iff.mpr ⟨hT.isTopologyOn.member_subset_space hO y hyO, ?_⟩
  intro hyD
  by_cases hyx : y = x
  · exact hxD (hyx ▸ hyD)
  have hOpen : O ∩ (Topology.space T \ {x}) ∈ Topology.topology T :=
    hT.isTopologyOn.inter_mem hO (hHaus.closed_singleton hT hxX).complement_mem
  have hyOpen : y ∈ O ∩ (Topology.space T \ {x}) :=
    mem_inter_iff.mpr ⟨hyO, mem_sdiff_iff.mpr
      ⟨hT.isTopologyOn.member_subset_space hO y hyO, by simpa using hyx⟩⟩
  rcases (mem_derivedSet_iff.mp hyD).2 _ (IsNeighborhood.of_open hT hOpen hyOpen) with ⟨z, hz⟩
  have hzO := (mem_inter_iff.mp (mem_inter_iff.mp hz).1).1
  have hzx := (mem_sdiff_iff.mp (mem_inter_iff.mp (mem_inter_iff.mp hz).1).2).2
  have hzA := (mem_sdiff_iff.mp (mem_inter_iff.mp hz).2).1
  exact hzx (by simpa using hIso z hzO hzA)

section Recursion

variable [V ⊧ₘ* 𝗭𝗙]

/-- A history-based form of derived-set recursion. On closed initial sets,
successors are derivatives and nonzero limits are intersections. -/
noncomputable def cantorBendixsonStep (T A r : V) : V :=
  {x ∈ A ; ∀ β ∈ domain r, x ∈ derivedSet T (r ‘ β)}

instance cantorBendixsonStep_definable (T A : V) :
    ℒₛₑₜ-function₁[V] (cantorBendixsonStep T A) := by
  have hR : ℒₛₑₜ-relation[V] (fun S r ↦ ∀ x : V,
      x ∈ S ↔ x ∈ A ∧ ∀ β ∈ domain r, x ∈ derivedSet T (r ‘ β)) := by definability
  have hEq : (fun S r : V ↦ S = cantorBendixsonStep T A r) =
      (fun S r ↦ ∀ x : V, x ∈ S ↔ x ∈ A ∧ ∀ β ∈ domain r, x ∈ derivedSet T (r ‘ β)) := by
    funext S r
    apply propext
    simp only [mem_ext_iff, cantorBendixsonStep, mem_sep_iff]
  change ℒₛₑₜ-relation[V] (fun S r ↦ S = cantorBendixsonStep T A r)
  exact hEq ▸ hR

/-- The internal transfinite Cantor--Bendixson sequence starting at `A`. -/
noncomputable def cantorBendixsonStage (T A α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (cantorBendixsonStep T A) α

instance cantorBendixsonStage_definable (T A : V) :
    ℒₛₑₜ-function₁[V] (cantorBendixsonStage T A) :=
  IsOrdinal.transfiniteRecursionValueFn_definable (cantorBendixsonStep T A) (by infer_instance)

lemma mem_cantorBendixsonStage {T A α x : V} (hα : IsOrdinal α) :
    x ∈ cantorBendixsonStage T A α ↔
      x ∈ A ∧ ∀ β ∈ α, x ∈ derivedSet T (cantorBendixsonStage T A β) := by
  let F := cantorBendixsonStep T A
  have hF : ℒₛₑₜ-function₁[V] F := cantorBendixsonStep_definable T A
  let r := IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF α
  have hr := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec F hF α
  have hDom : domain r = α := hr.2.1
  have hVal : ∀ β ∈ α, r ‘ β = cantorBendixsonStage T A β := by
    intro β hβ
    letI : IsFunction r := hr.1
    have hβDom : β ∈ domain r := by simpa [hDom] using hβ
    exact (hr.2.2 β hβ (r ‘ β)).1 ((IsFunction.value_eq_iff_kpair_mem hβDom).mp rfl)
  have hStage : cantorBendixsonStage T A α = cantorBendixsonStep T A r :=
    (IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal F hF hα).symm
  rw [hStage]
  simp only [cantorBendixsonStep, mem_sep_iff, hDom]
  exact and_congr_right (fun _ ↦ forall₂_congr (fun β hβ ↦ by rw [hVal β hβ]))

lemma cantorBendixsonStage_subset {T A α : V} (hα : IsOrdinal α) :
    cantorBendixsonStage T A α ⊆ A := fun _ hx ↦ (mem_cantorBendixsonStage hα).mp hx |>.1

@[simp] lemma cantorBendixsonStage_zero (T A : V) : cantorBendixsonStage T A 0 = A := by
  ext x
  rw [mem_cantorBendixsonStage (IsOrdinal.zero (V := V))]
  simp [zero_def]

lemma cantorBendixsonStage_antitone {T A α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    cantorBendixsonStage T A β ⊆ cantorBendixsonStage T A α := by
  intro x hx
  rcases (mem_cantorBendixsonStage hβ).mp hx with ⟨hxA, h⟩
  exact (mem_cantorBendixsonStage hα).mpr ⟨hxA, fun γ hγ ↦ h γ (hαβ γ hγ)⟩

lemma cantorBendixsonStage_succ_inter {T A α : V} (hα : IsOrdinal α) :
    cantorBendixsonStage T A (succ α) =
      cantorBendixsonStage T A α ∩ derivedSet T (cantorBendixsonStage T A α) := by
  letI : IsOrdinal α := hα
  ext x
  simp only [mem_cantorBendixsonStage (IsOrdinal.succ (α := α)),
    mem_cantorBendixsonStage hα, mem_inter_iff, mem_succ_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun β hβ ↦ h β (Or.inr hβ)⟩, h α (Or.inl rfl)⟩
  · rintro ⟨⟨hx, h⟩, hαx⟩
    refine ⟨hx, ?_⟩
    intro β hβ
    rcases hβ with rfl | hβ
    · exact hαx
    · exact h β hβ

lemma cantorBendixsonStage_isClosed {T A α : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsClosed T A) (hα : IsOrdinal α) :
    IsClosed T (cantorBendixsonStage T A α) := by
  let C : V := {D ∈ ℘ Topology.space T ; D = A ∨
    ∃ β ∈ α, D = derivedSet T (cantorBendixsonStage T A β)}
  have hAC : A ∈ C := mem_sep_iff.mpr ⟨mem_power_iff.mpr hA.subset_space, Or.inl rfl⟩
  letI : IsNonempty C := ⟨A, hAC⟩
  have hClosed : ∀ D ∈ C, IsClosed T D := by
    intro D hD
    rcases (mem_sep_iff.mp hD).2 with rfl | ⟨β, _hβ, rfl⟩
    · exact hA
    · exact hHaus.derivedSet_isClosed hT
  have hEq : cantorBendixsonStage T A α = ⋂ˢ C := by
    ext x
    rw [mem_cantorBendixsonStage hα, mem_sInter_iff_of_nonempty]
    constructor
    · rintro ⟨hxA, h⟩ D hD
      rcases (mem_sep_iff.mp hD).2 with rfl | ⟨β, hβ, rfl⟩
      · exact hxA
      · exact h β hβ
    · intro h
      refine ⟨h A hAC, ?_⟩
      intro β hβ
      apply h
      exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (hHaus.derivedSet_isClosed hT).subset_space,
        Or.inr ⟨β, hβ, rfl⟩⟩
  rw [hEq]
  exact hT.sInter_isClosed hClosed

/-- At a successor ordinal the stage is exactly the derived set. -/
lemma cantorBendixsonStage_succ {T A α : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsClosed T A) (hα : IsOrdinal α) :
    cantorBendixsonStage T A (succ α) = derivedSet T (cantorBendixsonStage T A α) := by
  rw [cantorBendixsonStage_succ_inter hα]
  have hSub := (cantorBendixsonStage_isClosed hT hHaus hA hα).derivedSet_subset hT
  ext x
  exact ⟨fun h ↦ (mem_inter_iff.mp h).2, fun h ↦ mem_inter_iff.mpr ⟨hSub x h, h⟩⟩

/-- At a nonzero limit ordinal, membership means membership in every earlier stage. -/
lemma mem_cantorBendixsonStage_limit {T A α x : V} (hα : IsLimitOrdinal α) :
    x ∈ cantorBendixsonStage T A α ↔ ∀ β ∈ α, x ∈ cantorBendixsonStage T A β := by
  constructor
  · intro hx β hβ
    exact cantorBendixsonStage_antitone (hα.1.of_mem hβ) hα.1 (hα.1.transitive β hβ) x hx
  · intro h
    have hne : IsNonempty α := by
      by_contra hn
      apply hα.2.1
      apply subset_antisymm
      · intro y hy
        exact (hn ⟨y, hy⟩).elim
      · exact empty_subset α
    rcases hne with ⟨β, hβ⟩
    refine (mem_cantorBendixsonStage hα.1).mpr
      ⟨cantorBendixsonStage_subset (hα.1.of_mem hβ) x (h β hβ), ?_⟩
    intro γ hγ
    have hs := h (succ γ) (hα.succ_mem hγ)
    rw [cantorBendixsonStage_succ_inter (hα.1.of_mem hγ)] at hs
    exact (mem_inter_iff.mp hs).2

/-- Hartogs' theorem, the set-sized Burali--Forti bound, forces the descending
sequence to stabilize before `hartogs (P A)`. No points are chosen from differences. -/
lemma cantorBendixsonStage_exists_stationary (T A : V) :
    ∃ α ∈ hartogs (℘ A),
      cantorBendixsonStage T A (succ α) = cantorBendixsonStage T A α := by
  classical
  by_contra hNo
  have hNe : ∀ α ∈ hartogs (℘ A),
      cantorBendixsonStage T A (succ α) ≠ cantorBendixsonStage T A α := by
    intro α hα heq
    exact hNo ⟨α, hα, heq⟩
  have hH := hartogs_isOrdinal (V := V) (℘ A)
  rcases graph_exists_mem_function_of_definableFunction (hartogs (℘ A)) (℘ A)
      (cantorBendixsonStage T A) (by infer_instance)
      (fun α hα ↦ mem_power_iff.mpr (cantorBendixsonStage_subset (hH.of_mem hα))) with
    ⟨f, hf, hGraph⟩
  apply hartogs_not_cardLE (℘ A)
  refine ⟨f, hf, ?_⟩
  intro α β D hαD hβD
  have hα := (mem_of_mem_functions hf hαD).1
  have hβ := (mem_of_mem_functions hf hβD).1
  letI : IsOrdinal α := hH.of_mem hα
  letI : IsOrdinal β := hH.of_mem hβ
  have hEq : cantorBendixsonStage T A α = cantorBendixsonStage T A β :=
    ((hGraph α hα D).1 hαD).symm.trans ((hGraph β hβ D).1 hβD)
  have hImpossible : ∀ γ δ : V, δ ∈ hartogs (℘ A) → γ ∈ hartogs (℘ A) → γ ∈ δ →
      cantorBendixsonStage T A γ = cantorBendixsonStage T A δ → False := by
    intro γ δ hδ hγ hγδ heq
    letI : IsOrdinal γ := hH.of_mem hγ
    letI : IsOrdinal δ := hH.of_mem hδ
    apply hNe γ hγ
    apply subset_antisymm
    · rw [cantorBendixsonStage_succ_inter (hH.of_mem hγ)]
      exact fun x hx ↦ (mem_inter_iff.mp hx).1
    · rw [heq]
      exact cantorBendixsonStage_antitone inferInstance inferInstance
        (IsOrdinal.succ_subset_of_mem hγδ)
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hlt | heq | hgt
  · exact (hImpossible α β hβ hα hlt hEq).elim
  · exact heq
  · exact (hImpossible β α hα hβ hgt hEq.symm).elim

lemma cantorBendixsonStage_isPerfect_of_stationary {T A α : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsClosed T A) (hα : IsOrdinal α)
    (hStationary : cantorBendixsonStage T A (succ α) = cantorBendixsonStage T A α) :
    IsPerfect T (cantorBendixsonStage T A α) := by
  refine ⟨cantorBendixsonStage_isClosed hT hHaus hA hα, ?_⟩
  intro x hx
  apply mem_derivedSet_iff.mp
  rw [← cantorBendixsonStage_succ hT hHaus hA hα, hStationary]
  exact hx

/-- Every perfect subset of the initial set survives all derivative stages. -/
lemma IsPerfect.subset_cantorBendixsonStage {T A P α : V}
    (hP : IsPerfect T P) (hPA : P ⊆ A) (hα : IsOrdinal α) :
    P ⊆ cantorBendixsonStage T A α := by
  have hAll : ∀ γ : Ordinal V, P ⊆ cantorBendixsonStage T A γ.val := by
    apply transfinite_induction (P := fun γ ↦ P ⊆ cantorBendixsonStage T A γ)
      (by definability)
    intro γ ih x hx
    apply (mem_cantorBendixsonStage γ.ordinal).mpr
    refine ⟨hPA x hx, ?_⟩
    intro β hβ
    letI : IsOrdinal β := γ.ordinal.of_mem hβ
    have hPβ : P ⊆ cantorBendixsonStage T A β :=
      ih (IsOrdinal.toOrdinal β) (Ordinal.lt_def.mpr hβ)
    apply mem_derivedSet_iff.mpr
    refine ⟨(hP.limitPoint hx).1, ?_⟩
    intro U hU
    rcases (hP.limitPoint hx).2 U hU with ⟨y, hy⟩
    rcases mem_inter_iff.mp hy with ⟨hyU, hyDiff⟩
    rcases mem_sdiff_iff.mp hyDiff with ⟨hyP, hyx⟩
    exact ⟨y, mem_inter_iff.mpr ⟨hyU, mem_sdiff_iff.mpr ⟨hPβ y hyP, hyx⟩⟩⟩
  letI : IsOrdinal α := hα
  exact hAll (IsOrdinal.toOrdinal α)

/-- Once a closed-set derivative sequence stabilizes, it stays constant at
every later ordinal, including limit stages. -/
lemma cantorBendixsonStage_eq_of_stationary {T A α β : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) (hA : IsClosed T A)
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β)
    (hStationary : cantorBendixsonStage T A (succ α) = cantorBendixsonStage T A α) :
    cantorBendixsonStage T A β = cantorBendixsonStage T A α := by
  apply subset_antisymm (cantorBendixsonStage_antitone hα hβ hαβ)
  exact (cantorBendixsonStage_isPerfect_of_stationary hT hHaus hA hα hStationary).subset_cantorBendixsonStage
    (cantorBendixsonStage_subset hα) hβ

/-- A point absent at stage `α` was removed at some successor before `α`.
The least failed derivative condition supplies its removal stage in ZF. -/
lemma exists_cantorBendixson_removal_stage {T A α x : V}
    (hα : IsOrdinal α) (hxA : x ∈ A) (hx : x ∉ cantorBendixsonStage T A α) :
    ∃ β ∈ α, x ∈ cantorBendixsonStage T A β ∧
      x ∉ derivedSet T (cantorBendixsonStage T A β) := by
  classical
  let P : V → Prop := fun β ↦ β ∈ α ∧ x ∉ derivedSet T (cantorBendixsonStage T A β)
  have hP : ℒₛₑₜ-predicate[V] P := by
    dsimp [P]
    definability
  have hEx : ∃ β : V, IsOrdinal β ∧ P β := by
    by_contra hNo
    apply hx
    apply (mem_cantorBendixsonStage hα).mpr
    refine ⟨hxA, ?_⟩
    intro β hβ
    by_contra hNot
    exact hNo ⟨β, hα.of_mem hβ, hβ, hNot⟩
  rcases exists_least_ordinal_of_exists P hP hEx with ⟨β, hβOrd, hβ, hLeast⟩
  refine ⟨β, hβ.1, (mem_cantorBendixsonStage hβOrd).mpr ⟨hxA, ?_⟩, hβ.2⟩
  intro γ hγ
  by_contra hNot
  have hγOrd := hβOrd.of_mem hγ
  have hγP : P γ := ⟨hα.transitive β hβ.1 γ hγ, hNot⟩
  exact mem_irrefl γ (hLeast γ hγOrd hγP γ hγ)

/-- A neighborhood which isolates `x` at some stage before `α`. -/
def CantorBendixsonIsolation (T A α x U : V) : Prop :=
  x ∈ U ∧ ∃ β ∈ α, x ∈ cantorBendixsonStage T A β ∧
    ∀ y ∈ cantorBendixsonStage T A β, y ∈ U → y = x

instance cantorBendixsonIsolation_definable (T A α : V) :
    ℒₛₑₜ-relation[V] (CantorBendixsonIsolation T A α) := by
  unfold CantorBendixsonIsolation
  definability

lemma cantorBendixsonIsolation_unique {T A α x y U : V} (hα : IsOrdinal α)
    (hx : CantorBendixsonIsolation T A α x U)
    (hy : CantorBendixsonIsolation T A α y U) : x = y := by
  rcases hx with ⟨hxU, β, hβ, hxβ, hIsoX⟩
  rcases hy with ⟨hyU, γ, hγ, hyγ, hIsoY⟩
  letI : IsOrdinal β := hα.of_mem hβ
  letI : IsOrdinal γ := hα.of_mem hγ
  rcases IsOrdinal.subset_or_supset (α := β) (β := γ) with hβγ | hγβ
  · exact (hIsoX y (cantorBendixsonStage_antitone inferInstance inferInstance hβγ y hyγ) hyU).symm
  · exact hIsoY x (cantorBendixsonStage_antitone inferInstance inferInstance hγβ x hxβ) hxU

lemma exists_basis_cantorBendixsonIsolation {T A B α x : V}
    (hB : IsBasisFor T B) (hAX : A ⊆ Topology.space T) (hα : IsOrdinal α)
    (hx : x ∈ A \ cantorBendixsonStage T A α) :
    ∃ U ∈ B, CantorBendixsonIsolation T A α x U := by
  rcases mem_sdiff_iff.mp hx with ⟨hxA, hxNot⟩
  rcases exists_cantorBendixson_removal_stage hα hxA hxNot with ⟨β, hβ, hxβ, hxD⟩
  rcases exists_isolating_open_of_not_limitPoint (hAX x hxA)
      (fun h ↦ hxD (mem_derivedSet_iff.mpr h)) with ⟨O, hO, hxO, hIso⟩
  rcases hB.exists_subset_of_open hO hxO with ⟨U, hUB, hxU, hUO⟩
  exact ⟨U, hUB, hxU, β, hβ, hxβ, fun y hy hyU ↦ hIso y (hUO y hyU) hy⟩

/-- Least codes turn a definable separating relation with a countable set
into an injection, without choosing a witness independently for each point. -/
lemma cardLE_countable_of_separating_relation {D B e : V} {R : V → V → Prop}
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e) (hR : ℒₛₑₜ-relation[V] R)
    (hTotal : ∀ x ∈ D, ∃ U ∈ B, R x U)
    (hSeparate : ∀ x ∈ D, ∀ y ∈ D, ∀ U ∈ B, R x U → R y U → x = y) :
    D ≤# (ω : V) := by
  letI : ℒₛₑₜ-relation[V] R := hR
  let Q : V → V → Prop := fun x U ↦ U ∈ B ∧ R x U ∧
    ∀ W ∈ B, R x W → e ‘ U ⊆ e ‘ W
  have hQ : ℒₛₑₜ-relation[V] Q := by
    dsimp [Q]
    definability
  have hUnique : ∀ x ∈ D, ∃! U, Q x U := by
    intro x hx
    exact exists_unique_least_code_of_countable_pred he heInj (by definability) (hTotal x hx)
  rcases replacement_graph_exists_on_of_definableRelation D Q hQ hUnique with
    ⟨f, hF, hDom, hGraph⟩
  have hf : f ∈ B ^ D := by
    letI : IsFunction f := hF
    apply mem_function.intro
    · intro p hp
      rcases mem_prod_iff.mp (subset_prod_of_mem_function (IsFunction.mem_function f) p hp) with
        ⟨x, hxDom, U, _hU, rfl⟩
      have hx : x ∈ D := by simpa [hDom] using hxDom
      exact mem_prod_iff.mpr ⟨x, hx, U, ((hGraph x hx U).1 hp).1, rfl⟩
    · intro x hx
      rcases hUnique x hx with ⟨U, hU, hUniq⟩
      exact ⟨U, (hGraph x hx U).2 hU, fun W hW ↦ hUniq W ((hGraph x hx W).1 hW)⟩
  have hInj : Injective f := by
    intro x y U hxU hyU
    have hx := (mem_of_mem_functions hf hxU).1
    have hy := (mem_of_mem_functions hf hyU).1
    have hqx := (hGraph x hx U).1 hxU
    have hqy := (hGraph y hy U).1 hyU
    exact hSeparate x hx y hy U hqx.1 hqx.2.1 hqy.2.1
  exact (show D ≤# B from ⟨f, hf, hInj⟩).trans ⟨e, he, heInj⟩

/-- All points removed before any ordinal stage form one countable set.
The basis-code injection is global across stages, not a countable union argument. -/
lemma cantorBendixson_removed_cardLE_omega {T A α : V}
    (hCount : IsSecondCountable T) (hAX : A ⊆ Topology.space T) (hα : IsOrdinal α) :
    (A \ cantorBendixsonStage T A α) ≤# (ω : V) := by
  rcases hCount.exists_countable_basis with ⟨B, ⟨e, he, heInj⟩, hB⟩
  exact cardLE_countable_of_separating_relation he heInj
    (cantorBendixsonIsolation_definable T A α)
    (fun _ hx ↦ exists_basis_cantorBendixsonIsolation hB hAX hα hx)
    (fun _ _ _ _ _ _ hx hy ↦ cantorBendixsonIsolation_unique hα hx hy)

/-- Cantor--Bendixson decomposition for a closed subset of a second-countable
Hausdorff space, in ZF. The perfect part may be empty. -/
lemma cantorBendixson_closed_decomposition {T A : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCount : IsSecondCountable T) (hA : IsClosed T A) :
    ∃ P : V, P ⊆ A ∧ IsPerfect T P ∧ (A \ P) ≤# (ω : V) := by
  rcases cantorBendixsonStage_exists_stationary T A with ⟨α, hα, hStationary⟩
  have hαOrd := (hartogs_isOrdinal (V := V) (℘ A)).of_mem hα
  exact ⟨cantorBendixsonStage T A α, cantorBendixsonStage_subset hαOrd,
    cantorBendixsonStage_isPerfect_of_stationary hT hHaus hA hαOrd hStationary,
    cantorBendixson_removed_cardLE_omega hCount hA.subset_space hαOrd⟩

/-- The perfect part obtained by the derivative process is the unique largest
perfect subset of `A`, and its complement in `A` is countable. -/
lemma cantorBendixson_perfect_kernel {T A : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCount : IsSecondCountable T) (hA : IsClosed T A) :
    ∃! P : V, P ⊆ A ∧ IsPerfect T P ∧ (A \ P) ≤# (ω : V) ∧
      ∀ Q : V, Q ⊆ A → IsPerfect T Q → Q ⊆ P := by
  rcases cantorBendixsonStage_exists_stationary T A with ⟨α, hα, hStationary⟩
  have hαOrd := (hartogs_isOrdinal (V := V) (℘ A)).of_mem hα
  let P := cantorBendixsonStage T A α
  have hPA : P ⊆ A := cantorBendixsonStage_subset hαOrd
  have hPerfect : IsPerfect T P :=
    cantorBendixsonStage_isPerfect_of_stationary hT hHaus hA hαOrd hStationary
  have hMax : ∀ Q : V, Q ⊆ A → IsPerfect T Q → Q ⊆ P :=
    fun _ hQA hQ ↦ hQ.subset_cantorBendixsonStage hQA hαOrd
  refine ⟨P, ⟨hPA, hPerfect,
    cantorBendixson_removed_cardLE_omega hCount hA.subset_space hαOrd, hMax⟩, ?_⟩
  intro Q hQ
  exact subset_antisymm (hMax Q hQ.1 hQ.2.1) (hQ.2.2.2 P hPA hPerfect)

/-- Every Polish metric space is a disjoint union of a perfect set and a
countable set. No axiom of choice is assumed inside the model. -/
lemma IsPolishMetricSpace.cantorBendixson_decomposition {M : V}
    (hM : IsPolishMetricSpace M) :
    ∃ P : V, P ⊆ Metric.space M ∧ IsPerfect (Metric.topologicalSpace M) P ∧
      (Metric.space M \ P) ≤# (ω : V) := by
  have hT := Metric.topologicalSpace_isTopologicalSpace hM.isMetricSpace
  simpa [Metric.topologicalSpace] using cantorBendixson_closed_decomposition hT
    (Metric.topologicalSpace_isHausdorff hM.isMetricSpace) hM.secondCountable hT.closed_space

end Recursion

end LO.FirstOrder.SetTheory
