module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalHierarchy
public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem constructibleHistory_zero : constructibleHistory (0 : V) = ∅ := by
  apply mem_ext
  intro p
  simp only [mem_constructibleHistory,zero_def,not_mem_empty,false_and,exists_false]

theorem constructibleHistory_succ (α : V) :
    constructibleHistory (succ α) = insert ⟨α,constructibleHierarchy α⟩ₖ (constructibleHistory α) := by
  apply mem_ext
  intro p
  simp only [mem_constructibleHistory,mem_succ_iff,mem_insert]
  constructor
  · rintro ⟨β,(rfl | hβ),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨β,hβ,rfl⟩
  · rintro (rfl | ⟨β,hβ,rfl⟩)
    · exact ⟨α,Or.inl rfl,rfl⟩
    · exact ⟨β,Or.inr hβ,rfl⟩

/-- At a limit carrier the domain of the history is recovered from the
ordinals in that carrier. The current limit ordinal is not a parameter. -/
def localConstructibleHistoryRowFormula : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ (∃⁰ (boundedKPairGraph #2 #1 #0 ⋏
    localConstructibleHierarchyFormula.subst ![#0,#1]))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem evalInSet_localConstructibleHistoryRowFormula {M p : V}
    (hM : IsTransitive M) (hp : p ∈ M) :
    evalInSet M ![p] Empty.elim localConstructibleHistoryRowFormula ↔
      ∃ β ∈ M, ∃ Y ∈ M, p = ⟨β,Y⟩ₖ ∧
        evalInSet M ![Y,β] Empty.elim localConstructibleHierarchyFormula := by
  have hPair (β Y : V) (hβ : β ∈ M) (hY : Y ∈ M) :
      evalInSet M (Y :> β :> ![p]) Empty.elim (boundedKPairGraph #2 #1 #0) ↔
        p = ⟨β,Y⟩ₖ := by
    have h := (boundedKPairGraph_membershipBounded
      (#2 : Semiterm ℒₛₑₜ Empty 3) #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) (Y :> β :> ![p]) Empty.elim
      (Fin.cases hY (Fin.cases hβ (Fin.cases hp (fun i ↦ Fin.elim0 i))))
      (fun i ↦ nomatch i)
    exact h.trans (eval_boundedKPairGraph_iff #2 #1 #0 (Y :> β :> ![p]) Empty.elim)
  have hValue (β Y : V) (hβ : β ∈ M) (hY : Y ∈ M) :
      evalInSet M (Y :> β :> ![p]) Empty.elim
        (localConstructibleHierarchyFormula.subst ![#0,#1]) ↔
      evalInSet M ![Y,β] Empty.elim localConstructibleHierarchyFormula := by
    have h := evalInSet_closed_subst M localConstructibleHierarchyFormula
      (![#0,#1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3)
      (Y :> β :> ![p])
      (Fin.cases hY (Fin.cases hβ (Fin.cases hp (fun i ↦ Fin.elim0 i))))
    have hVec : (fun i : Fin 2 ↦
        ((![#0,#1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3) i).valm V
          (Y :> β :> ![p]) Empty.elim) = ![Y,β] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    rw [hVec] at h
    exact h
  rw [localConstructibleHistoryRowFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨β,hβ,h⟩
    rw [evalInSet_exs_iff] at h
    obtain ⟨Y,hY,h⟩ := h
    rw [evalInSet_and_iff] at h
    obtain ⟨hpV,hStage⟩ := h
    exact ⟨β,hβ,Y,hY,(hPair β Y hβ hY).mp hpV,(hValue β Y hβ hY).mp hStage⟩
  · rintro ⟨β,hβ,Y,hY,hpV,hStage⟩
    refine ⟨β,hβ,?_⟩
    rw [evalInSet_exs_iff]
    refine ⟨Y,hY,?_⟩
    rw [evalInSet_and_iff]
    exact ⟨(hPair β Y hβ hY).mpr hpV,(hValue β Y hβ hY).mpr hStage⟩


/-- The limit step defines the earlier graph over L_alpha without using
alpha as a parameter. The assumptions isolate the two local certificate
properties; the application below discharges them for the fixed formula. -/
private theorem history_mem_limit_from_local_correctness
    (hSound : ∀ δ : V, IsLimitOrdinal δ →
      ∀ Y ∈ constructibleHierarchy δ, ∀ β ∈ constructibleHierarchy δ,
        evalInSet (constructibleHierarchy δ) ![Y,β] Empty.elim localConstructibleHierarchyFormula →
          IsOrdinal β ∧ Y = constructibleHierarchy β)
    (hComplete : ∀ δ : V, IsLimitOrdinal δ → ∀ β ∈ δ,
      constructibleHistory β ∈ constructibleHierarchy δ →
        evalInSet (constructibleHierarchy δ) ![constructibleHierarchy β,β]
          Empty.elim localConstructibleHierarchyFormula) :
    ∀ α : V, IsOrdinal α → ∀ δ : V, IsLimitOrdinal δ → α ∈ δ →
      constructibleHistory α ∈ constructibleHierarchy δ := by
  have hP : ℒₛₑₜ-predicate[V] (fun α : V ↦ ∀ δ : V, IsLimitOrdinal δ →
      α ∈ δ → constructibleHistory α ∈ constructibleHierarchy δ) := by
    definability
  have hAll : ∀ α : Ordinal V, ∀ δ : V, IsLimitOrdinal δ → α.val ∈ δ →
      constructibleHistory α.val ∈ constructibleHierarchy δ := by
    apply transfinite_induction
      (P := fun α : V ↦ ∀ δ : V, IsLimitOrdinal δ → α ∈ δ →
        constructibleHistory α ∈ constructibleHierarchy δ) hP
    intro α ih δ hδ hαδ
    letI := α.ordinal
    letI := hδ.1
    have hClosed := constructibleHierarchy_limit_godelClosed hδ
    by_cases hZero : α.val = 0
    · rw [hZero,constructibleHistory_zero]
      have hZeroδ := hδ.omega_subset 0 zero_mem_ω
      simpa only [zero_def] using
        (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr hZeroδ
    by_cases hSucc : ∃ β, α.val = succ β
    · obtain ⟨β,hEq⟩ := hSucc
      have hβα : β ∈ α.val := hEq.symm ▸ mem_succ_self β
      have hβOrd := α.ordinal.of_mem hβα
      have hβδ := hδ.1.transitive α.val hαδ β hβα
      have hHist := ih ⟨β,hβOrd⟩ (Ordinal.lt_def.mpr hβα) δ hδ hβδ
      rw [hEq,constructibleHistory_succ]
      exact hClosed.insert
        (hClosed.kpair (ordinal_subset_constructibleHierarchy hδ.1 β hβδ)
          (constructibleHierarchy_mem_of_mem hδ.1 hβδ)) hHist
    have hαLimit : IsLimitOrdinal α.val := ⟨α.ordinal,hZero,hSucc⟩
    have hEarlier : ∀ β ∈ α.val, constructibleHistory β ∈ constructibleHierarchy α.val :=
      fun β hβ ↦ ih ⟨β,α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) α.val hαLimit hβ
    have hLocalClosed := constructibleHierarchy_limit_godelClosed hαLimit
    have hSub : constructibleHistory α.val ⊆ constructibleHierarchy α.val := by
      intro p hp
      obtain ⟨β,hβ,rfl⟩ := mem_constructibleHistory.mp hp
      exact hLocalClosed.kpair
        (ordinal_subset_constructibleHierarchy α.ordinal β hβ)
        (constructibleHierarchy_mem_of_mem α.ordinal hβ)
    have hDef : constructibleHistory α.val ∈ definablePowerSet (constructibleHierarchy α.val) := by
      apply mem_definablePowerSet_of_evalInSet localConstructibleHistoryRowFormula ![]
        (fun i ↦ Fin.elim0 i) hSub
      intro p hp
      rw [evalInSet_localConstructibleHistoryRowFormula
        (constructibleHierarchy_isTransitive α.ordinal) hp]
      constructor
      · intro hHist
        obtain ⟨β,hβ,hPair⟩ := mem_constructibleHistory.mp hHist
        exact ⟨β,ordinal_subset_constructibleHierarchy α.ordinal β hβ,
          constructibleHierarchy β,constructibleHierarchy_mem_of_mem α.ordinal hβ,hPair,
          hComplete α.val hαLimit β hβ (hEarlier β hβ)⟩
      · rintro ⟨β,hβ,Y,hY,hPair,hStage⟩
        obtain ⟨hβOrd,hValue⟩ := hSound α.val hαLimit Y hY β hβ hStage
        have hβα := (ordinal_mem_constructibleHierarchy_iff α.ordinal hβOrd).mp hβ
        rw [hValue] at hPair
        exact mem_constructibleHistory.mpr ⟨β,hβα,hPair⟩
    have hNext : constructibleHistory α.val ∈ constructibleHierarchy (succ α.val) := by
      rw [constructibleHierarchy_succ α.ordinal]
      exact hDef
    exact constructibleHierarchy_mono (IsOrdinal.succ (α := α.val)) hδ.1
      (IsOrdinal.succ_subset_of_mem hαδ) _ hNext
  intro α hα δ hδ hαδ
  exact hAll ⟨α,hα⟩ δ hδ hαδ


/-- Every canonical earlier-stage history is a member of any later limit
constructible stage. This is native ordinal induction, including internal
nonstandard ordinals, not an external construction of finite histories. -/
theorem constructibleHistory_mem_constructibleHierarchy_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) :
    constructibleHistory α ∈ constructibleHierarchy δ := by
  apply history_mem_limit_from_local_correctness ?_ ?_ α (hδ.1.of_mem hαδ) δ hδ hαδ
  · intro γ hγ Y hY β hβ hEval
    obtain ⟨he,hc⟩ :=
      (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hγ.1)).mp
        (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hγ)
    exact evalInSet_localConstructibleHierarchyFormula_sound
      (constructibleHierarchy_isTransitive hγ.1) hc he ![Y,β]
      (Fin.cases hY (Fin.cases hβ (fun i ↦ Fin.elim0 i))) hEval
  · intro γ hγ β hβ hHistory
    obtain ⟨he,hc⟩ :=
      (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hγ.1)).mp
        (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hγ)
    exact (evalInSet_localConstructibleHierarchyFormula
      (constructibleHierarchy_isTransitive hγ.1) hc he ![constructibleHierarchy β,β]
      (Fin.cases (constructibleHierarchy_mem_of_mem hγ.1 hβ)
        (Fin.cases (ordinal_subset_constructibleHierarchy hγ.1 β hβ)
          (fun i ↦ Fin.elim0 i))) hHistory).mpr ⟨hγ.1.of_mem hβ,rfl⟩

/-- Explicit history closure is an adequate condition for exact local
hierarchy recognition. This theorem imposes no local ZF model structure. -/
theorem evalInSet_localConstructibleHierarchyFormula_of_historyClosed {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M)
    (hHistories : ∀ α ∈ M, IsOrdinal α → constructibleHistory α ∈ M)
    (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localConstructibleHierarchyFormula ↔
      IsOrdinal (w 1) ∧ w 0 = constructibleHierarchy (w 1) := by
  constructor
  · exact evalInSet_localConstructibleHierarchyFormula_sound hTrans hClosed hEmpty w hw
  · intro h
    exact (evalInSet_localConstructibleHierarchyFormula hTrans hClosed hEmpty w hw
      (hHistories (w 1) (hw 1) h.1)).mpr h

/-- A fixed actual hierarchy formula computes the original native L
stages correctly inside every limit L stage, including L_omega. No whole
omega hull, local ZF axioms, or object-level Choice is used. -/
theorem evalInSet_localConstructibleHierarchyFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (w : Fin 2 → V)
    (hw : ∀ i, w i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) w Empty.elim localConstructibleHierarchyFormula ↔
      IsOrdinal (w 1) ∧ w 0 = constructibleHierarchy (w 1) := by
  obtain ⟨he,hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  apply evalInSet_localConstructibleHierarchyFormula_of_historyClosed
    (constructibleHierarchy_isTransitive hδ.1) hc he ?_ w hw
  intro α hαM hα
  exact constructibleHistory_mem_constructibleHierarchy_limit hδ
    ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp hαM)

end LO.FirstOrder.SetTheory

