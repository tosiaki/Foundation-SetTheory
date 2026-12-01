module

public import Foundation.FirstOrder.SetTheory.BooleanUniverseZF
public import Foundation.FirstOrder.SetTheory.WellOrdering
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
import Mathlib.Tactic.FinCases

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Axiom of Choice, Well-Ordering, and `ZFC` in the Boolean-Valued Universe `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)`:
1. **`Σ₁` well-orderability of check names** (`sigmaOneWellOrderable`,
   `sigmaOneWellOrderable_isSigmaOneSyntactic`, `vbFormulaVal_sigmaOneWellOrderable_check`,
   `vbFormulaVal_isWellOrderable_check`): under `HasChoice V`, every set `X` admits a surjection
   (in fact bijection) from an ordinal `α`, which is a syntactic `Σ₁` property; by `Σ₁` upward
   absoluteness, every check name `X̌` satisfies both `sigmaOneWellOrderable` and
   `IsWellOrderable.dfn` with Boolean value `o`.
2. **Internal Kuratowski pairs and covering functions** (`vbKPair_satisfies_boundedKPair`,
   `vbSurjCover`, `vbSurjCover_satisfies_formula`, `vbSurjCover_isFunctionCovering`): in pure `ZF`,
   for every `x ∈ V^B`, the constant-`o` name `g = vbSurjCover o x` on
   `{vbKPair o (vbCheck o t) t | t ∈ domain x}` satisfies with Boolean value `o` that `g` is a
   function with domain `(domain x)̌` whose range contains `x`.
3. **Well-Ordering, Axiom of Choice, and `ZFC` in `V^B`** (`vbModels_wellOrdering`,
   `vbModels_choice`, `vbModels_AC`, `vbModels_ZFC`, `vb_sound_ZFC`): combining (1) and (2) under
   `HasChoice V`, every `x ∈ V^B` is covered by a function on a well-orderable set, hence `V^B`
   satisfies `Axiom.wellOrdering`, `Axiom.choice`, and full `𝗭𝗙𝗖`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Part 1: `Σ₁` Characterization of Well-Orderability and Check-Name Absoluteness -/

/-- A syntactic `Σ₁` formula characterizing well-orderability (surjection from an ordinal):
`∃ α, ∃ f, IsOrdinal α ∧ f ∈ X ^ α ∧ ∀ x ∈ X, ∃ β ∈ α, ⟨β, x⟩ₖ ∈ f`. -/
def sigmaOneWellOrderable : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ (∃⁰ (
    (Rew.bind ![#1] Empty.elim ▹ IsOrdinal.dfn) ⋏
    boundedFunctionGraph #0 #1 #2 ⋏
    membershipBall #2 (membershipBex #2 (boundedPairMemGraph #2 #0 #1))))

theorem sigmaOneWellOrderable_isSigmaOneSyntactic :
    IsSigmaOneSyntactic sigmaOneWellOrderable :=
  .exs (.exs (.bounded
    (.and (isOrdinal_membershipBounded.rew _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _)
        (.ball _ (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)))))))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_sigmaOneWellOrderable_iff (X : V) :
    V ⊧/![X] sigmaOneWellOrderable ↔
      ∃ α : V, IsOrdinal α ∧ ∃ f : V, f ∈ X ^ α ∧ ∀ x ∈ X, ∃ β ∈ α, ⟨β, x⟩ₖ ∈ f := by
  simp [sigmaOneWellOrderable, Semiformula.eval_rew, Function.comp_def, Empty.eq_elim,
    Matrix.constant_eq_singleton]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- In any model of `ZF`, `sigmaOneWellOrderable X` implies `IsWellOrderable X`. -/
theorem isWellOrderable_of_sigmaOneWellOrderable {X : V}
    (h : V ⊧/![X] sigmaOneWellOrderable) : IsWellOrderable X := by
  obtain ⟨α, hα, f, hf, hSurj⟩ := (eval_sigmaOneWellOrderable_iff X).mp h
  let L : V → V → Prop := fun x β ↦
    IsOrdinal β ∧ (β ∈ α ∧ ⟨β, x⟩ₖ ∈ f) ∧
    ∀ γ : V, IsOrdinal γ → (γ ∈ α ∧ ⟨γ, x⟩ₖ ∈ f) → β ⊆ γ
  have hL : ℒₛₑₜ-relation[V] L := by unfold L; definability
  letI := hL
  let h : V := {p ∈ X ×ˢ α ; L (kpair.π₁ p) (kpair.π₂ p)}
  have hhFun : h ∈ α ^ X := by
    apply mem_function.intro sep_subset
    intro x hx
    obtain ⟨β₀, hβ₀α, hβ₀f⟩ := hSurj x hx
    obtain ⟨β, hβOrd, ⟨hβα, hβf⟩, hLeast⟩ := exists_least_ordinal_of_exists
      (fun γ ↦ γ ∈ α ∧ ⟨γ, x⟩ₖ ∈ f) (by definability) ⟨β₀, hα.of_mem hβ₀α, hβ₀α, hβ₀f⟩
    refine ⟨β, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hβα⟩, ?_⟩, ?_⟩
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ⟨hβOrd, ⟨hβα, hβf⟩, hLeast⟩
    · intro β' hβ'
      have hL' : L x β' := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hβ').2
      exact subset_antisymm (hL'.2.2 β hβOrd ⟨hβα, hβf⟩) (hLeast β' hL'.1 hL'.2.1)
  have hhInj : Injective h := by
    intro x₁ x₂ β h₁ h₂
    have hL₁ : L x₁ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₁).2
    have hL₂ : L x₂ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₂).2
    exact (exists_unique_of_mem_function hf β hL₁.2.1.1).unique hL₁.2.1.2 hL₂.2.1.2
  exact isWellOrderable_of_cardLE_ordinal hα ⟨h, hhFun, hhInj⟩

/-- Under `HasChoice V`, every ground-model set `X` satisfies `sigmaOneWellOrderable`. -/
theorem eval_sigmaOneWellOrderable_of_hasChoice (hAC : HasChoice V) (X : V) :
    V ⊧/![X] sigmaOneWellOrderable := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction X
  obtain ⟨α, hα, f, hfFun, _, hfRan⟩ := exists_ordinal_bijection_of_power_choiceFunction hc
  refine (eval_sigmaOneWellOrderable_iff X).mpr ⟨α, hα, f, hfFun, ?_⟩
  intro x hx
  have hxRan : x ∈ range f := hfRan.symm ▸ hx
  obtain ⟨β, hβx⟩ := mem_range_iff.mp hxRan
  exact ⟨β, (mem_of_mem_functions hfFun hβx).1, hβx⟩

/-- Under `HasChoice V`, every check name `X̌` satisfies `sigmaOneWellOrderable` with Boolean value
`o` in `V^B` (by `Σ₁` upward absoluteness). -/
theorem vbFormulaVal_sigmaOneWellOrderable_check {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (X : V) :
    vbFormulaVal B j m c z o ![vbCheck o X] Empty.elim sigmaOneWellOrderable = o := by
  have hUp := sigmaOneWellOrderable_isSigmaOneSyntactic.vbFormulaVal_check_upward hComp
    ![X] Empty.elim (eval_sigmaOneWellOrderable_of_hasChoice hAC X)
  have h1 : (vbCheck o ∘ ![X]) = ![vbCheck o X] := by funext i; fin_cases i; rfl
  have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
  rwa [h1, hE] at hUp

/-- Under `HasChoice V`, every check name `X̌` satisfies `IsWellOrderable.dfn` with Boolean value
`o` in `V^B`. -/
theorem vbFormulaVal_isWellOrderable_check {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (X : V) :
    vbFormulaVal B j m c z o ![vbCheck o X] Empty.elim IsWellOrderable.dfn = o := by
  have hB := hComp.1
  have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := sigmaOneWellOrderable) (ψ := IsWellOrderable.dfn)
    (fun M _ _ hZF ↦ by
      haveI : M ⊧ₘ* 𝗭 := ModelsTheory.of_provably_subtheory M 𝗭 𝗭𝗙 hZF
      suffices H : ∀ Y : M, M ⊧/![Y] sigmaOneWellOrderable → IsWellOrderable Y by
        simpa [models_iff, allClosure_succ, Semiformula.eval_all, IsWellOrderable.defined.eval_iff] using H
      intro Y hY
      exact isWellOrderable_of_sigmaOneWellOrderable hY)
    (e := ![vbCheck o X]) (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB X)
  rw [vbFormulaVal_sigmaOneWellOrderable_check hComp hAC X] at hLe
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) (e := ![vbCheck o X])
      (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB X)
      (fun a ↦ Empty.elim a) IsWellOrderable.dfn) hLe

/-! ### Part 2: Internal Ordered Pairs (`vbKPair`) in `V^B` -/

/-- `vbPair o u v` satisfies `boundedDoubleton` with Boolean value `o`. -/
theorem vbPair_satisfies_boundedDoubleton {B j m c z o u v : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hu : InBooleanUniverse B u) (hv : InBooleanUniverse B v) :
    vbFormulaVal B j m c z o ![vbPair o u v, u, v] Empty.elim boundedDoubleton = o := by
  have hB := hComp.1
  have hpV := vbPair_inBooleanUniverse hB hu hv
  have he : ∀ i : Fin 3, InBooleanUniverse B ((![vbPair o u v, u, v] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i
    · exact hpV
    · exact hu
    · exact hv
  have hMemU : vbMemVal B j m c z u (vbPair o u v) = o := by
    rw [vbMemVal_vbPair hComp hu hv hu, vbEqVal_refl hComp hu,
      hB.join_comm hB.one_mem (vbEqVal_mem hComp hu hv), hB.join_one (vbEqVal_mem hComp hu hv)]
  have hMemV : vbMemVal B j m c z v (vbPair o u v) = o := by
    rw [vbMemVal_vbPair hComp hu hv hv, vbEqVal_refl hComp hv,
      hB.join_one (vbEqVal_mem hComp hv hu)]
  have hAll : vbFormulaVal B j m c z o ![vbPair o u v, u, v] Empty.elim
      (membershipBall #0
        (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #1] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #2])) = o := by
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he
      (fun a ↦ Empty.elim a) #0
      (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #1] ⋎
        Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #2])
    simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t ht
    have htPair : t ∈ doubleton u v := by
      simpa only [vbPair, domain_vbConstOne] using ht
    change ⟨o, j ‘ ⟨c ‘ ((vbPair o u v) ‘ t),
      j ‘ ⟨vbEqVal B j m c z t u, vbEqVal B j m c z t v⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rcases mem_doubleton_iff.mp htPair with rfl | rfl
    · rw [vbEqVal_refl hComp hu, hB.join_comm hB.one_mem (vbEqVal_mem hComp hu hv),
        hB.join_one (vbEqVal_mem hComp hu hv), hB.join_one (hB.compl_mem (vbVal_mem_carrier hpV ht))]
      exact hB.order_refl hB.one_mem
    · rw [vbEqVal_refl hComp hv, hB.join_one (vbEqVal_mem hComp hv hu),
        hB.join_one (hB.compl_mem (vbVal_mem_carrier hpV ht))]
      exact hB.order_refl hB.one_mem
  change m ‘ ⟨vbMemVal B j m c z u (vbPair o u v),
    m ‘ ⟨vbMemVal B j m c z v (vbPair o u v),
      vbFormulaVal B j m c z o ![vbPair o u v, u, v] Empty.elim
        (membershipBall #0
          (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #1] ⋎
            Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #2]))⟩ₖ⟩ₖ = o
  rw [hMemU, hMemV, hAll, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]

private theorem vbFormulaVal_boundedDoubletonGraph {B j m c z o : V} {n : ℕ}
    (e : Fin n → V) (u x y : Semiterm ℒₛₑₜ Empty n) :
    vbFormulaVal B j m c z o e Empty.elim (boundedDoubletonGraph u x y) =
      vbFormulaVal B j m c z o
        ![u.valm V e Empty.elim, x.valm V e Empty.elim, y.valm V e Empty.elim]
        Empty.elim boundedDoubleton := by
  simp only [boundedDoubleton, boundedDoubletonGraph, membershipBall,
    vbFormulaVal_and, vbFormulaVal_rel_mem, vbFormulaVal_all, vbFormulaVal_or,
    vbFormulaVal_nrel_mem, vbFormulaVal_rel_eq, Semiterm.val_bvar, Semiterm.val_bShift,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- `vbKPair o a b` satisfies `boundedKPair` with Boolean value `o`. -/
theorem vbKPair_satisfies_boundedKPair {B j m c z o a b : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (ha : InBooleanUniverse B a) (hb : InBooleanUniverse B b) :
    vbFormulaVal B j m c z o ![vbKPair o a b, a, b] Empty.elim boundedKPair = o := by
  have hB := hComp.1
  let s := vbSingleton o a
  let t := vbPair o a b
  let p := vbKPair o a b
  have hsV : InBooleanUniverse B s := vbSingleton_inBooleanUniverse hB ha
  have htV : InBooleanUniverse B t := vbPair_inBooleanUniverse hB ha hb
  have hpV : InBooleanUniverse B p := vbKPair_inBooleanUniverse hB ha hb
  have he3 : ∀ i : Fin 3, InBooleanUniverse B ((![p, a, b] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i
    · exact hpV
    · exact ha
    · exact hb
  have hJoin1 := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he3
    (fun a ↦ Empty.elim a) #0
    (membershipBex (Rew.bShift #0)
      (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
        (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
          boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0)))
  simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hJoin1
  change vbFormulaVal B j m c z o ![p, a, b] Empty.elim (boundedKPairGraph #0 #1 #2) = o
  have hsDom : s ∈ domain p := by
    change s ∈ domain (vbConstOne o (doubleton s t))
    rw [domain_vbConstOne]
    exact mem_doubleton_iff.mpr (Or.inl rfl)
  have htDom : t ∈ domain p := by
    change t ∈ domain (vbConstOne o (doubleton s t))
    rw [domain_vbConstOne]
    exact mem_doubleton_iff.mpr (Or.inr rfl)
  have hps : p ‘ s = o := vbConstOne_apply (mem_doubleton_iff.mpr (Or.inl rfl))
  have hpt : p ‘ t = o := vbConstOne_apply (mem_doubleton_iff.mpr (Or.inr rfl))
  have hStep1 := hJoin1.2.1 s hsDom
  dsimp only at hStep1
  rw [hps] at hStep1
  have he4 : ∀ i : Fin 4, InBooleanUniverse B ((s :> ![p, a, b]) i) := fun i ↦ Fin.cases hsV he3 i
  have hJoin2 := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he4
    (fun a ↦ Empty.elim a) (Rew.bShift #0)
    (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
      (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
        boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0))
  have hShift0 : (Rew.bShift (#0 : Semiterm ℒₛₑₜ Empty 3)).valm V (s :> ![p, a, b]) Empty.elim = p := by
    simp
  rw [hShift0] at hJoin2
  have hStep2 := hJoin2.2.1 t htDom
  dsimp only at hStep2
  rw [hpt] at hStep2
  -- Evaluate the three conjuncts at `(t :> s :> ![p, a, b])`:
  have hC1 : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1))) = o := by
    rw [boundedSingletonGraph, vbFormulaVal_boundedDoubletonGraph]
    exact vbPair_satisfies_boundedDoubleton hComp ha ha
  have hC2 : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2))) = o := by
    rw [vbFormulaVal_boundedDoubletonGraph]
    exact vbPair_satisfies_boundedDoubleton hComp ha hb
  have hC3 : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0) = o := by
    rw [vbFormulaVal_boundedDoubletonGraph]
    exact vbPair_satisfies_boundedDoubleton hComp hsV htV
  have hBodyOne : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
        (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
          boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0)) = o := by
    rw [vbFormulaVal_and, vbFormulaVal_and, hC1, hC2, hC3,
      hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]
  rw [hBodyOne, hB.meet_self hB.one_mem] at hStep2
  have hInnerOne : vbFormulaVal B j m c z o (s :> ![p, a, b]) Empty.elim
      (membershipBex (Rew.bShift #0)
        (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
          (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
            boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0))) = o :=
    hB.eq_one_of_one_le hJoin2.1 hStep2
  rw [hInnerOne, hB.meet_self hB.one_mem] at hStep1
  exact hB.eq_one_of_one_le hJoin1.1 hStep1

/-- Injectivity of `boundedKPair` in `V^B`: for any `a, b, u, v ∈ V^B`,
`⟦boundedKPair (vbKPair o a b) u v⟧^{V^B} ≤_B ‖a = u‖ ∧ ‖b = v‖`. -/
theorem vbBoundedKPair_vbKPair_le {B j m c z o a b u v : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (ha : InBooleanUniverse B a) (hb : InBooleanUniverse B b)
    (hu : InBooleanUniverse B u) (hv : InBooleanUniverse B v) :
    ⟨vbFormulaVal B j m c z o ![vbKPair o a b, u, v] Empty.elim boundedKPair,
     m ‘ ⟨vbEqVal B j m c z a u, vbEqVal B j m c z b v⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  let p := vbKPair o a b
  have hpV : InBooleanUniverse B p := vbKPair_inBooleanUniverse hB ha hb
  let φL : Semisentence ℒₛₑₜ 5 := “p a b u v. !boundedKPair p a b ∧ !boundedKPair p u v”
  let φR : Semisentence ℒₛₑₜ 5 := “p a b u v. a = u ∧ b = v”
  have he5 : ∀ i : Fin 5, InBooleanUniverse B ((![p, a, b, u, v] : Fin 5 → V) i) := fun i ↦ by
    fin_cases i
    · exact hpV
    · exact ha
    · exact hb
    · exact hu
    · exact hv
  have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := φL) (ψ := φR)
    (fun M _ _ hZF ↦ by
      haveI : M ⊧ₘ* 𝗭 := ModelsTheory.of_provably_subtheory M 𝗭 𝗭𝗙 hZF
      suffices H : ∀ p a b u v : M,
          (M ⊧/![p, a, b] boundedKPair ∧ M ⊧/![p, u, v] boundedKPair) → a = u ∧ b = v by
        simp [models_iff, φL, φR, allClosure_succ, Semiformula.eval_all,
          Matrix.constant_eq_singleton, Matrix.comp_vecCons']
      intro p a b u v ⟨h1, h2⟩
      have h1' : p = ⟨a, b⟩ₖ := (eval_boundedKPairGraph_iff #0 #1 #2 ![p, a, b] Empty.elim).mp h1
      have h2' : p = ⟨u, v⟩ₖ := (eval_boundedKPairGraph_iff #0 #1 #2 ![p, u, v] Empty.elim).mp h2
      exact kpair_inj (h1'.symm.trans h2'))
    he5
  have hLhsEq : vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim φL =
      vbFormulaVal B j m c z o ![p, u, v] Empty.elim boundedKPair := by
    have h1 : vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim
        (boundedKPair ⇜ ![#0, #1, #2]) = o := by
      rw [vbFormulaVal_substs]
      have hVec : (fun i : Fin 3 ↦ ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 5) i).valm V
          ![p, a, b, u, v] Empty.elim) = ![p, a, b] := by
        funext i; fin_cases i <;> rfl
      rw [hVec]
      exact vbKPair_satisfies_boundedKPair hComp ha hb
    have h2 : vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim
        (boundedKPair ⇜ ![#0, #3, #4]) =
        vbFormulaVal B j m c z o ![p, u, v] Empty.elim boundedKPair := by
      rw [vbFormulaVal_substs]
      congr 1
      funext i; fin_cases i <;> rfl
    change m ‘ ⟨vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim (boundedKPair ⇜ ![#0, #1, #2]),
      vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim (boundedKPair ⇜ ![#0, #3, #4])⟩ₖ = _
    rw [h1, h2]
    have hValB := vbFormulaVal_mem hComp (ε := Empty.elim) (e := ![p, u, v])
      (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) boundedKPair
    rw [hB.meet_comm hB.one_mem hValB, hB.meet_one hValB]
  rw [hLhsEq] at hLe
  exact hLe

/-! ### Part 3: The Covering Function `vbSurjCover o x` on `(domain x)̌` -/

/-- The domain `{vbKPair o (vbCheck o t) t | t ∈ domain x}` of the canonical covering function
for `x ∈ V^B`. -/
noncomputable def vbSurjCoverDomain (o x : V) : V :=
  letI := vbCheck.definable o
  repl (domain x) (fun t p ↦ p = vbKPair o (vbCheck o t) t) (by definability)
    (fun t ↦ ⟨vbKPair o (vbCheck o t) t, rfl, fun _ h ↦ h⟩)

theorem mem_vbSurjCoverDomain_iff {o x p : V} :
    p ∈ vbSurjCoverDomain o x ↔ ∃ t ∈ domain x, p = vbKPair o (vbCheck o t) t := by
  simp [vbSurjCoverDomain]

/-- The canonical covering function `g ∈ V^B`: constant-`o` on
`{vbKPair o (vbCheck o t) t | t ∈ domain x}`. -/
noncomputable def vbSurjCover (o x : V) : V :=
  vbConstOne o (vbSurjCoverDomain o x)

theorem vbSurjCover_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbSurjCover o x) :=
  vbConstOne_inBooleanUniverse hB (fun p hp ↦ by
    obtain ⟨t, ht, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hp
    exact vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB t)
      (inBooleanUniverse_of_mem_domain hx ht))

/-- Explicit first-order formula asserting that `g` is a function on `W` whose range contains `x`. -/
def vbIsSurjCoverFormula : Semisentence ℒₛₑₜ 3 :=
  “g W x.
    (∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v) ∧
    (∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v) ∧
    (∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂) ∧
    (∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y)”

/-- Standard set-theoretic phrasing using `IsFunction.dfn`, `domain.dfn`, and `range.dfn`:
`IsFunction g ∧ domain g = W ∧ x ⊆ range g`. -/
def vbIsFunctionCovering : Semisentence ℒₛₑₜ 3 :=
  f“g W x. !IsFunction.dfn g ∧ !domain.dfn g = W ∧ x ⊆ !range.dfn g”

/-- For every `x ∈ V^B`, `vbSurjCover o x` satisfies `vbIsSurjCoverFormula` on
`((domain x)̌, x)` with Boolean value `o` (pure `ZF`). -/
theorem vbSurjCover_satisfies_formula {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbFormulaVal B j m c z o ![vbSurjCover o x, vbCheck o (domain x), x] Empty.elim
      vbIsSurjCoverFormula = o := by
  have hB := hComp.1
  let g := vbSurjCover o x
  let W := vbCheck o (domain x)
  have hgV : InBooleanUniverse B g := vbSurjCover_inBooleanUniverse hB hx
  have hWV : InBooleanUniverse B W := vbCheck_inBooleanUniverse hB (domain x)
  have he3 : ∀ i : Fin 3, InBooleanUniverse B ((![g, W, x] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i
    · exact hgV
    · exact hWV
    · exact hx
  -- Conjunct 1: `∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v`
  have hC1 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3) = o := by
    let body1 : Semisentence ℒₛₑₜ 4 := “p g W x. ∃ u ∈ W, ∃ v, !boundedKPair p u v”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #0 body1
    simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #0 body1) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro p hp
    have hpG : p ∈ vbSurjCoverDomain o x := by
      simpa only [g, vbSurjCover, domain_vbConstOne] using hp
    obtain ⟨t, ht, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hpG
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have htCV := vbCheck_inBooleanUniverse hB t
    have hpV := vbKPair_inBooleanUniverse hB htCV htV
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((vbKPair o (vbCheck o t) t :> ![g, W, x]) i) :=
      fun i ↦ Fin.cases hpV he3 i
    have hBodyOne : vbFormulaVal B j m c z o (vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim
        body1 = o := by
      let body1a : Semisentence ℒₛₑₜ 5 := “u p g W x. ∃ v, !boundedKPair p u v”
      have hJoinW := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he4
        (fun a ↦ Empty.elim a) #2 body1a
      have hValW : (#2 : Semiterm ℒₛₑₜ Empty 4).valm V
          (vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim = W := rfl
      rw [hValW] at hJoinW
      have huDom : vbCheck o t ∈ domain W := mem_domain_vbCheck_iff.mpr ⟨t, ht, rfl⟩
      have hInstW := hJoinW.2.1 (vbCheck o t) huDom
      dsimp only at hInstW
      rw [vbCheck_apply huDom] at hInstW
      have he5 : ∀ i : Fin 5, InBooleanUniverse B
          ((vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases htCV he4 i
      have hInstV := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) he5 (fun a ↦ Empty.elim a)
        (“v u p g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6) htV
      have hPairOne : vbFormulaVal B j m c z o
          (t :> vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim
          (“v u p g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6) = o := by
        change vbFormulaVal B j m c z o
          (t :> vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim
          (boundedKPair ⇜ ![#2, #1, #0]) = o
        rw [vbFormulaVal_substs]
        have hVec : (fun i : Fin 3 ↦ ((![#2, #1, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i).valm V
            (t :> vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim) =
            ![vbKPair o (vbCheck o t) t, vbCheck o t, t] := by
          funext i; fin_cases i <;> rfl
        rw [hVec]
        exact vbKPair_satisfies_boundedKPair hComp htCV htV
      rw [hPairOne] at hInstV
      have hExVOne : vbFormulaVal B j m c z o
          (vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim body1a = o :=
        hB.eq_one_of_one_le
          (vbFormulaVal_mem hComp (ε := Empty.elim) he5 (fun a ↦ Empty.elim a) body1a) hInstV
      rw [hExVOne, hB.meet_self hB.one_mem] at hInstW
      exact hB.eq_one_of_one_le hJoinW.1 hInstW
    dsimp only
    rw [hBodyOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hgV hp))]
    exact hB.order_refl hB.one_mem
  -- Conjunct 2: `∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v`
  have hC2 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3) = o := by
    let body2 : Semisentence ℒₛₑₜ 4 := “u g W x. ∃ v, ∃ p ∈ g, !boundedKPair p u v”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #1 body2
    simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #1 body2) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_domain_vbCheck_iff.mp hu
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have htCV := vbCheck_inBooleanUniverse hB t
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((vbCheck o t :> ![g, W, x]) i) :=
      fun i ↦ Fin.cases htCV he3 i
    have hBodyOne : vbFormulaVal B j m c z o (vbCheck o t :> ![g, W, x]) Empty.elim body2 = o := by
      let body2a : Semisentence ℒₛₑₜ 5 := “v u g W x. ∃ p ∈ g, !boundedKPair p u v”
      have hInstV := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) he4 (fun a ↦ Empty.elim a)
        body2a htV
      have he5 : ∀ i : Fin 5, InBooleanUniverse B ((t :> vbCheck o t :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases htV he4 i
      have hJoinG := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he5
        (fun a ↦ Empty.elim a) #2 (“p v u g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6)
      have hValG : (#2 : Semiterm ℒₛₑₜ Empty 5).valm V
          (t :> vbCheck o t :> ![g, W, x]) Empty.elim = g := rfl
      rw [hValG] at hJoinG
      have hpMem : vbKPair o (vbCheck o t) t ∈ vbSurjCoverDomain o x :=
        mem_vbSurjCoverDomain_iff.mpr ⟨t, ht, rfl⟩
      have hpDom : vbKPair o (vbCheck o t) t ∈ domain g := by
        simpa only [g, vbSurjCover, domain_vbConstOne] using hpMem
      have hInstG := hJoinG.2.1 (vbKPair o (vbCheck o t) t) hpDom
      dsimp only at hInstG
      have hgApply : g ‘ (vbKPair o (vbCheck o t) t) = o := vbConstOne_apply hpMem
      rw [hgApply] at hInstG
      have hPairOne : vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> t :> vbCheck o t :> ![g, W, x]) Empty.elim
          (“p v u g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6) = o := by
        change vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> t :> vbCheck o t :> ![g, W, x]) Empty.elim
          (boundedKPair ⇜ ![#0, #2, #1]) = o
        rw [vbFormulaVal_substs]
        have hVec : (fun i : Fin 3 ↦ ((![#0, #2, #1] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i).valm V
            (vbKPair o (vbCheck o t) t :> t :> vbCheck o t :> ![g, W, x]) Empty.elim) =
            ![vbKPair o (vbCheck o t) t, vbCheck o t, t] := by
          funext i; fin_cases i <;> rfl
        rw [hVec]
        exact vbKPair_satisfies_boundedKPair hComp htCV htV
      rw [hPairOne, hB.meet_self hB.one_mem] at hInstG
      have hInnerOne : vbFormulaVal B j m c z o (t :> vbCheck o t :> ![g, W, x]) Empty.elim
          body2a = o := hB.eq_one_of_one_le hJoinG.1 hInstG
      rw [hInnerOne] at hInstV
      exact hB.eq_one_of_one_le
        (vbFormulaVal_mem hComp (ε := Empty.elim) he4 (fun a ↦ Empty.elim a) body2) hInstV
    dsimp only
    rw [hBodyOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hWV hu))]
    exact hB.order_refl hB.one_mem
  -- Conjunct 3: `∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂`
  have hC3 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂,
        !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂” : Semisentence ℒₛₑₜ 3) = o := by
    let body3a : Semisentence ℒₛₑₜ 4 :=
      “p₁ g W x. ∀ p₂ ∈ g, ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂”
    have hMeet1 := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #0 body3a
    simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet1
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #0 body3a) = o
    apply hB.eq_one_of_one_le hMeet1.1
    apply hMeet1.2.2 o hB.one_mem
    intro p₁ hp₁
    have hp₁G : p₁ ∈ vbSurjCoverDomain o x := by
      simpa only [g, vbSurjCover, domain_vbConstOne] using hp₁
    obtain ⟨t₁, ht₁, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hp₁G
    have ht₁V := inBooleanUniverse_of_mem_domain hx ht₁
    have ht₁CV := vbCheck_inBooleanUniverse hB t₁
    have hp₁V := vbKPair_inBooleanUniverse hB ht₁CV ht₁V
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
      fun i ↦ Fin.cases hp₁V he3 i
    have hMidOne : vbFormulaVal B j m c z o (vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
        body3a = o := by
      let body3b : Semisentence ℒₛₑₜ 5 :=
        “p₂ p₁ g W x. ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂”
      have hMeet2 := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he4
        (fun a ↦ Empty.elim a) #1 body3b
      have hValG : (#1 : Semiterm ℒₛₑₜ Empty 4).valm V
          (vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim = g := rfl
      rw [hValG] at hMeet2
      apply hB.eq_one_of_one_le hMeet2.1
      apply hMeet2.2.2 o hB.one_mem
      intro p₂ hp₂
      have hp₂G : p₂ ∈ vbSurjCoverDomain o x := by
        simpa only [g, vbSurjCover, domain_vbConstOne] using hp₂
      obtain ⟨t₂, ht₂, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hp₂G
      have ht₂V := inBooleanUniverse_of_mem_domain hx ht₂
      have ht₂CV := vbCheck_inBooleanUniverse hB t₂
      have hp₂V := vbKPair_inBooleanUniverse hB ht₂CV ht₂V
      have he5 : ∀ i : Fin 5, InBooleanUniverse B
          ((vbKPair o (vbCheck o t₂) t₂ :> vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases hp₂V he4 i
      have hInnerOne : vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t₂) t₂ :> vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
          body3b = o := by
        rw [vbFormulaVal_all_eq_one_iff hComp he5 (fun a ↦ Empty.elim a)]
        intro u hu
        have he6 : ∀ i : Fin 6, InBooleanUniverse B
            ((u :> vbKPair o (vbCheck o t₂) t₂ :> vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
          fun i ↦ Fin.cases hu he5 i
        rw [vbFormulaVal_all_eq_one_iff hComp he6 (fun a ↦ Empty.elim a)]
        intro v₁ hv₁
        have he7 : ∀ i : Fin 7, InBooleanUniverse B
            ((v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
          fun i ↦ Fin.cases hv₁ he6 i
        rw [vbFormulaVal_all_eq_one_iff hComp he7 (fun a ↦ Empty.elim a)]
        intro v₂ hv₂
        have he8 : ∀ i : Fin 8, InBooleanUniverse B
            ((v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
          fun i ↦ Fin.cases hv₂ he7 i
        rw [vbFormulaVal_imp_eq_one_iff hComp he8 (fun a ↦ Empty.elim a)]
        have hK1 : vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#4, #2, #1]) =
            vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁] Empty.elim
              boundedKPair := by
          rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i <;> rfl
        have hK2 : vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#3, #2, #0]) =
            vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₂) t₂, u, v₂] Empty.elim
              boundedKPair := by
          rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i <;> rfl
        change ⟨m ‘ ⟨vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#4, #2, #1]),
          vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#3, #2, #0])⟩ₖ,
          vbEqVal B j m c z v₁ v₂⟩ₖ ∈ booleanOrder B m c z
        rw [hK1, hK2]
        have hLe1 := vbBoundedKPair_vbKPair_le hComp ht₁CV ht₁V hu hv₁
        have hLe2 := vbBoundedKPair_vbKPair_le hComp ht₂CV ht₂V hu hv₂
        have hKB1 := vbFormulaVal_mem hComp (ε := Empty.elim)
          (e := ![vbKPair o (vbCheck o t₁) t₁, u, v₁])
          (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) boundedKPair
        have hKB2 := vbFormulaVal_mem hComp (ε := Empty.elim)
          (e := ![vbKPair o (vbCheck o t₂) t₂, u, v₂])
          (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) boundedKPair
        have hE1u := vbEqVal_mem hComp ht₁CV hu
        have hE2u := vbEqVal_mem hComp ht₂CV hu
        have hEt1v1 := vbEqVal_mem hComp ht₁V hv₁
        have hEt2v2 := vbEqVal_mem hComp ht₂V hv₂
        have hEv1v2 := vbEqVal_mem hComp hv₁ hv₂
        by_cases htEq : t₁ = t₂
        · subst htEq
          have hStep1 : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁]
                Empty.elim boundedKPair,
              vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₂]
                Empty.elim boundedKPair⟩ₖ,
              m ‘ ⟨vbEqVal B j m c z v₁ t₁, vbEqVal B j m c z t₁ v₂⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
            rw [vbEqVal_symm hComp hv₁ ht₁V]
            exact hB.meet_mono hKB1 hEt1v1 hKB2 hEt2v2
              (hB.order_trans hKB1 (hB.meet_mem hE1u hEt1v1) hEt1v1 hLe1
                (hB.meet_le_right hE1u hEt1v1))
              (hB.order_trans hKB2 (hB.meet_mem hE2u hEt2v2) hEt2v2 hLe2
                (hB.meet_le_right hE2u hEt2v2))
          exact hB.order_trans (hB.meet_mem hKB1 hKB2)
            (hB.meet_mem (vbEqVal_mem hComp hv₁ ht₁V) hEt2v2) hEv1v2 hStep1
            (vbEqVal_trans hComp hv₁ ht₁V hv₂)
        · have hStep1 : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁]
                Empty.elim boundedKPair,
              vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₂) t₂, u, v₂]
                Empty.elim boundedKPair⟩ₖ,
              m ‘ ⟨vbEqVal B j m c z (vbCheck o t₁) u,
                   vbEqVal B j m c z u (vbCheck o t₂)⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
            rw [vbEqVal_symm hComp hu ht₂CV]
            exact hB.meet_mono hKB1 hE1u hKB2 hE2u
              (hB.order_trans hKB1 (hB.meet_mem hE1u hEt1v1) hE1u hLe1
                (hB.meet_le_left hE1u hEt1v1))
              (hB.order_trans hKB2 (hB.meet_mem hE2u hEt2v2) hE2u hLe2
                (hB.meet_le_left hE2u hEt2v2))
          have hToZ : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁]
                Empty.elim boundedKPair,
              vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₂) t₂, u, v₂]
                Empty.elim boundedKPair⟩ₖ, z⟩ₖ ∈ booleanOrder B m c z := by
            have hTr := vbEqVal_trans hComp ht₁CV hu ht₂CV
            rw [vbEqVal_vbCheck_of_ne hComp htEq] at hTr
            exact hB.order_trans (hB.meet_mem hKB1 hKB2)
              (hB.meet_mem hE1u (vbEqVal_mem hComp hu ht₂CV)) hB.zero_mem hStep1 hTr
          exact hB.order_trans (hB.meet_mem hKB1 hKB2) hB.zero_mem hEv1v2 hToZ (hB.zero_le hEv1v2)
      dsimp only
      rw [hInnerOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hgV hp₂))]
      exact hB.order_refl hB.one_mem
    dsimp only
    rw [hMidOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hgV hp₁))]
    exact hB.order_refl hB.one_mem
  -- Conjunct 4: `∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y`
  have hC4 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y” : Semisentence ℒₛₑₜ 3) = o := by
    let body4 : Semisentence ℒₛₑₜ 4 := “y g W x. ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #2 body4
    have hValX : (#2 : Semiterm ℒₛₑₜ Empty 3).valm V ![g, W, x] Empty.elim = x := rfl
    rw [hValX] at hMeet
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #2 body4) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have htCV := vbCheck_inBooleanUniverse hB t
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((t :> ![g, W, x]) i) := fun i ↦ Fin.cases htV he3 i
    have hBodyOne : vbFormulaVal B j m c z o (t :> ![g, W, x]) Empty.elim body4 = o := by
      let body4a : Semisentence ℒₛₑₜ 5 := “u y g W x. ∃ p ∈ g, !boundedKPair p u y”
      have hJoinW := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he4
        (fun a ↦ Empty.elim a) #2 body4a
      have hValW : (#2 : Semiterm ℒₛₑₜ Empty 4).valm V (t :> ![g, W, x]) Empty.elim = W := rfl
      rw [hValW] at hJoinW
      have huDom : vbCheck o t ∈ domain W := mem_domain_vbCheck_iff.mpr ⟨t, ht, rfl⟩
      have hInstW := hJoinW.2.1 (vbCheck o t) huDom
      dsimp only at hInstW
      rw [vbCheck_apply huDom] at hInstW
      have he5 : ∀ i : Fin 5, InBooleanUniverse B ((vbCheck o t :> t :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases htCV he4 i
      have hJoinG := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he5
        (fun a ↦ Empty.elim a) #2 (“p u y g W x. !boundedKPair p u y” : Semisentence ℒₛₑₜ 6)
      have hValG : (#2 : Semiterm ℒₛₑₜ Empty 5).valm V (vbCheck o t :> t :> ![g, W, x]) Empty.elim =
          g := rfl
      rw [hValG] at hJoinG
      have hpMem : vbKPair o (vbCheck o t) t ∈ vbSurjCoverDomain o x :=
        mem_vbSurjCoverDomain_iff.mpr ⟨t, ht, rfl⟩
      have hpDom : vbKPair o (vbCheck o t) t ∈ domain g := by
        simpa only [g, vbSurjCover, domain_vbConstOne] using hpMem
      have hInstG := hJoinG.2.1 (vbKPair o (vbCheck o t) t) hpDom
      dsimp only at hInstG
      have hgApply : g ‘ (vbKPair o (vbCheck o t) t) = o := vbConstOne_apply hpMem
      rw [hgApply] at hInstG
      have hPairOne : vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> vbCheck o t :> t :> ![g, W, x]) Empty.elim
          (“p u y g W x. !boundedKPair p u y” : Semisentence ℒₛₑₜ 6) = o := by
        change vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> vbCheck o t :> t :> ![g, W, x]) Empty.elim
          (boundedKPair ⇜ ![#0, #1, #2]) = o
        rw [vbFormulaVal_substs]
        have hVec : (fun i : Fin 3 ↦ ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i).valm V
            (vbKPair o (vbCheck o t) t :> vbCheck o t :> t :> ![g, W, x]) Empty.elim) =
            ![vbKPair o (vbCheck o t) t, vbCheck o t, t] := by
          funext i; fin_cases i <;> rfl
        rw [hVec]
        exact vbKPair_satisfies_boundedKPair hComp htCV htV
      rw [hPairOne, hB.meet_self hB.one_mem] at hInstG
      have hInnerOne : vbFormulaVal B j m c z o (vbCheck o t :> t :> ![g, W, x]) Empty.elim
          body4a = o := hB.eq_one_of_one_le hJoinG.1 hInstG
      rw [hInnerOne, hB.meet_self hB.one_mem] at hInstW
      exact hB.eq_one_of_one_le hJoinW.1 hInstW
    dsimp only
    rw [hBodyOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hx ht))]
    exact hB.order_refl hB.one_mem
  change m ‘ ⟨vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3),
    m ‘ ⟨vbFormulaVal B j m c z o ![g, W, x] Empty.elim
        (“g W x. ∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3),
      m ‘ ⟨vbFormulaVal B j m c z o ![g, W, x] Empty.elim
          (“g W x. ∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂,
            !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂” : Semisentence ℒₛₑₜ 3),
        vbFormulaVal B j m c z o ![g, W, x] Empty.elim
          (“g W x. ∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y” : Semisentence ℒₛₑₜ 3)⟩ₖ⟩ₖ⟩ₖ = o
  rw [hC1, hC2, hC3, hC4, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- In any model of `Z`, `vbIsSurjCoverFormula g W x` implies
`IsFunction g ∧ domain g = W ∧ x ⊆ range g`. -/
theorem isFunctionCovering_of_surjCoverFormula {g W x : V}
    (h : V ⊧/![g, W, x] vbIsSurjCoverFormula) :
    IsFunction g ∧ domain g = W ∧ x ⊆ range g := by
  have hUnfold :
      (∀ p ∈ g, ∃ u ∈ W, ∃ v : V, p = ⟨u, v⟩ₖ) ∧
      (∀ u ∈ W, ∃ v : V, ∃ p ∈ g, p = ⟨u, v⟩ₖ) ∧
      (∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂ : V, p₁ = ⟨u, v₁⟩ₖ ∧ p₂ = ⟨u, v₂⟩ₖ → v₁ = v₂) ∧
      (∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, p = ⟨u, y⟩ₖ) := by
    simpa [vbIsSurjCoverFormula, eval_boundedKPairGraph_iff, boundedKPair,
      Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using h
  obtain ⟨hRows, hTot, hUniq, hCov⟩ := hUnfold
  have hSub : g ⊆ W ×ˢ range g := by
    intro p hp
    obtain ⟨u, huW, v, rfl⟩ := hRows p hp
    exact kpair_mem_iff.mpr ⟨huW, mem_range_of_kpair_mem hp⟩
  have hgMem : g ∈ (range g) ^ W := by
    apply mem_function.intro hSub
    intro u huW
    obtain ⟨v, p, hpG, rfl⟩ := hTot u huW
    refine ⟨v, hpG, ?_⟩
    intro v' hv'
    exact hUniq ⟨u, v'⟩ₖ hv' ⟨u, v⟩ₖ hpG u v' v ⟨rfl, rfl⟩
  refine ⟨⟨W, range g, hgMem⟩, domain_eq_of_mem_function hgMem, ?_⟩
  intro y hy
  obtain ⟨u, _, p, hpG, rfl⟩ := hCov y hy
  exact mem_range_of_kpair_mem hpG

/-- For every `x ∈ V^B`, the Boolean truth value of
`IsFunction g ∧ domain g = (domain x)̌ ∧ x ⊆ range g` at `g = vbSurjCover o x` equals `o`
(pure `ZF`). -/
theorem vbSurjCover_isFunctionCovering {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbFormulaVal B j m c z o ![vbSurjCover o x, vbCheck o (domain x), x] Empty.elim
      vbIsFunctionCovering = o := by
  have hB := hComp.1
  have he3 : ∀ i : Fin 3,
      InBooleanUniverse B ((![vbSurjCover o x, vbCheck o (domain x), x] : Fin 3 → V) i) := by
    intro i
    fin_cases i
    · exact vbSurjCover_inBooleanUniverse hB hx
    · exact vbCheck_inBooleanUniverse hB (domain x)
    · exact hx
  have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := vbIsSurjCoverFormula) (ψ := vbIsFunctionCovering)
    (fun M _ _ hZF ↦ by
      haveI : M ⊧ₘ* 𝗭 := ModelsTheory.of_provably_subtheory M 𝗭 𝗭𝗙 hZF
      suffices H : ∀ x W g : M, M ⊧/![g, W, x] vbIsSurjCoverFormula →
          IsFunction g ∧ domain g = W ∧ x ⊆ range g by
        simpa [models_iff, vbIsFunctionCovering, allClosure_succ, Semiformula.eval_all,
          Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using H
      intro x W g hCov
      exact isFunctionCovering_of_surjCoverFormula hCov)
    he3
  rw [vbSurjCover_satisfies_formula hComp hx] at hLe
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) he3 (fun a ↦ Empty.elim a) vbIsFunctionCovering) hLe

/-! ### Part 4: Well-Ordering, Axiom of Choice, and `ZFC` in `V^B` -/

/-- Auxiliary sentence asserting that every set `x` is covered by a function on a
`sigmaOneWellOrderable` set `W`. -/
def Axiom.coveredBySigmaOneWellOrderable : Sentence ℒₛₑₜ :=
  “∀ x, ∃ W, !sigmaOneWellOrderable W ∧ ∃ g, !vbIsSurjCoverFormula g W x”

theorem vbModels_coveredBySigmaOneWellOrderable {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsSentence B j m c z o Axiom.coveredBySigmaOneWellOrderable := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.coveredBySigmaOneWellOrderable
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  let W := vbCheck o (domain x)
  let g := vbSurjCover o x
  have hWV : InBooleanUniverse B W := vbCheck_inBooleanUniverse hB (domain x)
  have hgV : InBooleanUniverse B g := vbSurjCover_inBooleanUniverse hB hx
  have hInstW := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
    (“W x. !sigmaOneWellOrderable W ∧ ∃ g, !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 2) hWV
  have hWx : ∀ i : Fin 2, InBooleanUniverse B ((W :> x :> ![]) i) := fun i ↦ Fin.cases hWV hx1 i
  have hLeft : vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (“W x. !sigmaOneWellOrderable W” : Semisentence ℒₛₑₜ 2) = o := by
    change vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (sigmaOneWellOrderable ⇜ ![#0]) = o
    rw [vbFormulaVal_substs]
    have hVec : (fun i : Fin 1 ↦ ((![#0] : Fin 1 → Semiterm ℒₛₑₜ Empty 2) i).valm V
        (W :> x :> ![]) Empty.elim) = ![W] := by
      funext i; fin_cases i; rfl
    rw [hVec]
    exact vbFormulaVal_sigmaOneWellOrderable_check hComp hAC (domain x)
  have hRight : vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (“W x. ∃ g, !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 2) = o := by
    have hInstG := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hWx (fun a ↦ Empty.elim a)
      (“g W x. !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 3) hgV
    have hCovOne : vbFormulaVal B j m c z o (g :> W :> x :> ![]) Empty.elim
        (“g W x. !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 3) = o := by
      change vbFormulaVal B j m c z o (g :> W :> x :> ![]) Empty.elim
        (vbIsSurjCoverFormula ⇜ ![#0, #1, #2]) = o
      rw [vbFormulaVal_substs]
      have hVec : (fun i : Fin 3 ↦ ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 3) i).valm V
          (g :> W :> x :> ![]) Empty.elim) = ![g, W, x] := by
        funext i; fin_cases i <;> rfl
      rw [hVec]
      exact vbSurjCover_satisfies_formula hComp hx
    rw [hCovOne] at hInstG
    exact hB.eq_one_of_one_le
      (vbFormulaVal_mem hComp (ε := Empty.elim) hWx (fun a ↦ Empty.elim a) _) hInstG
  have hConj : vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (“W x. !sigmaOneWellOrderable W ∧ ∃ g, !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 2) =
      o := by
    rw [vbFormulaVal_and, hLeft, hRight, hB.meet_self hB.one_mem]
  rw [hConj] at hInstW
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) _) hInstW

/-- In any model of `ZF` satisfying `Axiom.coveredBySigmaOneWellOrderable`, every set is
well-orderable. -/
private theorem hasWellOrdering_of_covered {M : Type} [SetStructure M] [Nonempty M]
    [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙]
    (hCov : M ⊧ₘ Axiom.coveredBySigmaOneWellOrderable) : HasWellOrdering M := by
  have hUnfold : ∀ x : M, ∃ W : M, M ⊧/![W] sigmaOneWellOrderable ∧
      ∃ g : M, M ⊧/![g, W, x] vbIsSurjCoverFormula := by
    simpa [models_iff, Axiom.coveredBySigmaOneWellOrderable,
      Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using hCov
  intro x
  obtain ⟨W, hW, g, hg⟩ := hUnfold x
  obtain ⟨α, hα, e, he, hSurj⟩ := (eval_sigmaOneWellOrderable_iff W).mp hW
  obtain ⟨hgFun, hgDom, hxSub⟩ := isFunctionCovering_of_surjCoverFormula hg
  have hgMem : g ∈ (range g) ^ W := hgDom ▸ IsFunction.mem_function g
  -- Compose `e : α ↠ W` with `g : W → range g` to get a surjection from `α` covering `x`.
  have hExPre : ∀ y ∈ x, ∃ β ∈ α, ⟨e ‘ β, y⟩ₖ ∈ g := by
    intro y hy
    obtain ⟨u, huy⟩ := mem_range_iff.mp (hxSub y hy)
    have huW : u ∈ W := hgDom ▸ mem_domain_of_kpair_mem huy
    obtain ⟨β, hβα, hβu⟩ := hSurj u huW
    rw [← value_eq_of_kpair_mem he hβu] at huy
    exact ⟨β, hβα, huy⟩
  let L : M → M → Prop := fun y β ↦
    IsOrdinal β ∧ (β ∈ α ∧ ⟨e ‘ β, y⟩ₖ ∈ g) ∧
    ∀ γ : M, IsOrdinal γ → (γ ∈ α ∧ ⟨e ‘ γ, y⟩ₖ ∈ g) → β ⊆ γ
  have hL : ℒₛₑₜ-relation[M] L := by unfold L; definability
  letI := hL
  let h : M := {p ∈ x ×ˢ α ; L (kpair.π₁ p) (kpair.π₂ p)}
  have hhFun : h ∈ α ^ x := by
    apply mem_function.intro sep_subset
    intro y hy
    obtain ⟨β₀, hβ₀α, hβ₀g⟩ := hExPre y hy
    obtain ⟨β, hβOrd, ⟨hβα, hβg⟩, hLeast⟩ := exists_least_ordinal_of_exists
      (fun γ ↦ γ ∈ α ∧ ⟨e ‘ γ, y⟩ₖ ∈ g) (by definability) ⟨β₀, hα.of_mem hβ₀α, hβ₀α, hβ₀g⟩
    refine ⟨β, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hy, hβα⟩, ?_⟩, ?_⟩
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ⟨hβOrd, ⟨hβα, hβg⟩, hLeast⟩
    · intro β' hβ'
      have hL' : L y β' := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hβ').2
      exact subset_antisymm (hL'.2.2 β hβOrd ⟨hβα, hβg⟩) (hLeast β' hL'.1 hL'.2.1)
  have hhInj : Injective h := by
    intro y₁ y₂ β h₁ h₂
    have hL₁ : L y₁ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₁).2
    have hL₂ : L y₂ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₂).2
    have heβW : e ‘ β ∈ W := range_subset_of_mem_function he _ (value_mem_range he hL₁.2.1.1)
    exact (exists_unique_of_mem_function hgMem (e ‘ β) heβW).unique hL₁.2.1.2 hL₂.2.1.2
  exact isWellOrderable_of_cardLE_ordinal hα ⟨h, hhFun, hhInj⟩

/-- **Well-Ordering Principle in `V^B`**: if `V` satisfies `HasChoice V`, then `Axiom.wellOrdering`
evaluates to `o` in `V^B`. -/
theorem vbModels_wellOrdering {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsSentence B j m c z o Axiom.wellOrdering := by
  let T : SetTheory := 𝗭𝗙 + {Axiom.coveredBySigmaOneWellOrderable}
  haveI : 𝗘𝗤 ⪯ T :=
    Entailment.WeakerThan.trans (inferInstanceAs ((𝗘𝗤 : Theory ℒₛₑₜ) ⪯ 𝗭𝗙))
      (inferInstanceAs (𝗭𝗙 ⪯ T))
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add (vbModels_ZF hComp)
      (vbModelsTheory_singleton (vbModels_coveredBySigmaOneWellOrderable hComp hAC))
  apply vb_models_of_models hComp T hT Axiom.wellOrdering
  intro M _ _ hM
  haveI : M ⊧ₘ* 𝗭𝗙 := ModelsTheory.of_add_left M 𝗭𝗙 {Axiom.coveredBySigmaOneWellOrderable}
  haveI : M ⊧ₘ* 𝗭 := ModelsTheory.of_provably_subtheory M 𝗭 𝗭𝗙 inferInstance
  have hCov : M ⊧ₘ Axiom.coveredBySigmaOneWellOrderable :=
    ModelsTheory.models M (show Axiom.coveredBySigmaOneWellOrderable ∈ T from
      Or.inr (Set.mem_singleton _))
  exact models_wellOrdering_iff.mpr (hasWellOrdering_of_covered hCov)

/-- **Axiom of Choice in `V^B`**: if `V` satisfies `HasChoice V`, then `Axiom.choice` evaluates to
`o` in `V^B`. -/
theorem vbModels_choice {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsSentence B j m c z o Axiom.choice := by
  let T : SetTheory := 𝗭𝗙 + {Axiom.wellOrdering}
  haveI : 𝗘𝗤 ⪯ T :=
    Entailment.WeakerThan.trans (inferInstanceAs ((𝗘𝗤 : Theory ℒₛₑₜ) ⪯ 𝗭𝗙))
      (inferInstanceAs (𝗭𝗙 ⪯ T))
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add (vbModels_ZF hComp)
      (vbModelsTheory_singleton (vbModels_wellOrdering hComp hAC))
  apply vb_models_of_models hComp T hT Axiom.choice
  intro M _ _ hM
  haveI : M ⊧ₘ* 𝗭𝗙 := ModelsTheory.of_add_left M 𝗭𝗙 {Axiom.wellOrdering}
  haveI : M ⊧ₘ* 𝗭 := ModelsTheory.of_provably_subtheory M 𝗭 𝗭𝗙 inferInstance
  have hWO : M ⊧ₘ Axiom.wellOrdering :=
    ModelsTheory.models M (show Axiom.wellOrdering ∈ T from Or.inr (Set.mem_singleton _))
  exact models_choice_iff_wellOrdering.mpr hWO

theorem vbModels_AC {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsTheory B j m c z o 𝗔𝗖 :=
  vbModelsTheory_singleton (vbModels_choice hComp hAC)

/-- **Full `ZFC` holds in `V^B`**: if `V` satisfies `ZF` and `HasChoice V`, then every axiom of
`𝗭𝗙𝗖` evaluates to `o` in `V^B`. -/
theorem vbModels_ZFC {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsTheory B j m c z o 𝗭𝗙𝗖 :=
  vbModelsTheory_add (vbModels_ZF hComp) (vbModels_AC hComp hAC)

/-- Typeclass variant: if `[V ⊧ₘ* 𝗔𝗖]`, then `V^B` satisfies `𝗭𝗙𝗖`. -/
theorem vbModels_ZFC_of_models_AC [V ⊧ₘ* 𝗔𝗖] {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o 𝗭𝗙𝗖 :=
  vbModels_ZFC hComp (models_AC_iff.mp inferInstance)

/-- Every sentence provable in `ZFC` evaluates to `o` in `V^B` whenever `HasChoice V`. -/
theorem vb_sound_ZFC {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {σ : Sentence ℒₛₑₜ} (hd : 𝗭𝗙𝗖 ⊢ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_sound! hComp (vbModels_ZFC hComp hAC) hd

end LO.FirstOrder.SetTheory
