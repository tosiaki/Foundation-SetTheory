module

public import Foundation.FirstOrder.SetTheory.ConstructibleCondensationCapture
public import Foundation.FirstOrder.SetTheory.ConstructibleStageCardinality
public import Foundation.FirstOrder.SetTheory.ConstructibleLimitOperations
public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrderChoice
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.OrdinalClub
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Foundation.FirstOrder.SetTheory.CardinalChoice
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Bounded injectivity check relative to explicit domain and codomain bounds. -/
private def boundedInjectiveGraph {ξ : Type*} {n : ℕ}
    (f A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall A
    (membershipBall (Rew.bShift A)
      (membershipBall (Rew.bShift (Rew.bShift B))
        ((boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 #0 ⋏
          boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #1 #0) ➝
          Semiformula.rel Language.Eq.eq ![#2, #1])))

private def boundedInjectionFormula : Semisentence ℒₛₑₜ 3 :=
  boundedFunctionGraph #0 #1 #2 ⋏ boundedInjectiveGraph #0 #1 #2

private theorem boundedInjectiveGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (f A B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInjectiveGraph f A B) :=
  .ball A (.ball _ (.ball _
    ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _)).imp (.rel _ _))))

private theorem boundedInjectionFormula_membershipBounded :
    IsMembershipBounded boundedInjectionFormula :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (boundedInjectiveGraph_membershipBounded _ _ _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem eval_boundedInjectionFormula_iff (e : Fin 3 → V) :
    V ⊧/e boundedInjectionFormula ↔ e 0 ∈ e 2 ^ e 1 ∧ Injective (e 0) := by
  have hEval : V ⊧/e boundedInjectionFormula ↔
      e 0 ∈ e 2 ^ e 1 ∧
        ∀ x₁ ∈ e 1, ∀ x₂ ∈ e 1, ∀ y ∈ e 2,
          ⟨x₁, y⟩ₖ ∈ e 0 → ⟨x₂, y⟩ₖ ∈ e 0 → x₁ = x₂ := by
    simp [boundedInjectionFormula, boundedInjectiveGraph]
  rw [hEval]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro hInj x₁ x₂ y h₁ h₂
    have hm₁ := mem_of_mem_functions hf h₁
    have hm₂ := mem_of_mem_functions hf h₂
    exact hInj x₁ hm₁.1 x₂ hm₂.1 y hm₁.2 h₁ h₂
  · intro hInj x₁ _ x₂ _ y _ h₁ h₂
    exact hInj x₁ x₂ y h₁ h₂

variable [V ⊧ₘ* 𝗭𝗙]

/-- Generalized condensation capture: every constructible subset of a transitive
constructible set of size at most `κ` belongs to `L_{κ⁺}`. -/
theorem HasChoice.constructibleSubset_of_transitive_mem_hartogsStage (hAC : HasChoice V)
    {κ T x : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hT : IsTransitive T) (hTSize : T ≤# κ) (hTC : ∀ t ∈ T, IsConstructible t)
    (hxT : x ⊆ T) (hx : IsConstructible x) :
    x ∈ constructibleHierarchy (hartogs κ) := by
  have hSeed : ∀ t ∈ insert x T, IsConstructible t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | htT
    · exact hx
    · exact hTC t htT
  have hSize : insert x T ≤# κ := hAC.union_cardLE_of_bound hκ hω
    ((IsFinite.singleton x).cardLE_of_omega_subset hω) hTSize
  obtain ⟨δ, H, hδ, _, hElem, hSeedH, hHκ⟩ :=
    exists_small_elementary_constructibleHierarchy_above hAC hκ hω hSeed hSize hκ.1
  obtain ⟨β, hβ, _, he⟩ := hElem.exists_collapse_stage_mem_hartogs hδ hHκ
  apply constructibleHierarchy_subset_of_mem (hartogs_isOrdinal κ) hβ
  rw [← he]
  exact mem_setMembershipCollapse.mpr ⟨x, hSeedH x (mem_insert.mpr (Or.inl rfl)),
    setMembershipCollapseMap_eq_self_of_subset_transitive hT
      (fun t ht ↦ hSeedH t (mem_insert.mpr (Or.inr ht)))
      (hSeedH x (mem_insert.mpr (Or.inl rfl))) hxT⟩

theorem omega_mem_hartogs_omega : (ω : V) ∈ hartogs (ω : V) :=
  (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1

theorem omega_subset_hartogs_omega : (ω : V) ⊆ hartogs (ω : V) :=
  (hartogs_isOrdinal (ω : V)).transitive _ omega_mem_hartogs_omega

theorem isLimitOrdinal_hartogs_omega : IsLimitOrdinal (hartogs (ω : V)) :=
  isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal (ω : V)) omega_subset_hartogs_omega

theorem hartogs_omega_mem_omega2 : hartogs (ω : V) ∈ hartogs (hartogs (ω : V)) :=
  (hartogs_least_cardinal_above_of_isCardinal (hartogs_isCardinal (ω : V))).2.1

theorem omega_subset_omega2 : (ω : V) ⊆ hartogs (hartogs (ω : V)) :=
  subset_trans omega_subset_hartogs_omega
    ((hartogs_isOrdinal _).transitive _ hartogs_omega_mem_omega2)

theorem isLimitOrdinal_omega2 : IsLimitOrdinal (hartogs (hartogs (ω : V))) :=
  isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal _) omega_subset_omega2

theorem subset_mem_constructibleHierarchy_omega1_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {α x : V}
    (hα : α ∈ hartogs (ω : V)) (hx : x ⊆ α) :
    x ∈ constructibleHierarchy (hartogs (ω : V)) :=
  (hasChoice_of_constructibility hVL).constructibleSubset_of_transitive_mem_hartogsStage
    isCardinal_ω (subset_refl _) ((hartogs_isOrdinal (ω : V)).of_mem hα).toIsTransitive
    (cardLE_of_mem_hartogs hα) (fun t _ ↦ hVL t) hx (hVL x)

theorem subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {x : V}
    (hx : x ⊆ constructibleHierarchy (hartogs (ω : V))) :
    x ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
  let hAC := hasChoice_of_constructibility hVL
  hAC.constructibleSubset_of_transitive_mem_hartogsStage
    (hartogs_isCardinal (ω : V)) omega_subset_hartogs_omega
    (constructibleHierarchy_isTransitive (hartogs_isOrdinal (ω : V)))
    (hAC.constructibleHierarchy_cardEQ (hartogs_isCardinal (ω : V)) omega_subset_hartogs_omega).le
    (fun t _ ↦ hVL t) hx (hVL x)

theorem diamondSeq_mem_constructibleHierarchy_omega2_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {A : V}
    (hA : A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)))
    (hSub : ∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) :
    A ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) := by
  apply subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
  intro p hp
  obtain ⟨α, hα, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hA p hp)
  have hy : y = A ‘ α := (value_eq_of_kpair_mem hA hp).symm
  exact (constructibleHierarchy_limit_godelClosed isLimitOrdinal_hartogs_omega).kpair
    (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V)) α hα)
    (subset_mem_constructibleHierarchy_omega1_of_constructibility hVL hα (hy ▸ hSub α hα))

/-- Witness reflection into an elementary subset `H ≺ M` for any membership-bounded
matrix when `M` is transitive. -/
theorem IsInternalSetElementarySubset.exists_witness_of_bounded
    {H M : V} (hElem : IsInternalSetElementarySubset H M) (hM : IsTransitive M)
    {n : ℕ} {φ : Semisentence ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ H)
    (hEx : ∃ w ∈ M, V ⊧/(w :> e) φ) :
    ∃ w ∈ H, V ⊧/(w :> e) φ := by
  have hMEx : evalInSet M e Empty.elim (∃⁰ φ) := by
    rw [evalInSet_exs_iff]
    obtain ⟨w, hwM, hw⟩ := hEx
    exact ⟨w, hwM, (hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
      (w :> e) Empty.elim (Fin.cases hwM (fun i ↦ hElem.1 _ (he i))) (fun i ↦ nomatch i)).mpr hw⟩
  obtain ⟨w, hwH, hwHφ⟩ := (evalInSet_exs_iff H e Empty.elim φ).mp
    ((hElem.evalInSet_iff (∃⁰ φ) e he).mpr hMEx)
  have hwMφ := (hElem.evalInSet_iff φ (w :> e) (Fin.cases hwH he)).mp hwHφ
  exact ⟨w, hwH, (hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    (w :> e) Empty.elim (Fin.cases (hElem.1 w hwH) (fun i ↦ hElem.1 _ (he i)))
    (fun i ↦ nomatch i)).mp hwMφ⟩

/-- Membership-bounded formulas with parameters in `H` are preserved identically
by the canonical Mostowski collapse of `H ≺ M`. -/
theorem IsInternalSetElementarySubset.collapse_eval_bounded_iff
    {H M : V} (hElem : IsInternalSetElementarySubset H M) (hM : IsTransitive M)
    {n : ℕ} {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ H) :
    V ⊧/e φ ↔ V ⊧/(setMembershipCollapseMap H ∘ e) φ := by
  have h1 := hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    e Empty.elim (fun i ↦ hElem.1 _ (he i)) (fun i ↦ nomatch i)
  have h2 := hElem.collapse_evalInSet_iff hM φ e he
  have hIso := hElem.collapse_isClassMembershipIso hM
  have h3 := hφ.evalInSet_iff
    (fun a ha b hb ↦ (setMembershipCollapse_isTransitive H).transitive a ha b hb)
    (setMembershipCollapseMap H ∘ e) Empty.elim
    (fun i ↦ hIso.mapsTo _ (he i)) (fun i ↦ nomatch i)
  exact h1.symm.trans (h2.trans h3)

section CountableHull

variable (hVL : ∀ x : V, IsConstructible x)
  {H : V}
  (hElem : IsInternalSetElementarySubset H (constructibleHierarchy (hartogs (hartogs (ω : V)))))
  (hωH : (ω : V) ⊆ H)
  (hωMem : (ω : V) ∈ H)

include hElem in
private theorem hull_kpair_mem_of_mem {x y : V}
    (hx : x ∈ H) (hy : y ∈ H) : ⟨x, y⟩ₖ ∈ H := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hPairM : ⟨x, y⟩ₖ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    (constructibleHierarchy_limit_godelClosed isLimitOrdinal_omega2).kpair
      (hElem.1 x hx) (hElem.1 y hy)
  obtain ⟨p, hpH, hpEq⟩ := hElem.exists_witness_of_bounded hM boundedKPair_membershipBounded
    ![x, y] (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))
    ⟨⟨x, y⟩ₖ, hPairM, (eval_boundedKPair_iff ![⟨x, y⟩ₖ, x, y]).mpr rfl⟩
  have hEq : p = ⟨x, y⟩ₖ := (eval_boundedKPair_iff ![p, x, y]).mp hpEq
  exact hEq ▸ hpH

include hElem in
theorem hull_kpair_components_mem {p x y : V}
    (hp : p ∈ H) (hEq : p = ⟨x, y⟩ₖ) : x ∈ H ∧ y ∈ H := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hpM : p ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) := hElem.1 p hp
  have hxM : x ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    hM.transitive _ (hM.transitive _ hpM {x} (by simp [hEq, kpair])) x (by simp)
  have hyM : y ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    hM.transitive _ (hM.transitive _ hpM {x, y} (by simp [hEq, kpair])) y (by simp)
  obtain ⟨x', hx'H, hx'Eq⟩ := hElem.exists_witness_of_bounded hM boundedPi1_membershipBounded
    ![p] (Fin.cases hp (fun i ↦ Fin.elim0 i))
    ⟨x, hxM, (eval_boundedPi1_iff ![x, p]).mpr (by simp [hEq])⟩
  obtain ⟨y', hy'H, hy'Eq⟩ := hElem.exists_witness_of_bounded hM boundedPi2_membershipBounded
    ![p] (Fin.cases hp (fun i ↦ Fin.elim0 i))
    ⟨y, hyM, (eval_boundedPi2_iff ![y, p]).mpr (by simp [hEq])⟩
  have h1 : x' = x := by simpa [hEq] using (eval_boundedPi1_iff ![x', p]).mp hx'Eq
  have h2 : y' = y := by simpa [hEq] using (eval_boundedPi2_iff ![y', p]).mp hy'Eq
  exact ⟨h1 ▸ hx'H, h2 ▸ hy'H⟩

include hElem in
theorem hull_collapseMap_kpair {p x y : V}
    (hp : p ∈ H) (hEq : p = ⟨x, y⟩ₖ) :
    setMembershipCollapseMap H p =
      ⟨setMembershipCollapseMap H x, setMembershipCollapseMap H y⟩ₖ := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  obtain ⟨hxH, hyH⟩ := hull_kpair_components_mem hElem hp hEq
  have h := (hElem.collapse_eval_bounded_iff hM boundedKPair_membershipBounded
    ![p, x, y] (Fin.cases hp (Fin.cases hxH (Fin.cases hyH (fun i ↦ Fin.elim0 i))))).mp
      ((eval_boundedKPair_iff ![p, x, y]).mpr hEq)
  have hVec : setMembershipCollapseMap H ∘ ![p, x, y] =
      ![setMembershipCollapseMap H p, setMembershipCollapseMap H x,
        setMembershipCollapseMap H y] := by
    funext i; fin_cases i <;> rfl
  rw [hVec] at h
  exact (eval_boundedKPair_iff _).mp h

include hVL hElem hωH hωMem in
/-- Every countable ordinal in `H` is a subset of `H`, because `H` reflects an
injection `γ → ω` from `L_{ω₂}` and contains all of `ω`. -/
theorem hull_inter_omega1_subset {γ : V} (hγH : γ ∈ H) (hγω₁ : γ ∈ hartogs (ω : V)) :
    γ ⊆ H := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  obtain ⟨f₀, hf₀, hf₀Inj⟩ := cardLE_of_mem_hartogs hγω₁
  have hf₀M : f₀ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) := by
    apply subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
    intro p hp
    obtain ⟨ξ, hξγ, n, hnω, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf₀ p hp)
    exact (constructibleHierarchy_limit_godelClosed isLimitOrdinal_hartogs_omega).kpair
      (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V)) ξ
        ((hartogs_isOrdinal (ω : V)).transitive γ hγω₁ ξ hξγ))
      (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V)) n
        (omega_subset_hartogs_omega n hnω))
  obtain ⟨f, hfH, hfSpec⟩ := hElem.exists_witness_of_bounded hM
    boundedInjectionFormula_membershipBounded ![γ, (ω : V)]
    (Fin.cases hγH (Fin.cases hωMem (fun i ↦ Fin.elim0 i)))
    ⟨f₀, hf₀M, (eval_boundedInjectionFormula_iff ![f₀, γ, (ω : V)]).mpr ⟨hf₀, hf₀Inj⟩⟩
  obtain ⟨hfFun, hfInj⟩ := (eval_boundedInjectionFormula_iff ![f, γ, (ω : V)]).mp hfSpec
  intro ξ hξγ
  obtain ⟨n, hnω, hRow⟩ := exists_of_mem_function hfFun ξ hξγ
  have hξM : ξ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    hM.transitive γ (hElem.1 γ hγH) ξ hξγ
  obtain ⟨x, hxH, hxRow⟩ := hElem.exists_witness_of_bounded hM
    (boundedPairMemGraph_membershipBounded (#1 : Semiterm ℒₛₑₜ Empty 3) #0 #2)
    ![f, n] (Fin.cases hfH (Fin.cases (hωH n hnω) (fun i ↦ Fin.elim0 i)))
    ⟨ξ, hξM, (eval_boundedPairMemGraph_iff ![ξ, f, n] Empty.elim #1 #0 #2).mpr hRow⟩
  have hxPair : ⟨x, n⟩ₖ ∈ f :=
    (eval_boundedPairMemGraph_iff ![x, f, n] Empty.elim #1 #0 #2).mp hxRow
  have hxEq : x = ξ := hfInj x ξ n hxPair hRow
  exact hxEq ▸ hxH

include hVL hElem hωH hωMem in
theorem hull_inter_omega1_isOrdinal : IsOrdinal (H ∩ hartogs (ω : V)) := by
  refine { transitive := ?_, trichotomy := ?_ }
  · intro γ hγ ξ hξγ
    obtain ⟨hγH, hγω₁⟩ := mem_inter_iff.mp hγ
    exact mem_inter_iff.mpr
      ⟨hull_inter_omega1_subset hVL hElem hωH hωMem hγH hγω₁ ξ hξγ,
        (hartogs_isOrdinal (ω : V)).transitive γ hγω₁ ξ hξγ⟩
  · intro x hx y hy
    exact (hartogs_isOrdinal (ω : V)).trichotomy
      x (mem_inter_iff.mp hx).2 y (mem_inter_iff.mp hy).2

include hVL hElem hωH hωMem in
theorem hull_inter_omega1_mem_omega1 (hCount : H ≤# (ω : V)) :
    H ∩ hartogs (ω : V) ∈ hartogs (ω : V) :=
  (hull_inter_omega1_isOrdinal hVL hElem hωH hωMem).mem_hartogs_of_cardLE
    ((cardLE_of_subset (fun _ hx ↦ (mem_inter_iff.mp hx).1)).trans hCount)

include hVL hElem hωH hωMem in
theorem hull_inter_omega1_isLimitOrdinal : IsLimitOrdinal (H ∩ hartogs (ω : V)) := by
  have hOrd := hull_inter_omega1_isOrdinal hVL hElem hωH hωMem
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  refine ⟨hOrd, ?_, ?_⟩
  · intro hZero
    have h0 : (0 : V) ∈ H ∩ hartogs (ω : V) :=
      mem_inter_iff.mpr ⟨hωH 0 zero_mem_ω, omega_subset_hartogs_omega 0 zero_mem_ω⟩
    rw [hZero, zero_def] at h0
    exact not_mem_empty h0
  · rintro ⟨γ, hEq⟩
    have hγMem : γ ∈ H ∩ hartogs (ω : V) := hEq.symm ▸ mem_succ_self γ
    obtain ⟨hγH, hγω₁⟩ := mem_inter_iff.mp hγMem
    have hSuccω₁ : succ γ ∈ hartogs (ω : V) :=
      isLimitOrdinal_hartogs_omega.succ_mem hγω₁
    have hSuccM : succ γ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
      ordinal_subset_constructibleHierarchy (hartogs_isOrdinal _) _
        ((hartogs_isOrdinal _).transitive _ hartogs_omega_mem_omega2 _ hSuccω₁)
    obtain ⟨y, hyH, hyEq⟩ := hElem.exists_witness_of_bounded hM
      (boundedInsertGraph_membershipBounded (#0 : Semiterm ℒₛₑₜ Empty 2) #1 #1)
      ![γ] (Fin.cases hγH (fun i ↦ Fin.elim0 i))
      ⟨succ γ, hSuccM, (eval_boundedInsertGraph_iff #0 #1 #1 ![succ γ, γ] Empty.elim).mpr rfl⟩
    have hySucc : y = succ γ :=
      (eval_boundedInsertGraph_iff #0 #1 #1 ![y, γ] Empty.elim).mp hyEq
    have hSelf : H ∩ hartogs (ω : V) ∈ H ∩ hartogs (ω : V) :=
      mem_inter_iff.mpr ⟨hEq.symm ▸ hySucc ▸ hyH, hEq.symm ▸ hSuccω₁⟩
    exact mem_irrefl _ hSelf

include hVL hElem hωH hωMem in
theorem hull_collapseMap_eq_self_of_mem_inter {ξ : V}
    (hξ : ξ ∈ H ∩ hartogs (ω : V)) :
    setMembershipCollapseMap H ξ = ξ := by
  have hT := (hull_inter_omega1_isOrdinal hVL hElem hωH hωMem).toIsTransitive
  exact transitiveCollapse_eq_self_on_transitive_subclass
    (fun z : V ↦ z ∈ H) (fun z : V ↦ z ∈ H ∩ hartogs (ω : V))
    (by definability) (by definability)
    (fun a ha b hb ↦ hT.transitive a ha b hb)
    (fun z hz ↦ (mem_inter_iff.mp hz).1) ξ hξ

include hVL hElem hωH hωMem in
theorem hull_collapseMap_omega1 (hω₁H : hartogs (ω : V) ∈ H) :
    setMembershipCollapseMap H (hartogs (ω : V)) = H ∩ hartogs (ω : V) := by
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hω₁H, mem_inter_iff]
  constructor
  · rintro ⟨y, hyH, hyω₁, rfl⟩
    rw [hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem (mem_inter_iff.mpr ⟨hyH, hyω₁⟩)]
    exact ⟨hyH, hyω₁⟩
  · rintro ⟨hzH, hzω₁⟩
    exact ⟨z, hzH, hzω₁,
      (hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem
        (mem_inter_iff.mpr ⟨hzH, hzω₁⟩)).symm⟩

include hVL hElem hωH hωMem in
theorem hull_collapseMap_subset_omega1 {Y : V} (hYH : Y ∈ H) (hY : Y ⊆ hartogs (ω : V)) :
    setMembershipCollapseMap H Y = Y ∩ (H ∩ hartogs (ω : V)) := by
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hYH, mem_inter_iff]
  constructor
  · rintro ⟨y, hyH, hyY, rfl⟩
    have hyInter : y ∈ H ∩ hartogs (ω : V) := mem_inter_iff.mpr ⟨hyH, hY y hyY⟩
    rw [hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hyInter]
    exact ⟨hyY, hyInter⟩
  · rintro ⟨hzY, hzInter⟩
    exact ⟨z, (mem_inter_iff.mp hzInter).1, hzY,
      (hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hzInter).symm⟩

include hVL hElem hωH hωMem in
/-- The collapse map restricts an `ω₁`-sequence `A ∈ H` of subsets `A ‘ ξ ⊆ ξ`
to the initial segment `A ↾ (H ∩ ω₁)`. -/
theorem hull_collapseMap_diamondSeq {A : V} (hAH : A ∈ H)
    (hA : A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)))
    (hSub : ∀ ξ ∈ hartogs (ω : V), A ‘ ξ ⊆ ξ) :
    setMembershipCollapseMap H A = A ↾ (H ∩ hartogs (ω : V)) := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hT := (hull_inter_omega1_isOrdinal hVL hElem hωH hωMem).toIsTransitive
  have hTH : H ∩ hartogs (ω : V) ⊆ H := fun _ hx ↦ (mem_inter_iff.mp hx).1
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hAH]
  constructor
  · rintro ⟨p, hpH, hpA, rfl⟩
    obtain ⟨ξ, hξω₁, y, _, hPair⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hA p hpA)
    obtain ⟨hξH, hyH⟩ := hull_kpair_components_mem hElem hpH hPair
    have hξInter : ξ ∈ H ∩ hartogs (ω : V) := mem_inter_iff.mpr ⟨hξH, hξω₁⟩
    have hySub : y ⊆ H ∩ hartogs (ω : V) := by
      have hyEq : y = A ‘ ξ := (value_eq_of_kpair_mem hA (hPair ▸ hpA)).symm
      intro t ht
      exact hT.transitive ξ hξInter t (hSub ξ hξω₁ t (hyEq ▸ ht))
    rw [hull_collapseMap_kpair hElem hpH hPair,
      hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hξInter,
      setMembershipCollapseMap_eq_self_of_subset_transitive hT hTH hyH hySub]
    exact kpair_mem_restrict_iff.mpr ⟨hPair ▸ hpA, hξInter⟩
  · intro hz
    obtain ⟨ξ, hξInter', y, _, rfl⟩ := mem_prod_iff.mp
      (subset_prod_of_mem_function
        (restrict_mem_function_of_subset hA (fun _ hx ↦ (mem_inter_iff.mp hx).2)) z hz)
    obtain ⟨hRowA, hξInter⟩ := kpair_mem_restrict_iff.mp hz
    obtain ⟨hξH, hξω₁⟩ := mem_inter_iff.mp hξInter
    have hyEq : y = A ‘ ξ := (value_eq_of_kpair_mem hA hRowA).symm
    have hyM : y ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
      hM.transitive _ (hM.transitive _ (hM.transitive _ (hElem.1 A hAH) _ hRowA)
        {ξ, y} (by simp [kpair])) y (by simp)
    obtain ⟨y', hy'H, hy'Val⟩ := hElem.exists_witness_of_bounded hM boundedValue_membershipBounded
      ![A, ξ] (Fin.cases hAH (Fin.cases hξH (fun i ↦ Fin.elim0 i)))
      ⟨y, hyM, (eval_boundedValue_iff ![y, A, ξ]).mpr hyEq⟩
    have hyH : y ∈ H := by
      have hEq' : y' = A ‘ ξ := (eval_boundedValue_iff ![y', A, ξ]).mp hy'Val
      exact (hyEq.trans hEq'.symm) ▸ hy'H
    have hpH : ⟨ξ, y⟩ₖ ∈ H := hull_kpair_mem_of_mem hElem hξH hyH
    have hySub : y ⊆ H ∩ hartogs (ω : V) := fun t ht ↦
      hT.transitive ξ hξInter t (hSub ξ hξω₁ t (hyEq ▸ ht))
    refine ⟨⟨ξ, y⟩ₖ, hpH, hRowA, ?_⟩
    rw [hull_collapseMap_kpair hElem hpH rfl,
      hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hξInter,
      setMembershipCollapseMap_eq_self_of_subset_transitive hT hTH hyH hySub]

include hVL hElem hωH hωMem in
/-- Every club `C ⊆ ω₁` belonging to the countable hull `H` contains `H ∩ ω₁`. -/
theorem hull_inter_omega1_mem_club (hCount : H ≤# (ω : V))
    {C : V} (hCH : C ∈ H) (hClub : IsClubInOrdinal C (hartogs (ω : V))) :
    H ∩ hartogs (ω : V) ∈ C := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hLim := hull_inter_omega1_isLimitOrdinal hVL hElem hωH hωMem
  have hMemω₁ := hull_inter_omega1_mem_omega1 hVL hElem hωH hωMem hCount
  apply hClub.1.2.2 _ hMemω₁
  refine ⟨hLim.1, hLim.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hLim.1.transitive y (mem_inter_iff.mp hy).2 x hxy
  · intro γ hγ
    obtain ⟨hγH, hγω₁⟩ := mem_inter_iff.mp hγ
    obtain ⟨η, hηC, hγη⟩ := mem_sUnion_iff.mp (hClub.2.2.2.symm ▸ hγω₁)
    have hηM : η ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
      hM.transitive C (hElem.1 C hCH) η hηC
    let φ : Semisentence ℒₛₑₜ 3 :=
      Semiformula.rel Language.Set.Rel.mem ![#0, #1] ⋏
        Semiformula.rel Language.Set.Rel.mem ![#2, #0]
    have hφ : IsMembershipBounded φ := .and (.rel _ _) (.rel _ _)
    obtain ⟨η', hη'H, hη'Spec⟩ := hElem.exists_witness_of_bounded hM hφ ![C, γ]
      (Fin.cases hCH (Fin.cases hγH (fun i ↦ Fin.elim0 i)))
      ⟨η, hηM, by simpa [φ, standardStructure] using And.intro hηC hγη⟩
    have hBoth : η' ∈ C ∧ γ ∈ η' := by simpa [φ, standardStructure] using hη'Spec
    exact mem_sUnion_iff.mpr ⟨η',
      mem_inter_iff.mpr ⟨hBoth.1, mem_inter_iff.mpr ⟨hη'H, hClub.1.2.1 η' hBoth.1⟩⟩,
      hBoth.2⟩

end CountableHull
end LO.FirstOrder.SetTheory
