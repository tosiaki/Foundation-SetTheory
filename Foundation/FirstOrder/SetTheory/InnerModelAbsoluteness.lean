module

public import Foundation.FirstOrder.SetTheory.TransitiveSetRegularity
public import Foundation.FirstOrder.SetTheory.ConstructibleOverMinimality
public import Foundation.FirstOrder.SetTheory.Rank
public import Foundation.FirstOrder.SetTheory.StrongLimit

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Downward Absoluteness for Transitive `ZF` Inner Models

For any transitive inner model `U ⊆ V` satisfying `ZF` (inheriting the ambient `∈` relation), we
establish in pure ambient `ZF`:
1. **Rank & Cumulative Hierarchy**: `rank` is absolute (`rank_subtype_val`), and for every ordinal
   `α ∈ U`, `V_α^U = V_α ∩ U` (`mem_cumulativeHierarchy_subtype_val`,
   `cumulativeHierarchy_subtype_val_eq_sep`).
2. **Cardinal Equivalence**: `X ≤# Y` and `X ≋ Y` in `U` imply `X.val ≤# Y.val` and `X.val ≋ Y.val`
   in `V` (`cardLE_of_subtype`, `cardEQ_of_subtype`).
3. **Cardinals**: every ambient cardinal belonging to `U` is a cardinal in `U`
   (`isCardinal_subtype_of_val`), and for every ordinal (or `U`-well-orderable set) `α ∈ U`,
   `card^V α.val ⊆ (card^U α).val` (`card_val_subset_card_subtype_of_isOrdinal`).
4. **Limit Cardinals**:
   - In pure `ZF` (without assuming `AC` in `U`), the standard aleph-limit cardinal property
     `IsAlephLimitCardinal κ` (an infinite cardinal not of the form `hartogs μ` for any cardinal
     `μ`, equivalently a limit of cardinals, equivalently `κ = ℵ_α` for `α = 0` or limit `α`) is
     downward absolute to `U` (`isAlephLimitCardinal_subtype_of_val`).
   - When `U` satisfies Choice (`HasChoice U` / `U ⊧ₘ* 𝗔𝗖`), the stronger repository predicate
     `IsLimitCardinal κ` (excluding `hartogs ξ` for arbitrary sets `ξ`) coincides with
     `IsAlephLimitCardinal κ` and is downward absolute to `U`
     (`isLimitCardinal_subtype_of_hasChoice`).
5. **Cofinality & Regularity**: for every limit ordinal `α ∈ U`, `cofinality^V α.val ⊆ (cofinality^U α).val`
   (`cofinality_val_subset_cofinality_subtype`), and every ambient regular ordinal/cardinal in `U`
   is regular in `U` (`isRegular_subtype_of_val`).
6. **Weakly Inaccessible Cardinals**: downward absolute in pure `ZF` for `IsZFAlephWeaklyInaccessible`
   (`isZFAlephWeaklyInaccessible_subtype_of_val`) and for `IsWeaklyInaccessible` whenever `HasChoice U`
   (`isWeaklyInaccessible_subtype_of_hasChoice`).
7. **Strongly Inaccessible Cardinals under Choice in `U`**: when `HasChoice U` holds, every ambient
   inaccessible cardinal in `U` is inaccessible in `U` (`isStrongLimitCardinal_subtype_of_hasChoice`,
   `isInaccessible_subtype_of_hasChoice`), proved via `(2 : U)^μ ⊆ (2 : V)^μ <# κ` and cardinal
   comparability in `U`. -/

/-! ### Standard ZF Aleph-Limit Cardinals and Cardinal Comparability -/

section AmbientZF
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Standard `ZF` limit cardinal: an infinite cardinal that is not the cardinal successor
(`hartogs μ`) of any cardinal `μ`. In `ZFC` (`HasChoice V`), this is equivalent to
`IsLimitCardinal`. -/
def IsAlephLimitCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ¬ ∃ μ : V, IsCardinal μ ∧ κ = hartogs μ

instance IsAlephLimitCardinal.definable : ℒₛₑₜ-predicate[V] IsAlephLimitCardinal := by
  letI : ℒₛₑₜ-function₁[V] hartogs := hartogs.definable
  unfold IsAlephLimitCardinal
  definability

/-- Standard `ZF` weakly inaccessible cardinal: an uncountable regular aleph-limit cardinal.
In `ZFC`, this coincides with `IsWeaklyInaccessible`. -/
def IsZFAlephWeaklyInaccessible (κ : V) : Prop :=
  IsAlephLimitCardinal κ ∧ IsRegular κ ∧ κ ≠ ω

instance IsZFAlephWeaklyInaccessible.definable :
    ℒₛₑₜ-predicate[V] IsZFAlephWeaklyInaccessible := by
  unfold IsZFAlephWeaklyInaccessible
  definability

theorem IsLimitCardinal.isAlephLimitCardinal {κ : V} (hκ : IsLimitCardinal κ) :
    IsAlephLimitCardinal κ :=
  ⟨hκ.1, hκ.2.1, fun ⟨μ, _, hEq⟩ ↦ hκ.2.2 ⟨μ, hEq⟩⟩

theorem IsWeaklyInaccessible.isZFAlephWeaklyInaccessible {κ : V}
    (hκ : IsWeaklyInaccessible κ) : IsZFAlephWeaklyInaccessible κ :=
  ⟨hκ.1.isAlephLimitCardinal, hκ.2.1, hκ.2.2⟩

theorem HasChoice.isAlephLimitCardinal_iff_isLimitCardinal (hAC : HasChoice V) {κ : V} :
    IsAlephLimitCardinal κ ↔ IsLimitCardinal κ := by
  constructor
  · intro hκ
    refine ⟨hκ.1, hκ.2.1, ?_⟩
    rintro ⟨X, hEq⟩
    have hSpec := hAC.card_spec X
    exact hκ.2.2 ⟨card X, hSpec.1, hEq.trans hSpec.2.hartogs_eq.symm⟩
  · exact IsLimitCardinal.isAlephLimitCardinal

theorem HasChoice.isZFAlephWeaklyInaccessible_iff_isWeaklyInaccessible (hAC : HasChoice V) {κ : V} :
    IsZFAlephWeaklyInaccessible κ ↔ IsWeaklyInaccessible κ :=
  and_congr (hAC.isAlephLimitCardinal_iff_isLimitCardinal) Iff.rfl

theorem IsAlephLimitCardinal.hartogs_mem {κ α : V} (hκ : IsAlephLimitCardinal κ) (hα : α ∈ κ) :
    hartogs α ∈ κ := by
  have hαOrd : IsOrdinal α := hκ.1.1.of_mem hα
  have hNo : ¬ κ ≤# α := by
    intro h
    exact hκ.1.2 α hα ⟨cardLE_of_subset (hκ.1.1.transitive _ hα), h⟩
  have hs : hartogs α ⊆ κ := hartogs_least α κ hκ.1.1 hNo
  letI : IsOrdinal κ := hκ.1.1
  letI : IsOrdinal (hartogs α) := hartogs_isOrdinal α
  rcases IsOrdinal.subset_iff.mp hs with hEq | hMem
  · exact (hκ.2.2 ⟨card α, card_isCardinal_of_isOrdinal hαOrd,
      hEq.symm.trans (card_cardEQ_of_isOrdinal hαOrd).hartogs_eq.symm⟩).elim
  · exact hMem

theorem isAlephLimitCardinal_iff_hartogs_mem {κ : V} :
    IsAlephLimitCardinal κ ↔ IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ∀ α ∈ κ, hartogs α ∈ κ := by
  constructor
  · intro hκ
    exact ⟨hκ.1, hκ.2.1, fun α hα ↦ hκ.hartogs_mem hα⟩
  · rintro ⟨hCard, hω, hStep⟩
    refine ⟨hCard, hω, ?_⟩
    rintro ⟨μ, hμ, rfl⟩
    have hμMem : μ ∈ hartogs μ := (hartogs_least_cardinal_above_of_isCardinal hμ).2.1
    exact mem_irrefl (hartogs μ) (hStep μ hμMem)

theorem isAlephLimitCardinal_iff_unbounded_cardinals {κ : V} :
    IsAlephLimitCardinal κ ↔
      IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ∀ μ ∈ κ, IsCardinal μ → ∃ ν ∈ κ, IsCardinal ν ∧ μ ∈ ν := by
  constructor
  · intro hκ
    refine ⟨hκ.1, hκ.2.1, fun μ hμ hμCard ↦ ?_⟩
    exact ⟨hartogs μ, hκ.hartogs_mem hμ, hartogs_isCardinal μ,
      (hartogs_least_cardinal_above_of_isCardinal hμCard).2.1⟩
  · rintro ⟨hCard, hω, hUnb⟩
    refine ⟨hCard, hω, ?_⟩
    rintro ⟨μ, hμ, rfl⟩
    have hμMem : μ ∈ hartogs μ := (hartogs_least_cardinal_above_of_isCardinal hμ).2.1
    obtain ⟨ν, hνMem, hνCard, hμν⟩ := hUnb μ hμMem hμ
    have hSub : hartogs μ ⊆ ν :=
      (hartogs_least_cardinal_above_of_isCardinal hμ).2.2 ν hνCard hμν
    exact mem_irrefl ν (hSub ν hνMem)

/-- In pure `ZF`, an ordinal is an aleph-limit cardinal iff it equals `ℵ_α` for `α = 0` or a limit
ordinal `α`. -/
theorem isAlephLimitCardinal_iff_alephValue {κ : V} :
    IsAlephLimitCardinal κ ↔
      ∃ α : V, IsOrdinal α ∧ (α = (0 : V) ∨ IsLimitOrdinal α) ∧ κ = alephValue α := by
  constructor
  · intro hκ
    obtain ⟨α, hαEq⟩ := exists_alephValue_eq_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
    refine ⟨α.val, α.ordinal, ?_, hαEq.symm⟩
    by_cases h0 : α.val = (0 : V)
    · exact Or.inl h0
    · right
      refine ⟨α.ordinal, h0, ?_⟩
      rintro ⟨β, hβEq⟩
      have hβOrd : IsOrdinal β := α.ordinal.of_mem (hβEq.symm ▸ mem_succ_self β)
      have hSucc : κ = hartogs (alephValue β) := by
        rw [← hαEq, hβEq, alephValue_succ β hβOrd]
      exact hκ.2.2 ⟨alephValue β, alephValue_isCardinal hβOrd, hSucc⟩
  · rintro ⟨α, hα, h0 | hLim, rfl⟩
    · subst h0
      rw [alephValue_zero]
      refine ⟨isCardinal_ω, subset_refl _, ?_⟩
      rintro ⟨μ, hμ, hEq⟩
      letI : IsOrdinal μ := hμ.1
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := (ω : V)) with hFin | hEqω | hInf
      · have hNo : ¬ (succ μ) ≤# μ := by
          intro h
          have hCard := isCardinal_of_mem_ω (ω_succ_closed hFin)
          exact hCard.2 μ (mem_succ_self μ)
            ⟨cardLE_of_subset (fun t ht ↦ mem_succ_iff.mpr (Or.inr ht)), h⟩
        have hSub : hartogs μ ⊆ succ μ := hartogs_least μ (succ μ) hμ.1.succ hNo
        have hMem : succ μ ∈ (ω : V) := ω_succ_closed hFin
        rw [hEq] at hMem
        exact mem_irrefl (succ μ) (hSub (succ μ) hMem)
      · rw [hEqω] at hEq
        have hMem : (ω : V) ∈ hartogs (ω : V) :=
          (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
        rw [← hEq] at hMem
        exact mem_irrefl (ω : V) hMem
      · have hωMem : (ω : V) ∈ hartogs μ :=
          (hartogs_isOrdinal μ).transitive μ
            (hartogs_least_cardinal_above_of_isCardinal hμ).2.1 (ω : V) hInf
        rw [← hEq] at hωMem
        exact mem_irrefl (ω : V) hωMem
    · have h0α : (0 : V) ∈ α := by
        letI : IsOrdinal α := hLim.1
        rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with h | h | h
        · exact h
        · exact (hLim.2.1 h.symm).elim
        · exact (not_mem_empty h).elim
      have hωMem : (ω : V) ∈ alephValue α := by
        simpa only [alephValue_zero] using alephValue_strictIncreasing hLim.1 h0α
      refine ⟨alephValue_isCardinal hLim.1, (alephValue_isOrdinal hLim.1).transitive _ hωMem, ?_⟩
      rintro ⟨μ, hμ, hEq⟩
      letI : IsOrdinal μ := hμ.1
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := (ω : V)) with hFin | hEqω | hInf
      · have hNo : ¬ (ω : V) ≤# μ := (IsFinite.of_mem_ω hFin).not_cardLE_of_omega_subset (subset_refl _)
        have hSub : hartogs μ ⊆ (ω : V) := hartogs_least μ (ω : V) IsOrdinal.ω hNo
        exact mem_irrefl (ω : V) (hSub (ω : V) (hEq ▸ hωMem))
      · have h1α : succ (0 : V) ∈ α := by
          have hSub : succ (0 : V) ⊆ α := IsOrdinal.succ_subset_of_mem h0α
          letI : IsOrdinal (succ (0 : V)) := IsOrdinal.zero.succ
          letI : IsOrdinal α := hLim.1
          rcases IsOrdinal.subset_iff.mp hSub with hEqS | hMemS
          · exact (hLim.2.2 ⟨0, hEqS.symm⟩).elim
          · exact hMemS
        have hStep := alephValue_strictIncreasing hLim.1 h1α
        rw [alephValue_succ 0 IsOrdinal.zero, alephValue_zero, ← hEqω, ← hEq] at hStep
        exact mem_irrefl _ hStep
      · have hωμ : (ω : V) ⊆ μ := hμ.1.transitive _ hInf
        obtain ⟨β, hβEq⟩ := exists_alephValue_eq_of_isCardinal_of_ω_subset hμ hωμ
        have hβα : β.val ∈ α := by
          letI : IsOrdinal β.val := β.ordinal
          letI : IsOrdinal α := hLim.1
          have hμMem : alephValue β.val ∈ alephValue α := by
            rw [hβEq, hEq]
            exact (hartogs_least_cardinal_above_of_isCardinal hμ).2.1
          rcases IsOrdinal.mem_trichotomy (α := β.val) (β := α) with hLt | hEq' | hGt
          · exact hLt
          · rw [hEq'] at hμMem; exact (mem_irrefl _ hμMem).elim
          · exact (mem_irrefl _ ((alephValue_isOrdinal β.ordinal).transitive _
              (alephValue_strictIncreasing β.ordinal hGt) _ hμMem)).elim
        have hSuccα : succ β.val ∈ α := by
          have hSub : succ β.val ⊆ α := IsOrdinal.succ_subset_of_mem hβα
          letI : IsOrdinal (succ β.val) := β.ordinal.succ
          letI : IsOrdinal α := hLim.1
          rcases IsOrdinal.subset_iff.mp hSub with hEqS | hMemS
          · exact (hLim.2.2 ⟨β.val, hEqS.symm⟩).elim
          · exact hMemS
        have hStep := alephValue_strictIncreasing hLim.1 hSuccα
        rw [alephValue_succ β.val β.ordinal, hβEq, ← hEq] at hStep
        exact mem_irrefl _ hStep

/-- Under `AC`, cardinal comparability holds: if `¬ Y ≤# X`, then `X <# Y`. -/
theorem HasChoice.cardLT_of_not_cardLE (hAC : HasChoice V) {X Y : V} (hNot : ¬ Y ≤# X) :
    X <# Y := by
  have hX := hAC.card_spec X
  have hY := hAC.card_spec Y
  letI : IsOrdinal (card X) := hX.1.1
  letI : IsOrdinal (card Y) := hY.1.1
  rcases IsOrdinal.mem_trichotomy (α := card X) (β := card Y) with hLt | hEq | hGt
  · have hLE : X ≤# Y := hX.2.ge.trans ((cardLE_of_subset (hY.1.1.transitive _ hLt)).trans hY.2.le)
    exact ⟨hLE, hNot⟩
  · exfalso
    apply hNot
    exact hY.2.ge.trans (hEq ▸ hX.2.le)
  · exfalso
    apply hNot
    exact hY.2.ge.trans ((cardLE_of_subset (hX.1.1.transitive _ hGt)).trans hX.2.le)

/-- Pure `ZF` characterization of `rank y` as `⋃_{z ∈ y} succ (rank z)`. -/
theorem mem_rank_iff {y β : V} : β ∈ rank y ↔ ∃ z ∈ y, β ∈ succ (rank z) := by
  constructor
  · intro hβ
    by_contra hNot
    push_neg at hNot
    have hβOrd : IsOrdinal β := (rank_isOrdinal y).of_mem hβ
    have hySub : y ⊆ cumulativeHierarchy β := by
      intro z hz
      apply (mem_cumulativeHierarchy_iff_rank_lt hβOrd).mpr
      letI : IsOrdinal β := hβOrd
      letI : IsOrdinal (rank z) := rank_isOrdinal z
      rcases IsOrdinal.mem_trichotomy (α := rank z) (β := β) with hLt | hEq | hGt
      · exact hLt
      · exact (hNot z hz (mem_succ_iff.mpr (Or.inl hEq.symm))).elim
      · exact (hNot z hz (mem_succ_iff.mpr (Or.inr hGt))).elim
    exact mem_irrefl β (rank_le_of_subset_cumulativeHierarchy hβOrd hySub β hβ)
  · rintro ⟨z, hzy, hβz⟩
    letI : IsOrdinal (rank z) := rank_isOrdinal z
    letI : IsOrdinal (rank y) := rank_isOrdinal y
    exact IsOrdinal.succ_subset_of_mem (rank_lt_of_mem hzy) β hβz

end AmbientZF

/-! ### Absoluteness in Transitive `ZF` Inner Models -/

section TransitiveInnerModel
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]

/-! #### 1. Rank and Cumulative Hierarchy `V_α^U = V_α ∩ U` -/

/-- `rank` is absolute for every transitive inner model `U ⊧ ZF` (without assuming `U` is
definable in `V`). -/
theorem rank_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (rank x).val = rank x.val := by
  let T : U := transitiveClosure (SetTheory.singleton x)
  have hTVal : T.val = transitiveClosure (SetTheory.singleton x.val) := by
    rw [transitiveClosure_values_agree hU, singleton_subtype_eq hU]
  let rU : U := classFunctionRestriction rank rank.definable T
  have hrDom : domain rU.val = T.val := by
    rw [← domain_subtype_val hU, domain_classFunctionRestriction]
  have hrFun : rU.val ∈ range rU.val ^ T.val := by
    letI := classFunctionRestriction.isFunction rank rank.definable T
    have hMemU : rU ∈ range rU ^ T := by
      have := IsFunction.mem_function rU
      rwa [domain_classFunctionRestriction] at this
    simpa only [range_subtype_val hU] using (mem_function_subtype_iff hU rU T (range rU)).mp hMemU
  have hrVal (y : U) (hyT : y ∈ T) : rU.val ‘ y.val = (rank y).val := by
    apply value_eq_of_kpair_mem hrFun
    exact (kpair_mem_subtype_iff hU rU y (rank y)).mp
      (kpair_mem_classFunctionRestriction.mpr ⟨hyT, rfl⟩)
  let Bad : V := {y ∈ T.val ; rU.val ‘ y ≠ rank y}
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    letI : IsNonempty Bad := ne_empty_iff_isNonempty.mp hNe
    obtain ⟨y, hyBad, hMin⟩ := foundation Bad
    obtain ⟨hyTVal, hyNe⟩ := mem_sep_iff.mp hyBad
    let yU : U := ⟨y, hU T.val T.property y hyTVal⟩
    have hyTU : yU ∈ T := hyTVal
    apply hyNe
    rw [hrVal yU hyTU]
    apply mem_ext
    intro β
    rw [mem_rank_iff]
    constructor
    · intro hβ
      let βU : U := ⟨β, hU (rank yU).val (rank yU).property β hβ⟩
      obtain ⟨zU, hzyU, hβzU⟩ := mem_rank_iff.mp (show βU ∈ rank yU from hβ)
      have hzTVal : zU.val ∈ T.val :=
        (hTVal.symm ▸ transitiveClosure.isTransitive _).transitive y hyTVal zU.val hzyU
      have hzNotBad : zU.val ∉ Bad := fun hBad ↦ hMin zU.val hBad hzyU
      have hzAgree : rU.val ‘ zU.val = rank zU.val := by
        by_contra hNez
        exact hzNotBad (mem_sep_iff.mpr ⟨hzTVal, hNez⟩)
      have hzRank : (rank zU).val = rank zU.val := (hrVal zU hzTVal).symm.trans hzAgree
      refine ⟨zU.val, hzyU, ?_⟩
      have hSucc : (succ (rank zU)).val = succ (rank zU.val) := by
        rw [transitiveSubtype_succ_val hU, hzRank]
      exact hSucc ▸ hβzU
    · rintro ⟨z, hzy, hβz⟩
      let zU : U := ⟨z, hU yU.val yU.property z hzy⟩
      have hzTVal : zU.val ∈ T.val :=
        (hTVal.symm ▸ transitiveClosure.isTransitive _).transitive y hyTVal z hzy
      have hzNotBad : z ∉ Bad := fun hBad ↦ hMin z hBad hzy
      have hzAgree : rU.val ‘ z = rank z := by
        by_contra hNez
        exact hzNotBad (mem_sep_iff.mpr ⟨hzTVal, hNez⟩)
      have hzRank : (rank zU).val = rank z := (hrVal zU hzTVal).symm.trans hzAgree
      have hSucc : (succ (rank zU)).val = succ (rank z) := by
        rw [transitiveSubtype_succ_val hU, hzRank]
      have hβSucc : β ∈ (succ (rank zU)).val := hSucc.symm ▸ hβz
      let βU : U := ⟨β, hU _ (succ (rank zU)).property β hβSucc⟩
      exact (mem_rank_iff.mpr ⟨zU, hzy, hβSucc⟩ : βU ∈ rank yU)
  have hxT : x ∈ T := by
    show x.val ∈ T.val
    rw [hTVal, transitiveClosure_singleton_eq_insert]
    exact mem_insert.mpr (Or.inl rfl)
  by_contra hNe
  have hxBad : x.val ∈ Bad := mem_sep_iff.mpr ⟨hxT, by rw [hrVal x hxT]; exact hNe⟩
  rw [hBadEmpty] at hxBad
  exact not_mem_empty hxBad

/-- For every ordinal `α ∈ U`, the cumulative hierarchy stage `V_α^U` equals `V_α ∩ U`. -/
theorem mem_cumulativeHierarchy_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {α : U} (hα : IsOrdinal α) (x : V) :
    x ∈ (cumulativeHierarchy α).val ↔ x ∈ cumulativeHierarchy α.val ∧ x ∈ U := by
  have hαV : IsOrdinal α.val := (isOrdinal_subtype_iff hU α).mp hα
  constructor
  · intro hx
    have hxU : x ∈ U := hU _ (cumulativeHierarchy α).property x hx
    let xU : U := ⟨x, hxU⟩
    have hRankU : rank xU ∈ α := (mem_cumulativeHierarchy_iff_rank_lt hα).mp hx
    have hRankV : rank x ∈ α.val := by
      rw [← rank_subtype_val hU xU]
      exact hRankU
    exact ⟨(mem_cumulativeHierarchy_iff_rank_lt hαV).mpr hRankV, hxU⟩
  · rintro ⟨hxV, hxU⟩
    let xU : U := ⟨x, hxU⟩
    have hRankV : rank x ∈ α.val := (mem_cumulativeHierarchy_iff_rank_lt hαV).mp hxV
    have hRankU : rank xU ∈ α := by
      change (rank xU).val ∈ α.val
      rwa [rank_subtype_val hU xU]
    exact (mem_cumulativeHierarchy_iff_rank_lt hα).mpr hRankU

/-- When `U` is definable in `V`, `V_α^U` literally equals the separated set `{x ∈ V_α ; x ∈ U}`. -/
theorem cumulativeHierarchy_subtype_val_eq_sep (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hDef : ℒₛₑₜ-predicate[V] (fun x : V ↦ x ∈ U))
    {α : U} (hα : IsOrdinal α) :
    (cumulativeHierarchy α).val = sep (cumulativeHierarchy α.val) (fun x : V ↦ x ∈ U) hDef := by
  apply mem_ext
  intro x
  rw [mem_cumulativeHierarchy_subtype_val hU hα x, mem_sep_iff]

/-! #### 2. Cardinality, Cardinals, and Limit Cardinals -/

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
/-- Cardinal inequality `X ≤# Y` is upward absolute from a transitive model `U ⊧ Z`. -/
theorem cardLE_of_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X Y : U} (h : X ≤# Y) :
    X.val ≤# Y.val := by
  obtain ⟨f, hf, hInj⟩ := h
  exact ⟨f.val, (mem_function_subtype_iff hU f X Y).mp hf, (injective_subtype_iff hU f).mp hInj⟩

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
/-- Cardinal equivalence `X ≋ Y` is upward absolute from a transitive model `U ⊧ Z`. -/
theorem cardEQ_of_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X Y : U} (h : X ≋ Y) :
    X.val ≋ Y.val :=
  ⟨cardLE_of_subtype hU h.1, cardLE_of_subtype hU h.2⟩

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
/-- Every ambient cardinal belonging to `U` is a cardinal in `U`. -/
theorem isCardinal_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsCardinal κ.val) : IsCardinal κ := by
  refine ⟨(isOrdinal_subtype_iff hU κ).mpr hκ.1, ?_⟩
  intro β hβ hEq
  exact hκ.2 β.val hβ (cardEQ_of_subtype hU hEq)

omit [U ⊧ₘ* 𝗭𝗙] in
/-- For any set `X ∈ U` that is well-orderable in `U`, its cardinality in `U` is at least its
ambient cardinality: `card X.val ⊆ (card X).val`. -/
theorem card_val_subset_card_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X : U}
    (hX : ∃ κ : U, IsCardinal κ ∧ κ ≋ X) :
    card X.val ⊆ (card X).val := by
  have hSpecU := card_spec hX
  have hCardOrdV : IsOrdinal (card X).val := (isOrdinal_subtype_iff hU (card X)).mp hSpecU.1.1
  have hEqV : (card X).val ≋ X.val := cardEQ_of_subtype hU hSpecU.2
  have hExistsV : ∃ κ : V, IsCardinal κ ∧ κ ≋ X.val :=
    ⟨card (card X).val, card_isCardinal_of_isOrdinal hCardOrdV,
      (card_cardEQ_of_isOrdinal hCardOrdV).trans hEqV⟩
  have hSpecV := card_spec hExistsV
  letI : IsOrdinal (card X.val) := hSpecV.1.1
  letI : IsOrdinal (card X).val := hCardOrdV
  rcases IsOrdinal.subset_or_supset (card X.val) (card X).val with hSub | hSup
  · exact hSub
  · rcases IsOrdinal.subset_iff.mp hSup with hEq | hLt
    · rw [hEq]
    · exact (hSpecV.1.2 (card X).val hLt (hEqV.trans hSpecV.2.symm)).elim

/-- For every ordinal `α ∈ U`, `card α.val ⊆ (card α).val`. -/
theorem card_val_subset_card_subtype_of_isOrdinal (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {α : U}
    (hα : IsOrdinal α) : card α.val ⊆ (card α).val :=
  card_val_subset_card_subtype hU (exists_isCardinal_cardEQ_of_isOrdinal hα)

/-- In pure `ZF`, every ambient aleph-limit cardinal belonging to `U` is an aleph-limit cardinal
in `U`. -/
theorem isAlephLimitCardinal_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsAlephLimitCardinal κ.val) : IsAlephLimitCardinal κ := by
  have hωSub : (ω : U) ⊆ κ := by
    apply (subset_subtype_iff hU (ω : U) κ).mpr
    simpa only [omega_subtype_eq hU] using hκ.2.1
  refine ⟨isCardinal_subtype_of_val hU hκ.1, hωSub, ?_⟩
  rintro ⟨μ, hμCardU, hEq⟩
  have hμMem : μ.val ∈ κ.val := hEq.symm ▸ (hartogs_least_cardinal_above_of_isCardinal hμCardU).2.1
  have hνMem : hartogs μ.val ∈ κ.val := hκ.hartogs_mem hμMem
  let νU : U := ⟨hartogs μ.val, hU κ.val κ.property (hartogs μ.val) hνMem⟩
  have hνCardU : IsCardinal νU := isCardinal_subtype_of_val hU (hartogs_isCardinal μ.val)
  have hμνU : μ ∈ νU := ordinal_mem_hartogs (hκ.1.1.of_mem hμMem)
  have hSub : hartogs μ ⊆ νU :=
    (hartogs_least_cardinal_above_of_isCardinal hμCardU).2.2 νU hνCardU hμνU
  rw [← hEq] at hSub
  exact mem_irrefl νU (hSub νU hνMem)

theorem isAlephLimitCardinal_subtype_of_isLimitCardinal (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsLimitCardinal κ.val) : IsAlephLimitCardinal κ :=
  isAlephLimitCardinal_subtype_of_val hU hκ.isAlephLimitCardinal

/-! #### 3. Cofinality, Regularity, and Weak Inaccessibility -/

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
/-- For every limit ordinal `α ∈ U`, its cofinality in `U` is at least its ambient cofinality:
`cofinality α.val ⊆ (cofinality α).val`. -/
theorem cofinality_val_subset_cofinality_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {α : U}
    (hα : IsLimitOrdinal α) :
    cofinality α.val ⊆ (cofinality α).val := by
  have hαV : IsLimitOrdinal α.val := (isLimitOrdinal_subtype_iff hU α).mp hα
  have hHasU : HasCofinalFunction α := hasCofinalFunction_of_isLimitOrdinal hα
  have hHasV : HasCofinalFunction α.val := hasCofinalFunction_of_isLimitOrdinal hαV
  obtain ⟨f, hf⟩ := cofinality_hasFunction hHasU
  have hfV : IsCofinalFunction f.val (cofinality α).val α.val :=
    (isCofinalFunction_subtype_iff hU f (cofinality α) α).mp hf
  exact cofinality_least hHasV ((isOrdinal_subtype_iff hU _).mp (cofinality_isOrdinal hHasU))
    ⟨f.val, hfV⟩

/-- Combined cardinality and cofinality lower bounds for limit ordinals in a transitive `ZF`
inner model. -/
theorem limitOrdinal_card_and_cofinality_le_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {α : U}
    (hα : IsLimitOrdinal α) :
    card α.val ⊆ (card α).val ∧ cofinality α.val ⊆ (cofinality α).val :=
  ⟨card_val_subset_card_subtype_of_isOrdinal hU hα.1,
   cofinality_val_subset_cofinality_subtype hU hα⟩

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
private theorem not_isRegular_succ {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    {β : W} (hβ : IsOrdinal β) : ¬ IsRegular (succ β) := by
  intro hReg
  have hHas : HasCofinalFunction (succ β) := by
    by_contra hNo
    have hEq := cofinality_eq_empty_of_not_hasCofinalFunction hNo
    rw [hReg] at hEq
    exact not_mem_empty (hEq ▸ mem_succ_self β)
  obtain ⟨f, hf⟩ := cofinality_hasFunction hHas
  have hβMem : β ∈ ⋃ˢ range f := hf.2.2.symm ▸ mem_succ_self β
  obtain ⟨y, hyRan, hβy⟩ := mem_sUnion_iff.mp hβMem
  have hySucc : y ∈ succ β := hf.2.1 y hyRan
  rcases mem_succ_iff.mp hySucc with hEq | hyβ
  · exact mem_irrefl β (hEq ▸ hβy)
  · exact mem_irrefl β (hβ.transitive y hyβ β hβy)

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
private theorem isRegular_zero {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭] :
    IsRegular (0 : W) := by
  by_cases hHas : HasCofinalFunction (0 : W)
  · have hId : IsCofinalFunction (∅ : W) (0 : W) (0 : W) := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · apply mem_function.intro (empty_subset _)
        intro x hx; exact (not_mem_empty hx).elim
      · intro β hβ; exact (not_mem_empty hβ).elim
      · intro y hy
        obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
        exact (not_mem_empty hxy).elim
      · apply mem_ext; intro z
        simp only [mem_sUnion_iff, mem_range_iff, not_mem_empty, false_and, exists_false,
          zero_def]
    exact subset_empty_iff_eq_empty.mp (cofinality_least hHas IsOrdinal.zero ⟨∅, hId⟩)
  · exact cofinality_eq_empty_of_not_hasCofinalFunction hHas

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
/-- Every ambient regular ordinal (in particular, every regular cardinal) belonging to `U` is
regular in `U`. -/
theorem isRegular_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκOrd : IsOrdinal κ.val) (hReg : IsRegular κ.val) : IsRegular κ := by
  by_cases h0 : κ.val = (0 : V)
  · have hκ0 : κ = (0 : U) := Subtype.ext (h0.trans (transitiveSubtype_zero_val hU).symm)
    rw [hκ0]
    exact isRegular_zero
  · have hNoSucc : ¬ ∃ β : V, κ.val = succ β := by
      rintro ⟨β, hβEq⟩
      have hβOrd : IsOrdinal β := hκOrd.of_mem (hβEq.symm ▸ mem_succ_self β)
      exact not_isRegular_succ hβOrd (hβEq ▸ hReg)
    have hLimV : IsLimitOrdinal κ.val := ⟨hκOrd, h0, hNoSucc⟩
    have hLimU : IsLimitOrdinal κ := (isLimitOrdinal_subtype_iff hU κ).mpr hLimV
    have hLower : κ.val ⊆ (cofinality κ).val :=
      hReg ▸ cofinality_val_subset_cofinality_subtype hU hLimU
    have hUpper : (cofinality κ).val ⊆ κ.val :=
      (subset_subtype_iff hU (cofinality κ) κ).mp (cofinality_subset_of_isLimitOrdinal hLimU)
    exact Subtype.ext (subset_antisymm hUpper hLower)

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem isRegular_cardinal_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsCardinal κ.val) (hReg : IsRegular κ.val) : IsRegular κ :=
  isRegular_subtype_of_val hU hκ.1 hReg

/-- In pure `ZF`, every ambient weakly inaccessible cardinal (`IsZFAlephWeaklyInaccessible`) in `U`
is weakly inaccessible in `U`. -/
theorem isZFAlephWeaklyInaccessible_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsZFAlephWeaklyInaccessible κ.val) : IsZFAlephWeaklyInaccessible κ :=
  ⟨isAlephLimitCardinal_subtype_of_val hU hκ.1,
   isRegular_subtype_of_val hU hκ.1.1.1 hκ.2.1,
   fun hEq ↦ hκ.2.2 ((congrArg Subtype.val hEq).trans (omega_subtype_eq hU))⟩

theorem isZFAlephWeaklyInaccessible_subtype_of_isWeaklyInaccessible
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsWeaklyInaccessible κ.val) : IsZFAlephWeaklyInaccessible κ :=
  isZFAlephWeaklyInaccessible_subtype_of_val hU hκ.isZFAlephWeaklyInaccessible

/-! #### 4. Inner Models Satisfying Choice: Limit, Weakly Inaccessible, and Inaccessible Cardinals -/

/-- When `U` satisfies Choice, every ambient limit cardinal belonging to `U` satisfies the
repository's `IsLimitCardinal` predicate in `U`. -/
theorem isLimitCardinal_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsAlephLimitCardinal κ.val) :
    IsLimitCardinal κ :=
  (hAC.isAlephLimitCardinal_iff_isLimitCardinal).mp (isAlephLimitCardinal_subtype_of_val hU hκ)

theorem isLimitCardinal_subtype_of_isLimitCardinal_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsLimitCardinal κ.val) :
    IsLimitCardinal κ :=
  isLimitCardinal_subtype_of_hasChoice hU hAC hκ.isAlephLimitCardinal

/-- When `U` satisfies Choice, every ambient weakly inaccessible cardinal belonging to `U`
satisfies `IsWeaklyInaccessible` in `U`. -/
theorem isWeaklyInaccessible_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsZFAlephWeaklyInaccessible κ.val) :
    IsWeaklyInaccessible κ :=
  (hAC.isZFAlephWeaklyInaccessible_iff_isWeaklyInaccessible).mp
    (isZFAlephWeaklyInaccessible_subtype_of_val hU hκ)

theorem isWeaklyInaccessible_subtype_of_isWeaklyInaccessible_of_hasChoice
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hAC : HasChoice U) {κ : U}
    (hκ : IsWeaklyInaccessible κ.val) : IsWeaklyInaccessible κ :=
  isWeaklyInaccessible_subtype_of_hasChoice hU hAC hκ.isZFAlephWeaklyInaccessible

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem one_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((1 : U)).val = (1 : V) := by
  have h1U : (1 : U) = succ (0 : U) := by
    apply mem_ext; intro x
    simp only [one_def, mem_singleton_iff, mem_succ_iff, zero_def, not_mem_empty, or_false]
  have h1V : (1 : V) = succ (0 : V) := by
    apply mem_ext; intro x
    simp only [one_def, mem_singleton_iff, mem_succ_iff, zero_def, not_mem_empty, or_false]
  rw [h1U, transitiveSubtype_succ_val hU, transitiveSubtype_zero_val hU, ← h1V]

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem two_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((2 : U)).val = (2 : V) := by
  have h2U : (2 : U) = succ (1 : U) := by
    apply mem_ext; intro x
    simp only [mem_two_iff, mem_succ_iff, one_def, mem_singleton_iff, or_comm]
  have h2V : (2 : V) = succ (1 : V) := by
    apply mem_ext; intro x
    simp only [mem_two_iff, mem_succ_iff, one_def, mem_singleton_iff, or_comm]
  rw [h2U, transitiveSubtype_succ_val hU, one_subtype_val hU, ← h2V]

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
/-- Binary functions inside `U` form a subset of the ambient binary function space:
`((2 : U) ^ μ).val ⊆ (2 : V) ^ μ.val`. -/
theorem two_pow_subtype_subset (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (μ : U) :
    ((2 : U) ^ μ).val ⊆ (2 : V) ^ μ.val := by
  intro f hf
  let fU : U := ⟨f, hU _ ((2 : U) ^ μ).property f hf⟩
  have hfV : f ∈ ((2 : U)).val ^ μ.val :=
    (mem_function_subtype_iff hU fU μ (2 : U)).mp hf
  rwa [two_subtype_val hU] at hfV

/-- When `U` satisfies Choice, every ambient strong limit cardinal belonging to `U` is a strong
limit cardinal in `U`: for any `U`-cardinal `μ < κ`, `((2 : U)^μ).val ⊆ (2 : V)^μ <# κ` rules out
`κ ≤# (2 : U)^μ` in `U`, and cardinal comparability under `HasChoice U` yields `(2 : U)^μ <# κ`. -/
theorem isStrongLimitCardinal_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsStrongLimitCardinal κ.val) :
    IsStrongLimitCardinal κ := by
  have hωSub : (ω : U) ⊆ κ := by
    apply (subset_subtype_iff hU (ω : U) κ).mpr
    simpa only [omega_subtype_eq hU] using hκ.2.1
  refine ⟨isCardinal_subtype_of_val hU hκ.1, hωSub, ?_⟩
  intro μ hμκ _hμCardU
  have hμOrdV : IsOrdinal μ.val := hκ.1.1.of_mem hμκ
  let ν : V := card μ.val
  have hνCard : IsCardinal ν := card_isCardinal_of_isOrdinal hμOrdV
  have hνEq : ν ≋ μ.val := card_cardEQ_of_isOrdinal hμOrdV
  have hνκ : ν ∈ κ.val := card_mem_of_mem_of_isCardinal hκ.1 hμOrdV hμκ
  have hPowLT : (2 : V) ^ ν <# κ.val := hκ.2.2 ν hνκ hνCard
  have hTwoPowLE : (2 : V) ^ μ.val ≤# (2 : V) ^ ν :=
    (two_pow_cardEQ_power μ.val).le.trans (hνEq.ge.power.trans (two_pow_cardEQ_power ν).ge)
  have hNotLE_V : ¬ κ.val ≤# ((2 : U) ^ μ).val := by
    intro hκLE
    exact hPowLT.2
      (hκLE.trans ((cardLE_of_subset (two_pow_subtype_subset hU μ)).trans hTwoPowLE))
  have hNotLE_U : ¬ κ ≤# (2 : U) ^ μ :=
    fun h ↦ hNotLE_V (cardLE_of_subtype hU h)
  exact hAC.cardLT_of_not_cardLE hNotLE_U

/-- When `U` satisfies Choice, every ambient inaccessible cardinal belonging to `U` is inaccessible
in `U`. -/
theorem isInaccessible_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsInaccessible κ.val) :
    IsInaccessible κ :=
  ⟨isStrongLimitCardinal_subtype_of_hasChoice hU hAC hκ.1,
   isRegular_subtype_of_val hU hκ.1.1.1 hκ.2.1,
   fun hEq ↦ hκ.2.2 ((congrArg Subtype.val hEq).trans (omega_subtype_eq hU))⟩

theorem isLimitCardinal_subtype_of_AC [U ⊧ₘ* 𝗔𝗖] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {κ : U} (hκ : IsAlephLimitCardinal κ.val) : IsLimitCardinal κ :=
  isLimitCardinal_subtype_of_hasChoice hU (models_AC_iff.mp inferInstance) hκ

theorem isWeaklyInaccessible_subtype_of_AC [U ⊧ₘ* 𝗔𝗖] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {κ : U} (hκ : IsZFAlephWeaklyInaccessible κ.val) : IsWeaklyInaccessible κ :=
  isWeaklyInaccessible_subtype_of_hasChoice hU (models_AC_iff.mp inferInstance) hκ

theorem isInaccessible_subtype_of_AC [U ⊧ₘ* 𝗔𝗖] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {κ : U} (hκ : IsInaccessible κ.val) : IsInaccessible κ :=
  isInaccessible_subtype_of_hasChoice hU (models_AC_iff.mp inferInstance) hκ

/-! #### 5. Convenience Wrappers for Inner Models Containing All Ordinals -/

theorem mem_cumulativeHierarchy_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {α : V} (hα : IsOrdinal α) (x : V) :
    x ∈ (cumulativeHierarchy (⟨α, hOrd α hα⟩ : U)).val ↔ x ∈ cumulativeHierarchy α ∧ x ∈ U :=
  mem_cumulativeHierarchy_subtype_val hU ((isOrdinal_subtype_iff hU ⟨α, hOrd α hα⟩).mpr hα) x

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem isCardinal_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκ : IsCardinal κ) :
    IsCardinal (⟨κ, hOrd κ hκ.1⟩ : U) :=
  isCardinal_subtype_of_val hU (κ := ⟨κ, hOrd κ hκ.1⟩) hκ

theorem isAlephLimitCardinal_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκ : IsAlephLimitCardinal κ) :
    IsAlephLimitCardinal (⟨κ, hOrd κ hκ.1.1⟩ : U) :=
  isAlephLimitCardinal_subtype_of_val hU (κ := ⟨κ, hOrd κ hκ.1.1⟩) hκ

theorem card_le_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {α : V} (hα : IsOrdinal α) :
    card α ⊆ (card (⟨α, hOrd α hα⟩ : U)).val :=
  card_val_subset_card_subtype_of_isOrdinal hU (α := (⟨α, hOrd α hα⟩ : U))
    ((isOrdinal_subtype_iff hU ⟨α, hOrd α hα⟩).mpr hα)

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem cofinality_le_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {α : V} (hα : IsLimitOrdinal α) :
    cofinality α ⊆ (cofinality (⟨α, hOrd α hα.1⟩ : U)).val :=
  cofinality_val_subset_cofinality_subtype hU (α := (⟨α, hOrd α hα.1⟩ : U))
    ((isLimitOrdinal_subtype_iff hU ⟨α, hOrd α hα.1⟩).mpr hα)

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem isRegular_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκOrd : IsOrdinal κ) (hReg : IsRegular κ) :
    IsRegular (⟨κ, hOrd κ hκOrd⟩ : U) :=
  isRegular_subtype_of_val hU (κ := ⟨κ, hOrd κ hκOrd⟩) hκOrd hReg

theorem isZFAlephWeaklyInaccessible_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκ : IsZFAlephWeaklyInaccessible κ) :
    IsZFAlephWeaklyInaccessible (⟨κ, hOrd κ hκ.1.1.1⟩ : U) :=
  isZFAlephWeaklyInaccessible_subtype_of_val hU (κ := ⟨κ, hOrd κ hκ.1.1.1⟩) hκ

theorem isLimitCardinal_innerModel_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) (hAC : HasChoice U) {κ : V}
    (hκ : IsAlephLimitCardinal κ) :
    IsLimitCardinal (⟨κ, hOrd κ hκ.1.1⟩ : U) :=
  isLimitCardinal_subtype_of_hasChoice hU hAC (κ := ⟨κ, hOrd κ hκ.1.1⟩) hκ

theorem isWeaklyInaccessible_innerModel_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) (hAC : HasChoice U) {κ : V}
    (hκ : IsZFAlephWeaklyInaccessible κ) :
    IsWeaklyInaccessible (⟨κ, hOrd κ hκ.1.1.1⟩ : U) :=
  isWeaklyInaccessible_subtype_of_hasChoice hU hAC (κ := ⟨κ, hOrd κ hκ.1.1.1⟩) hκ

theorem isInaccessible_innerModel_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) (hAC : HasChoice U) {κ : V}
    (hκ : IsInaccessible κ) :
    IsInaccessible (⟨κ, hOrd κ hκ.1.1.1⟩ : U) :=
  isInaccessible_subtype_of_hasChoice hU hAC (κ := ⟨κ, hOrd κ hκ.1.1.1⟩) hκ

end TransitiveInnerModel

end LO.FirstOrder.SetTheory
