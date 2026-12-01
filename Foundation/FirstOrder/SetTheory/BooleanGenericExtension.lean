module

public import Foundation.FirstOrder.SetTheory.BooleanGenericValuation
public import Foundation.FirstOrder.SetTheory.BooleanUniverseOrdinals
public import Foundation.FirstOrder.SetTheory.BooleanUniverseZFC

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-! ### Boolean-Algebra Generic Extension `M[G]`, Truth Lemma, `ZF(C)`, Ordinals, and Minimality

Given an ambient model `V ⊧ ZF`, a transitive model `M ⊆ V` of `ZF`, a complete Boolean algebra
`(B, j, m, c, z, o)` inside `M`, and an `M`-generic filter `G ⊆ B` in `V`
(`IsGenericBooleanFilterOn G B j m c z o`), we define the Boolean generic extension
$$M[G] = \{ \mathrm{vbVal}\; G\; x.val \mid x \in M^B \}$$
(`GenericExtension M B G : Set V`) and prove in pure ambient `ZF`:

1. **Transitivity & Containment of `M`**: `genericExtension_transitive`,
   `genericExtension_nonempty`, `subset_genericExtension` (`M ⊆ M[G]`).
2. **Truth Lemma**: `eval_genericExtension_iff` and `models_genericExtension_iff`:
   for every formula `φ` and `B`-name parameters `e, ε`,
   $$M[G] \models \varphi(\mathrm{vbVal}\; G\; e, \mathrm{vbVal}\; G\; \varepsilon) \iff \llbracket \varphi(e, \varepsilon) \rrbracket^{M^B} \in G.$$
3. **`ZF` and `ZFC` in `M[G]`**: `genericExtension_models_Z`, `genericExtension_models_ZF`, and
   under `HasChoice M`, `genericExtension_models_AC`, `genericExtension_models_ZFC`, and
   `genericExtension_hasChoice`.
4. **Same ordinals**: `genericExtension_mem_M_of_isOrdinal` and `genericExtension_ordinal_iff`,
   using `vbOrdinal_isBooleanJoin_set`.
5. **`G ∈ M[G]`**: via the canonical name `vbGenericName B o = { ⟨b̌, b⟩ₖ | b ∈ B } ∈ M^B`
   (`vbVal_vbGenericName`, `filter_mem_genericExtension`).
6. **Minimality**: `vbVal_subtype_val` (absoluteness of `vbVal` for transitive `ZF` models) and
   `genericExtension_minimal`: every transitive model `N ⊧ ZF` with `M ⊆ N` and `G ∈ N` satisfies
   `GenericExtension M B G ⊆ N`. -/

/-! ### Part 1: Bare-`V` Helpers (Check Injectivity, Canonical Name `Ġ`, Ordinal Join Set, Absoluteness Helper) -/

section BareVHelpers
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Canonical check-name embedding `vbCheck o` is injective on `V` (pure `ZF`, independent of `o`). -/
theorem vbCheck_injective (o : V) : ∀ {x y : V}, vbCheck o x = vbCheck o y → x = y := by
  letI := vbCheck.definable o
  have hAll : ∀ x : V, ∀ y : V, vbCheck o x = vbCheck o y → x = y := by
    apply membership_induction (P := fun x : V ↦ ∀ y : V, vbCheck o x = vbCheck o y → x = y)
      (by definability)
    intro x ih y hEq
    ext z
    constructor
    · intro hzx
      have hzDom : vbCheck o z ∈ domain (vbCheck o y) := by
        rw [← hEq]
        exact mem_domain_vbCheck_iff.mpr ⟨z, hzx, rfl⟩
      obtain ⟨w, hwy, hzw⟩ := mem_domain_vbCheck_iff.mp hzDom
      have : z = w := ih z hzx w hzw
      exact this ▸ hwy
    · intro hzy
      have hzDom : vbCheck o z ∈ domain (vbCheck o x) := by
        rw [hEq]
        exact mem_domain_vbCheck_iff.mpr ⟨z, hzy, rfl⟩
      obtain ⟨w, hwx, hzw⟩ := mem_domain_vbCheck_iff.mp hzDom
      have : w = z := ih w hwx z hzw.symm
      exact this ▸ hwx
  intro x y hEq
  exact hAll x y hEq

/-- The canonical `B`-name `Ġ = { ⟨b̌, b⟩ₖ | b ∈ B }` for a generic filter on `B`. -/
noncomputable def vbGenericName (B o : V) : V :=
  repl B (fun b p ↦ p = ⟨vbCheck o b, b⟩ₖ) (by letI := vbCheck.definable o; definability)
    (fun b ↦ ⟨⟨vbCheck o b, b⟩ₖ, rfl, fun _ h ↦ h⟩)

theorem mem_vbGenericName_iff {B o p : V} :
    p ∈ vbGenericName B o ↔ ∃ b ∈ B, p = ⟨vbCheck o b, b⟩ₖ := mem_repl_iff

@[simp] theorem kpair_mem_vbGenericName_iff {B o t b : V} :
    ⟨t, b⟩ₖ ∈ vbGenericName B o ↔ b ∈ B ∧ t = vbCheck o b := by
  rw [mem_vbGenericName_iff]
  constructor
  · rintro ⟨b', hb'B, hEq⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj hEq
    exact ⟨hb'B, rfl⟩
  · rintro ⟨hbB, rfl⟩
    exact ⟨b, hbB, rfl⟩

@[simp] theorem mem_domain_vbGenericName_iff {B o t : V} :
    t ∈ domain (vbGenericName B o) ↔ ∃ b ∈ B, t = vbCheck o b := by
  rw [mem_domain_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hbB, rfl⟩ := kpair_mem_vbGenericName_iff.mp hb
    exact ⟨b, hbB, rfl⟩
  · rintro ⟨b, hbB, rfl⟩
    exact ⟨b, kpair_mem_vbGenericName_iff.mpr ⟨hbB, rfl⟩⟩

theorem vbGenericName_mem_function (B o : V) :
    vbGenericName B o ∈ B ^ domain (vbGenericName B o) := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨b, hbB, rfl⟩ := mem_vbGenericName_iff.mp hp
    exact kpair_mem_iff.mpr ⟨mem_domain_vbGenericName_iff.mpr ⟨b, hbB, rfl⟩, hbB⟩
  · intro t ht
    obtain ⟨b, hbB, rfl⟩ := mem_domain_vbGenericName_iff.mp ht
    refine ExistsUnique.intro b (kpair_mem_vbGenericName_iff.mpr ⟨hbB, rfl⟩) ?_
    intro b' hb'
    obtain ⟨_, hEq⟩ := kpair_mem_vbGenericName_iff.mp hb'
    exact vbCheck_injective o hEq.symm

theorem vbGenericName_isFunction (B o : V) : IsFunction (vbGenericName B o) :=
  ⟨domain (vbGenericName B o), B, vbGenericName_mem_function B o⟩

theorem vbGenericName_apply {B o b : V} (hb : b ∈ B) :
    (vbGenericName B o) ‘ (vbCheck o b) = b :=
  value_eq_of_kpair_mem (vbGenericName_mem_function B o)
    (kpair_mem_vbGenericName_iff.mpr ⟨hb, rfl⟩)

theorem vbGenericName_inBooleanUniverse {B j m c z o : V}
    (hB : IsBooleanAlgebraOn B j m c z o) :
    InBooleanUniverse B (vbGenericName B o) := by
  apply inBooleanUniverse_of_function_to_carrier (vbGenericName_mem_function B o)
  intro t ht
  obtain ⟨b, _, rfl⟩ := mem_domain_vbGenericName_iff.mp ht
  exact vbCheck_inBooleanUniverse hB b

/-- Existential set-join wrapper around `vbOrdinal_isBooleanJoin_set`, avoiding `letI` issues inside
transitive subtype models. -/
theorem vbOrdinal_exists_joinSet {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    ∃ H : V, H ⊆ B ∧
      (∀ b, b ∈ H ↔ ∃ α : V, IsOrdinal α ∧ b = vbEqVal B j m c z x (vbCheck o α)) ∧
      IsBooleanJoin B m c z H (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn) := by
  letI := vbCheck.definable o
  letI := vbEqVal.definable B j m c z
  let H : V := {b ∈ B ; ∃ α : V, IsOrdinal α ∧ b = vbEqVal B j m c z x (vbCheck o α)}
  refine ⟨H, sep_subset, ?_, vbOrdinal_isBooleanJoin_set hComp hx⟩
  intro b
  simp only [H, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨α, hα, rfl⟩
    exact ⟨vbEqVal_mem hComp hx (vbCheck_inBooleanUniverse hComp.1 α), α, hα, rfl⟩

/-- Helper definable subset of `T` for proving absoluteness of `vbVal` across transitive `ZF`
models (kept in bare `V` so `definability` never inspects `Subtype`). -/
noncomputable def vbValBadAbsSet (G T vF : V) : V :=
  {y ∈ T ; vF ‘ y ≠ vbVal G y}

@[simp] theorem mem_vbValBadAbsSet_iff {G T vF y : V} :
    y ∈ vbValBadAbsSet G T vF ↔ y ∈ T ∧ vF ‘ y ≠ vbVal G y := mem_sep_iff

end BareVHelpers

/-! ### Part 2: Subtype Congruence Helpers & Absoluteness of `vbVal` -/

section SubtypeCongrAndAbs
variable {V : Type*} [SetStructure V]

/-- Congruence of `Semiformula.Evalm` across propositionally equal subsets `S₁ = S₂` of `V`. -/
theorem evalm_subtype_congr {S₁ S₂ : Set V} (hEq : S₁ = S₂)
    {ξ : Type*} {n : ℕ} (e₁ : Fin n → S₁) (ε₁ : ξ → S₁)
    (e₂ : Fin n → S₂) (ε₂ : ξ → S₂)
    (he : ∀ i, (e₁ i).val = (e₂ i).val) (hε : ∀ a, (ε₁ a).val = (ε₂ a).val)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    Semiformula.Evalm S₁ e₁ ε₁ φ ↔ Semiformula.Evalm S₂ e₂ ε₂ φ := by
  subst hEq
  have he' : e₁ = e₂ := funext fun i ↦ Subtype.ext (he i)
  have hε' : ε₁ = ε₂ := funext fun a ↦ Subtype.ext (hε a)
  subst he'; subst hε'; rfl

theorem models_subtype_congr {S₁ S₂ : Set V} [Nonempty S₁] [Nonempty S₂]
    (hEq : S₁ = S₂) {σ : Sentence ℒₛₑₜ} :
    S₁ ⊧ₘ σ ↔ S₂ ⊧ₘ σ := by
  subst hEq; rfl

theorem modelsTheory_subtype_congr {S₁ S₂ : Set V} [Nonempty S₁] [Nonempty S₂]
    (hEq : S₁ = S₂) {T : Theory ℒₛₑₜ} :
    S₁ ⊧ₘ* T ↔ S₂ ⊧ₘ* T := by
  subst hEq; rfl

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- **Absoluteness of `vbVal`** for any transitive model `N ⊧ ZF` inside `V`:
if `G, x ∈ N`, then `(vbVal G x)^N = vbVal G.val x.val`. -/
theorem vbVal_subtype_val {N : Set V} [Nonempty N] [N ⊧ₘ* 𝗭] [N ⊧ₘ* 𝗭𝗙]
    (hN : ∀ a ∈ N, ∀ b ∈ a, b ∈ N) (G x₀ : N) :
    (vbVal G x₀).val = vbVal G.val x₀.val := by
  let T : N := transitiveClosure ({x₀} : N)
  have hx₀T : x₀ ∈ T := subset_transitiveClosure ({x₀} : N) x₀ (mem_singleton_iff.mpr rfl)
  have hTTrans : IsTransitive T := transitiveClosure.isTransitive ({x₀} : N)
  let vN : N := classFunctionRestriction (vbVal G) (vbVal.definable G) T
  have hvVal (y : N) (hyT : y ∈ T) : vN.val ‘ y.val = (vbVal G y).val := by
    rw [← value_subtype_val hN vN y]
    congr 1
    letI := classFunctionRestriction.isFunction (vbVal G) (vbVal.definable G) T
    exact value_eq_of_kpair_mem (IsFunction.mem_function vN)
      (kpair_mem_classFunctionRestriction.mpr ⟨hyT, rfl⟩)
  let Bad : V := vbValBadAbsSet G.val T.val vN.val
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    obtain ⟨y₀, hy₀⟩ := ne_empty_iff_isNonempty.mp hNe
    obtain ⟨y, hyBad, hMin⟩ :=
      domainMem_isWellFoundedClassRelation.minimal Bad (fun _ _ ↦ trivial) ⟨y₀, hy₀⟩
    obtain ⟨hyTVal, hyNe⟩ := mem_vbValBadAbsSet_iff.mp hyBad
    let yN : N := ⟨y, hN T.val T.property y hyTVal⟩
    apply hyNe
    rw [hvVal yN hyTVal]
    ext w
    rw [mem_vbVal_iff]
    constructor
    · intro hw
      let wN : N := ⟨w, hN (vbVal G yN).val (vbVal G yN).property w hw⟩
      obtain ⟨tN, htDom, ⟨bN, hbG, htb⟩, hwEq⟩ := (mem_vbVal_iff G yN wN).mp hw
      have htT : tN ∈ T := by
        have ht1 : tN ∈ ({tN} : N) := mem_singleton_iff.mpr rfl
        have ht2 : ({tN} : N) ∈ ⟨tN, bN⟩ₖ := by
          simp only [kpair, pair_eq_doubleton, mem_doubleton_iff, true_or]
        exact hTTrans.transitive _ (hTTrans.transitive _ (hTTrans.transitive yN hyTVal _ htb) _ ht2) _ ht1
      have htDomV : tN.val ∈ domain y := (domain_subtype_val hN yN) ▸ htDom
      have htGood : vN.val ‘ tN.val = vbVal G.val tN.val := by
        by_contra hDiff
        exact hMin tN.val (mem_vbValBadAbsSet_iff.mpr ⟨htT, hDiff⟩) htDomV
      rw [hvVal tN htT] at htGood
      refine ⟨tN.val, htDomV, ⟨bN.val, hbG, (kpair_mem_subtype_iff hN yN tN bN).mp htb⟩, ?_⟩
      exact (congrArg Subtype.val hwEq).trans htGood
    · rintro ⟨t, htDomV, ⟨b, hbG, htbV⟩, rfl⟩
      have htDom : t ∈ (domain yN).val := (domain_subtype_val hN yN).symm ▸ htDomV
      let tN : N := ⟨t, hN _ (domain yN).property t htDom⟩
      let bN : N := ⟨b, hN G.val G.property b hbG⟩
      have htb : ⟨tN, bN⟩ₖ ∈ yN := (kpair_mem_subtype_iff hN yN tN bN).mpr htbV
      have htT : tN ∈ T := by
        have ht1 : tN ∈ ({tN} : N) := mem_singleton_iff.mpr rfl
        have ht2 : ({tN} : N) ∈ ⟨tN, bN⟩ₖ := by
          simp only [kpair, pair_eq_doubleton, mem_doubleton_iff, true_or]
        exact hTTrans.transitive _ (hTTrans.transitive _ (hTTrans.transitive yN hyTVal _ htb) _ ht2) _ ht1
      have htGood : vN.val ‘ tN.val = vbVal G.val tN.val := by
        by_contra hDiff
        exact hMin tN.val (mem_vbValBadAbsSet_iff.mpr ⟨htT, hDiff⟩) htDomV
      rw [hvVal tN htT] at htGood
      rw [← htGood]
      exact (mem_vbVal_iff G yN (vbVal G tN)).mpr ⟨tN, htDom, ⟨bN, hbG, htb⟩, rfl⟩
  by_contra hFail
  have hInBad : x₀.val ∈ Bad :=
    mem_vbValBadAbsSet_iff.mpr ⟨hx₀T, by rw [hvVal x₀ hx₀T]; exact hFail⟩
  rw [hBadEmpty] at hInBad
  exact not_mem_empty hInBad

end SubtypeCongrAndAbs

/-! ### Part 3: Boolean Generic Extension `M[G]`, Truth Lemma, `ZF(C)`, Ordinals, `G ∈ M[G]`, and Minimality -/

section BooleanGenericExtension
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙]

/-- The Boolean generic extension `M[G] = { vbVal G x.val | x ∈ M^B }` as a subclass of `V`. -/
def GenericExtension (M : Set V) [Nonempty M] [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙] (B : M) (G : V) : Set V :=
  { y : V | ∃ x : M, InBooleanUniverse B x ∧ y = vbVal G x.val }

theorem vbVal_mem_genericExtension {B : M} {G : V} {x : M} (hx : InBooleanUniverse B x) :
    vbVal G x.val ∈ GenericExtension M B G :=
  ⟨x, hx, rfl⟩

/-- `GenericExtension M B G` is a transitive class in `V`. -/
theorem genericExtension_transitive (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (B : M) (G : V) :
    ∀ a ∈ GenericExtension M B G, ∀ b ∈ a, b ∈ GenericExtension M B G := by
  rintro a ⟨x, hxVB, rfl⟩ b hb
  have hxFunV : IsFunction x.val :=
    (isFunction_subtype_iff hM x).mp (isFunction_of_inBooleanUniverse hxVB)
  obtain ⟨t, htDomV, _, rfl⟩ := (mem_vbVal_iff_of_isFunction hxFunV).mp hb
  have htDom : t ∈ (domain x).val := (domain_subtype_val hM x).symm ▸ htDomV
  let tM : M := ⟨t, hM _ (domain x).property t htDom⟩
  exact ⟨tM, inBooleanUniverse_of_mem_domain hxVB htDom, rfl⟩

/-- `GenericExtension M B G` is nonempty (contains `vbVal G (∅ : M).val`). -/
instance genericExtension_nonempty (B : M) (G : V) :
    Nonempty (GenericExtension M B G) := by
  have hEmptyVB : InBooleanUniverse B (∅ : M) := by
    refine ⟨succ (0 : M), IsOrdinal.succ (α := (0 : M)), ?_⟩
    rw [vbStage_succ B IsOrdinal.zero, mem_vbSuccStep_iff_domain_range]
    have hFun : IsFunction (∅ : M) := ⟨∅, ∅, by
      apply mem_function.intro
      · intro p hp; exact (not_mem_empty hp).elim
      · intro x hx; exact (not_mem_empty hx).elim⟩
    refine ⟨hFun, fun t ht ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨b, htb⟩ := mem_domain_iff.mp ht; exact (not_mem_empty htb).elim
    · obtain ⟨a, hab⟩ := mem_range_iff.mp hy; exact (not_mem_empty hab).elim
  exact ⟨⟨vbVal G (∅ : M).val, ⟨(∅ : M), hEmptyVB, rfl⟩⟩⟩

/-- Every element of `M` belongs to `GenericExtension M B G` (via its check name `x̌`). -/
theorem subset_genericExtension (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hB : IsBooleanAlgebraOn B j m c z o) (hoG : o.val ∈ G) :
    M ⊆ GenericExtension M B G := by
  intro x hxM
  let xM : M := ⟨x, hxM⟩
  exact ⟨vbCheck o xM, vbCheck_inBooleanUniverse hB xM, (vbVal_check hM hoG xM).symm⟩

private theorem genericExtension_semiterm_val {B : M} {G : V} {ξ : Type*} {n : ℕ}
    (e : Fin n → M) (ε : ξ → M)
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (t : Semiterm ℒₛₑₜ ξ n) :
    (Semiterm.valm (GenericExtension M B G)
      (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
      (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩) t).val =
      vbVal G (Semiterm.valm M e ε t).val := by
  cases t with
  | bvar i => rfl
  | fvar a => rfl
  | func f _ => exact Empty.elim f

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] [M ⊧ₘ* 𝗭𝗙] in
private theorem semiterm_val_inBooleanUniverse {B : M} {ξ : Type*} {n : ℕ}
    (e : Fin n → M) (ε : ξ → M)
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (t : Semiterm ℒₛₑₜ ξ n) :
    InBooleanUniverse B (Semiterm.valm M e ε t) := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

/-- **Truth Lemma for Boolean Generic Extensions (pure `ZF`)**:
a formula holds in `M[G]` at the `G`-valuations of `B`-names `e, ε` if and only if its Boolean
truth value in `M^B` belongs to `G`. -/
theorem eval_genericExtension_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) (e : Fin n → M) (ε : ξ → M)
      (_he : ∀ i, InBooleanUniverse B (e i)) (_hε : ∀ a, InBooleanUniverse B (ε a)),
      Semiformula.Evalm (GenericExtension M B G)
        (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (_he i)⟩)
        (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (_hε a)⟩) φ ↔
        (vbFormulaVal B j m c z o e ε φ).val ∈ G := by
  have hB := hComp.1
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  have hU := hGen.isUltrafilter hM hB
  intro n φ
  induction φ with
  | verum =>
    intro e ε _ _
    change True ↔ o.val ∈ G
    exact ⟨fun _ ↦ hGen.1.one_mem, fun _ ↦ trivial⟩
  | falsum =>
    intro e ε _ _
    change False ↔ z.val ∈ G
    exact ⟨False.elim, hGen.1.zero_not_mem⟩
  | rel r v =>
    intro e ε he hε
    cases r with
    | eq =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hSub :
          Semiformula.Evalm (GenericExtension M B G)
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.rel Language.Set.Rel.eq v) ↔
            vbVal G (Semiterm.valm M e ε (v 0)).val = vbVal G (Semiterm.valm M e ε (v 1)).val := by
        change (Semiterm.valm (GenericExtension M B G) _ _ (v 0)) =
            (Semiterm.valm (GenericExtension M B G) _ _ (v 1)) ↔ _
        rw [← Subtype.val_injective.eq_iff, genericExtension_semiterm_val e ε he hε,
          genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      exact vbVal_eq_iff_vbEqVal_mem hM hComp hGen ht0 ht1
    | mem =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hSub :
          Semiformula.Evalm (GenericExtension M B G)
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.rel Language.Set.Rel.mem v) ↔
            vbVal G (Semiterm.valm M e ε (v 0)).val ∈ vbVal G (Semiterm.valm M e ε (v 1)).val := by
        change (Semiterm.valm (GenericExtension M B G) _ _ (v 0)).val ∈
            (Semiterm.valm (GenericExtension M B G) _ _ (v 1)).val ↔ _
        rw [genericExtension_semiterm_val e ε he hε, genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      exact vbVal_mem_iff_vbMemVal_mem hM hComp hGen ht0 ht1
  | nrel r v =>
    intro e ε he hε
    cases r with
    | eq =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hEqB : vbEqVal B j m c z (Semiterm.valm M e ε (v 0)) (Semiterm.valm M e ε (v 1)) ∈ B :=
        vbEqVal_mem hComp ht0 ht1
      have hSub :
          Semiformula.Evalm (GenericExtension M B G)
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.nrel Language.Set.Rel.eq v) ↔
            vbVal G (Semiterm.valm M e ε (v 0)).val ≠ vbVal G (Semiterm.valm M e ε (v 1)).val := by
        change (Semiterm.valm (GenericExtension M B G) _ _ (v 0)) ≠
            (Semiterm.valm (GenericExtension M B G) _ _ (v 1)) ↔ _
        rw [← Subtype.val_injective.ne_iff, genericExtension_semiterm_val e ε he hε,
          genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      change _ ↔ (c ‘ (vbEqVal B j m c z (Semiterm.valm M e ε (v 0))
        (Semiterm.valm M e ε (v 1)))).val ∈ G
      rw [value_subtype_val hM, hBV.ultrafilter_compl_mem_iff hU hEqB]
      exact not_congr (vbVal_eq_iff_vbEqVal_mem hM hComp hGen ht0 ht1)
    | mem =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hMemB : vbMemVal B j m c z (Semiterm.valm M e ε (v 0)) (Semiterm.valm M e ε (v 1)) ∈ B :=
        vbMemVal_mem hComp ht0 ht1
      have hSub :
          Semiformula.Evalm (GenericExtension M B G)
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.nrel Language.Set.Rel.mem v) ↔
            vbVal G (Semiterm.valm M e ε (v 0)).val ∉ vbVal G (Semiterm.valm M e ε (v 1)).val := by
        change (Semiterm.valm (GenericExtension M B G) _ _ (v 0)).val ∉
            (Semiterm.valm (GenericExtension M B G) _ _ (v 1)).val ↔ _
        rw [genericExtension_semiterm_val e ε he hε, genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      change _ ↔ (c ‘ (vbMemVal B j m c z (Semiterm.valm M e ε (v 0))
        (Semiterm.valm M e ε (v 1)))).val ∈ G
      rw [value_subtype_val hM, hBV.ultrafilter_compl_mem_iff hU hMemB]
      exact not_congr (vbVal_mem_iff_vbMemVal_mem hM hComp hGen ht0 ht1)
  | and φ ψ ihφ ihψ =>
    intro e ε he hε
    have hφB : vbFormulaVal B j m c z o e ε φ ∈ B := vbFormulaVal_mem hComp he hε φ
    have hψB : vbFormulaVal B j m c z o e ε ψ ∈ B := vbFormulaVal_mem hComp he hε ψ
    change (Semiformula.Evalm (GenericExtension M B G) _ _ φ ∧
        Semiformula.Evalm (GenericExtension M B G) _ _ ψ) ↔
        (m ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ).val ∈ G
    rw [value_subtype_val hM, transitiveSubtype_kpair_val hM,
      hBV.filter_meet_mem_iff hGen.1 hφB hψB]
    exact and_congr (ihφ e ε he hε) (ihψ e ε he hε)
  | or φ ψ ihφ ihψ =>
    intro e ε he hε
    have hφB : vbFormulaVal B j m c z o e ε φ ∈ B := vbFormulaVal_mem hComp he hε φ
    have hψB : vbFormulaVal B j m c z o e ε ψ ∈ B := vbFormulaVal_mem hComp he hε ψ
    change (Semiformula.Evalm (GenericExtension M B G) _ _ φ ∨
        Semiformula.Evalm (GenericExtension M B G) _ _ ψ) ↔
        (j ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ).val ∈ G
    rw [value_subtype_val hM, transitiveSubtype_kpair_val hM,
      hBV.ultrafilter_join_mem_iff hU hφB hψB]
    exact or_congr (ihφ e ε he hε) (ihψ e ε he hε)
  | all φ ih =>
    intro e ε he hε
    obtain ⟨H, hHB, hH, hMeet⟩ := vbFormulaVal_all_exists_meetSet hComp he hε φ
    change (∀ y : GenericExtension M B G,
        Semiformula.Evalm (GenericExtension M B G)
          (y :> fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
          (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩) φ) ↔
        (vbFormulaVal B j m c z o e ε (∀⁰ φ)).val ∈ G
    rw [hGen.meet_mem_iff hM hB hHB hMeet]
    constructor
    · intro hAll a haH
      obtain ⟨u, huVB, rfl⟩ := (hH a).mp haH
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hInst := hAll ⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩
      have hCons :
          ((⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ : GenericExtension M B G) :>
            fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hInst
      exact (ih (u :> e) ε he' hε).mp hInst
    · intro hAll y
      obtain ⟨u, huVB, hyEq⟩ := y.property
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hValG : (vbFormulaVal B j m c z o (u :> e) ε φ).val ∈ G :=
        hAll _ ((hH _).mpr ⟨u, huVB, rfl⟩)
      have hInst := (ih (u :> e) ε he' hε).mpr hValG
      have hEqY : y = ⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ := Subtype.ext hyEq
      have hCons :
          (y :> fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        rw [hEqY]; funext i; cases i using Fin.cases <;> rfl
      rwa [hCons]
  | exs φ ih =>
    intro e ε he hε
    obtain ⟨H, hHB, hH, hJoin⟩ := vbFormulaVal_exs_exists_joinSet hComp he hε φ
    change (∃ y : GenericExtension M B G,
        Semiformula.Evalm (GenericExtension M B G)
          (y :> fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
          (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩) φ) ↔
        (vbFormulaVal B j m c z o e ε (∃⁰ φ)).val ∈ G
    rw [hGen.join_mem_iff hM hB hHB hJoin]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u, huVB, hyEq⟩ := y.property
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hEqY : y = ⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ := Subtype.ext hyEq
      have hCons :
          (y :> fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        rw [hEqY]; funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hy
      exact ⟨_, (hH _).mpr ⟨u, huVB, rfl⟩, (ih (u :> e) ε he' hε).mp hy⟩
    · rintro ⟨a, haH, haG⟩
      obtain ⟨u, huVB, rfl⟩ := (hH a).mp haH
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hInst := (ih (u :> e) ε he' hε).mpr haG
      refine ⟨⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩, ?_⟩
      have hCons :
          ((⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ : GenericExtension M B G) :>
            fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hCons]

/-- Sentence Truth Lemma: `M[G] ⊧ₘ σ ↔ ⟦σ⟧^{M^B} ∈ G`. -/
theorem models_genericExtension_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (σ : Sentence ℒₛₑₜ) :
    GenericExtension M B G ⊧ₘ σ ↔
      (vbFormulaVal B j m c z o ![] Empty.elim σ).val ∈ G := by
  let e0 : Fin 0 → M := ![]
  let ε0 : Empty → M := Empty.elim
  have he0 : ∀ i : Fin 0, InBooleanUniverse B (e0 i) := fun i ↦ Fin.elim0 i
  have hε0 : ∀ a : Empty, InBooleanUniverse B (ε0 a) := fun a ↦ Empty.elim a
  have hTruth := eval_genericExtension_iff hM hComp hGen σ e0 ε0 he0 hε0
  have heEq :
      (fun i : Fin 0 ↦ (⟨vbVal G (e0 i).val,
        vbVal_mem_genericExtension (he0 i)⟩ : GenericExtension M B G)) = ![] :=
    funext fun i ↦ Fin.elim0 i
  have hεEq :
      (fun a : Empty ↦ (⟨vbVal G (ε0 a).val,
        vbVal_mem_genericExtension (hε0 a)⟩ : GenericExtension M B G)) = Empty.elim :=
    funext fun a ↦ Empty.elim a
  rw [heEq, hεEq] at hTruth
  rw [models_iff]
  exact hTruth

/-- Every theory whose axioms evaluate to `o` in `M^B` holds in `M[G]`. -/
theorem genericExtension_models_of_vbModels
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T) :
    GenericExtension M B G ⊧ₘ* T := by
  constructor
  intro σ hσ
  apply (models_genericExtension_iff hM hComp hGen σ).mpr
  change (vbFormulaValSentence B j m c z o σ).val ∈ G
  rw [hT σ hσ]
  exact hGen.1.one_mem

/-- `GenericExtension M B G` satisfies `Z` (pure `ZF`). -/
theorem genericExtension_models_Z
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    GenericExtension M B G ⊧ₘ* 𝗭 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_Z hComp)

/-- `GenericExtension M B G` satisfies `ZF` (pure `ZF`). -/
theorem genericExtension_models_ZF
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    GenericExtension M B G ⊧ₘ* 𝗭𝗙 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_ZF hComp)

/-- If `M` satisfies Choice (`HasChoice M`), then `GenericExtension M B G` satisfies `AC`. -/
theorem genericExtension_models_AC
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) (hAC : HasChoice M) :
    GenericExtension M B G ⊧ₘ* 𝗔𝗖 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_AC hComp hAC)

/-- If `M` satisfies Choice (`HasChoice M`), then `GenericExtension M B G` satisfies `ZFC`. -/
theorem genericExtension_models_ZFC
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) (hAC : HasChoice M) :
    GenericExtension M B G ⊧ₘ* 𝗭𝗙𝗖 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_ZFC hComp hAC)

/-- If `M` satisfies Choice (`HasChoice M`), then `HasChoice (GenericExtension M B G)`. -/
theorem genericExtension_hasChoice
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) (hAC : HasChoice M)
    [GenericExtension M B G ⊧ₘ* 𝗭] :
    HasChoice (GenericExtension M B G) := by
  haveI : GenericExtension M B G ⊧ₘ* 𝗔𝗖 := genericExtension_models_AC hM hComp hGen hAC
  exact models_AC_iff.mp inferInstance

/-- Every ordinal in `GenericExtension M B G` already belongs to `M` (pure `ZF`). -/
theorem genericExtension_mem_M_of_isOrdinal
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {α : V} (hαExt : α ∈ GenericExtension M B G) (hαOrd : IsOrdinal α) :
    α ∈ M := by
  obtain ⟨x, hxVB, rfl⟩ := hαExt
  let e1 : Fin 1 → M := ![x]
  let ε0 : Empty → M := Empty.elim
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B (e1 i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hxVB
    | succ j => exact Fin.elim0 j
  have hε0 : ∀ a : Empty, InBooleanUniverse B (ε0 a) := fun a ↦ Empty.elim a
  let yExt : GenericExtension M B G := ⟨vbVal G x.val, vbVal_mem_genericExtension hxVB⟩
  have hValVec : (fun i : Fin 1 ↦ ((![yExt] : Fin 1 → GenericExtension M B G) i).val) =
      ![vbVal G x.val] := by
    funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have hV : V ⊧/(fun i : Fin 1 ↦ ((![yExt] : Fin 1 → GenericExtension M B G) i).val)
      IsOrdinal.dfn := by
    rw [hValVec]
    exact (IsOrdinal.defined.eval_iff (M := V) ![vbVal G x.val]).mpr hαOrd
  have hEvalStd : Semiformula.Evalm (GenericExtension M B G) ![yExt] Empty.elim IsOrdinal.dfn :=
    (eval_isOrdinal_subtype_iff (genericExtension_transitive hM B G) ![yExt]).mpr hV
  have heEq :
      (fun i : Fin 1 ↦ (⟨vbVal G (e1 i).val,
        vbVal_mem_genericExtension (hx1 i)⟩ : GenericExtension M B G)) = ![yExt] := by
    funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have hεEq :
      (fun a : Empty ↦ (⟨vbVal G (ε0 a).val,
        vbVal_mem_genericExtension (hε0 a)⟩ : GenericExtension M B G)) = Empty.elim :=
    funext fun a ↦ Empty.elim a
  have hTruth := eval_genericExtension_iff hM hComp hGen IsOrdinal.dfn e1 ε0 hx1 hε0
  rw [heEq, hεEq] at hTruth
  have hOrdValG : (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn).val ∈ G :=
    hTruth.mp hEvalStd
  obtain ⟨H, hHB, hH, hJoin⟩ := vbOrdinal_exists_joinSet hComp hxVB
  obtain ⟨b, hbH, hbG⟩ := (hGen.join_mem_iff hM hComp.1 hHB hJoin).mp hOrdValG
  obtain ⟨γ, _, rfl⟩ := (hH b).mp hbH
  have hEq := (vbVal_eq_iff_vbEqVal_mem hM hComp hGen hxVB
    (vbCheck_inBooleanUniverse hComp.1 γ)).mpr hbG
  rw [vbVal_check hM hGen.1.one_mem γ] at hEq
  rw [hEq]
  exact γ.property

/-- `M` and `GenericExtension M B G` have the exact same ordinals. -/
theorem genericExtension_ordinal_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (α : V) :
    (α ∈ GenericExtension M B G ∧ IsOrdinal α) ↔ (α ∈ M ∧ IsOrdinal α) :=
  ⟨fun ⟨hExt, hOrd⟩ ↦ ⟨genericExtension_mem_M_of_isOrdinal hM hComp hGen hExt hOrd, hOrd⟩,
   fun ⟨hMem, hOrd⟩ ↦ ⟨subset_genericExtension hM hComp.1 hGen.1.one_mem hMem, hOrd⟩⟩

/-- The canonical name `vbGenericName B o` evaluates under `G` to `G` itself. -/
theorem vbVal_vbGenericName
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    vbVal G (vbGenericName B o).val = G := by
  have hFunV : IsFunction (vbGenericName B o).val :=
    (isFunction_subtype_iff hM (vbGenericName B o)).mp (vbGenericName_isFunction B o)
  ext y
  rw [mem_vbVal_iff_of_isFunction hFunV]
  constructor
  · rintro ⟨t, htDomV, hAppG, rfl⟩
    have htDom : t ∈ (domain (vbGenericName B o)).val :=
      (domain_subtype_val hM (vbGenericName B o)).symm ▸ htDomV
    let tM : M := ⟨t, hM _ (domain (vbGenericName B o)).property t htDom⟩
    obtain ⟨bM, hbB, htEq⟩ :=
      mem_domain_vbGenericName_iff.mp (show tM ∈ domain (vbGenericName B o) from htDom)
    have htVal : t = (vbCheck o bM).val := congrArg Subtype.val htEq
    rw [htVal, vbVal_check hM hGen.1.one_mem bM]
    have hApp : (vbGenericName B o).val ‘ (vbCheck o bM).val = bM.val := by
      rw [← value_subtype_val hM (vbGenericName B o) (vbCheck o bM), vbGenericName_apply hbB]
    rw [htVal, hApp] at hAppG
    exact hAppG
  · intro hyG
    have hyB : y ∈ B.val := hGen.1.subset_carrier y hyG
    let yM : M := ⟨y, hM B.val B.property y hyB⟩
    have hDomM : vbCheck o yM ∈ domain (vbGenericName B o) :=
      mem_domain_vbGenericName_iff.mpr ⟨yM, hyB, rfl⟩
    refine ⟨(vbCheck o yM).val, (domain_subtype_val hM (vbGenericName B o)) ▸ hDomM, ?_,
      (vbVal_check hM hGen.1.one_mem yM).symm⟩
    rw [← value_subtype_val hM (vbGenericName B o) (vbCheck o yM)]
    have hApp : (vbGenericName B o) ‘ (vbCheck o yM) = yM := vbGenericName_apply hyB
    rw [hApp]
    exact hyG

/-- The generic filter `G` belongs to `GenericExtension M B G`. -/
theorem filter_mem_genericExtension
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    G ∈ GenericExtension M B G :=
  ⟨vbGenericName B o, vbGenericName_inBooleanUniverse hB, (vbVal_vbGenericName hM hGen).symm⟩

/-- **Minimality of `GenericExtension M B G`** (pure `ZF`):
every transitive model `N ⊧ ZF` containing `M` and `G` contains `GenericExtension M B G`. -/
theorem genericExtension_minimal
    {G : V} {B : M}
    {N : Set V} [Nonempty N] [N ⊧ₘ* 𝗭] [N ⊧ₘ* 𝗭𝗙]
    (hN : ∀ a ∈ N, ∀ b ∈ a, b ∈ N)
    (hMN : M ⊆ N) (hGN : G ∈ N) :
    GenericExtension M B G ⊆ N := by
  rintro y ⟨x, _, rfl⟩
  let GN : N := ⟨G, hGN⟩
  let xN : N := ⟨x.val, hMN x.property⟩
  rw [← vbVal_subtype_val hN GN xN]
  exact (vbVal GN xN).property

end BooleanGenericExtension

end LO.FirstOrder.SetTheory
