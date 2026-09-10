module

public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Choice-free exponentiation comparisons

Exponentiation denotes the set of functions, not its possibly default-valued
`card`. In particular, no well-ordering of a power set is assumed. Graphs and
membership relations give the requisite encodings directly in ZF.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Direct image under an injection gives an injection between power sets.
The graph is obtained by Separation, without any choice principle. -/
lemma CardLE.power {X Y : V} (h : X ≤# Y) : ℘ X ≤# ℘ Y := by
  rcases h with ⟨e, he, heInj⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun A ↦ e “ A) := by definability
  have hMem : ∀ A ∈ ℘ X, (e “ A) ∈ ℘ Y := by
    intro A _hA
    apply mem_power_iff.mpr
    intro y hy
    rcases mem_image_iff.mp hy with ⟨x, _hx, hxy⟩
    exact (mem_of_mem_functions he hxy).2
  rcases graph_exists_mem_function_of_definableFunction
      (℘ X) (℘ Y) (fun A ↦ e “ A) hDef hMem with ⟨f, hf, hGraph⟩
  refine ⟨f, hf, ?_⟩
  intro A B C hAC hBC
  have hA := mem_power_iff.mp (mem_of_mem_functions hf hAC).1
  have hB := mem_power_iff.mp (mem_of_mem_functions hf hBC).1
  have hEq : (e “ A) = (e “ B) :=
    ((hGraph A (mem_of_mem_functions hf hAC).1 C).1 hAC).symm.trans
      ((hGraph B (mem_of_mem_functions hf hBC).1 C).1 hBC)
  have hSub : ∀ P Q : V, P ⊆ X → (e “ P) = (e “ Q) → P ⊆ Q := by
    intro P Q hPX hPQ x hx
    rcases exists_of_mem_function he x (hPX x hx) with ⟨y, _hy, hxy⟩
    have hyQ : y ∈ (e “ Q) := hPQ ▸ mem_image_iff.mpr ⟨x, hx, hxy⟩
    rcases mem_image_iff.mp hyQ with ⟨z, hz, hzy⟩
    exact (heInj x z y hxy hzy).symm ▸ hz
  ext x
  exact ⟨fun hx ↦ hSub A B hA hEq x hx, fun hx ↦ hSub B A hB hEq.symm x hx⟩

def compose.dfn : Semisentence ℒₛₑₜ 3 := f“C R S. ∀ p, p ∈ C ↔
  ∃ x y z, !kpair.dfn x y ∈ R ∧ !kpair.dfn y z ∈ S ∧ p = !kpair.dfn x z”

instance compose.defined : ℒₛₑₜ-function₂[V] compose via compose.dfn :=
  ⟨fun v ↦ by
    simp [compose.dfn]; simp only [mem_ext_iff, mem_compose_iff, exists_and_left]⟩
instance compose.definable : ℒₛₑₜ-function₂[V] compose := compose.defined.to_definable

/-- Exponentiation is monotone in the base under arbitrary injections.
Postcomposition with the given injection is itself injective. -/
lemma CardLE.function_base {A B : V} (h : A ≤# B) (X : V) : A ^ X ≤# B ^ X := by
  rcases h with ⟨e, he, heInj⟩
  rcases graph_exists_mem_function_of_definableFunction (A ^ X) (B ^ X) (fun f ↦ compose f e)
    (by definability) (fun f hf ↦ compose_function hf he) with ⟨F, hF, hGraph⟩
  refine ⟨F, hF, ?_⟩
  intro f g v hfv hgv
  have hf := (mem_of_mem_functions hF hfv).1
  have hg := (mem_of_mem_functions hF hgv).1
  have hEq : compose f e = compose g e :=
    ((hGraph f hf v).mp hfv).symm.trans ((hGraph g hg v).mp hgv)
  apply function_ext hf hg
  intro x hx y hy hxy
  rcases exists_of_mem_function he y hy with ⟨z, _hz, hyz⟩
  have hxz : ⟨x, z⟩ₖ ∈ compose g e := hEq ▸ kpair_mem_compose_iff.mpr ⟨y, hxy, hyz⟩
  rcases kpair_mem_compose_iff.mp hxz with ⟨y', hxy', hy'z⟩
  exact (heInj y y' z hyz hy'z).symm ▸ hxy'

/-- Encode a function with subset-valued outputs by its membership relation. -/
noncomputable def membershipCode (X Y f : V) : V :=
  {p ∈ Y ×ˢ X ; kpair.π₂ p ∈ f ‘ (kpair.π₁ p)}

def membershipCode.dfn : Semisentence ℒₛₑₜ 4 := f“C X Y f.
  ∀ p, p ∈ C ↔ p ∈ !prod.dfn Y X ∧ !kpair.π₂.dfn p ∈ !value.dfn f (!kpair.π₁.dfn p)”

instance membershipCode.defined : ℒₛₑₜ-function₃[V] membershipCode via membershipCode.dfn :=
  ⟨fun v ↦ by simp [membershipCode.dfn, membershipCode]; simp only [mem_ext_iff, mem_sep_iff]⟩
instance membershipCode.definable : ℒₛₑₜ-function₃[V] membershipCode := membershipCode.defined.to_definable

@[simp] lemma mem_membershipCode {X Y f y x : V} :
    ⟨y, x⟩ₖ ∈ membershipCode X Y f ↔ y ∈ Y ∧ x ∈ X ∧ x ∈ f ‘ y := by
  simp [membershipCode, and_assoc]

/-- The choice-free encoding `(℘ X)^Y ≤ ℘(Y × X)`. -/
lemma function_power_cardLE_power_prod (X Y : V) : (℘ X) ^ Y ≤# ℘ (Y ×ˢ X) := by
  rcases graph_exists_mem_function_of_definableFunction ((℘ X) ^ Y) (℘ (Y ×ˢ X))
    (membershipCode X Y) (by definability) (fun f _hf ↦ mem_power_iff.mpr sep_subset) with
    ⟨F, hF, hGraph⟩
  refine ⟨F, hF, ?_⟩
  intro f g v hfv hgv
  have hf := (mem_of_mem_functions hF hfv).1
  have hg := (mem_of_mem_functions hF hgv).1
  have hEq : membershipCode X Y f = membershipCode X Y g :=
    ((hGraph f hf v).mp hfv).symm.trans ((hGraph g hg v).mp hgv)
  have hVal : ∀ y ∈ Y, f ‘ y = g ‘ y := by
    intro y hy
    have hfX := mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hy))
    have hgX := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hy))
    ext x
    constructor
    · intro hx
      have hp := mem_membershipCode.mpr ⟨hy, hfX x hx, hx⟩
      exact (mem_membershipCode.mp (hEq ▸ hp)).2.2
    · intro hx
      have hp := mem_membershipCode.mpr ⟨hy, hgX x hx, hx⟩
      exact (mem_membershipCode.mp (hEq.symm ▸ hp)).2.2
  apply function_ext hf hg
  intro y hy A _hA hyA
  rcases exists_of_mem_function hg y hy with ⟨B, _hB, hyB⟩
  have hAB : A = B := (value_eq_of_kpair_mem hf hyA).symm.trans
    ((hVal y hy).trans (value_eq_of_kpair_mem hg hyB))
  exact hAB.symm ▸ hyB

/-- An upper bound for a power with a binary function-space base, without
assuming that the base `2 ^ X` is well-orderable. -/
lemma binary_power_function_cardLE (X Y : V) : ((2 : V) ^ X) ^ Y ≤# (2 : V) ^ (Y ×ˢ X) :=
  ((two_pow_cardEQ_power X).le.function_base Y).trans
    ((function_power_cardLE_power_prod X Y).trans (two_pow_cardEQ_power (Y ×ˢ X)).ge)

/-- A function on an enlarged domain is determined by its restriction and
its value at the added point. This also works if that point was already present. -/
lemma function_insert_cardLE_prod (A X x : V) : A ^ insert x X ≤# (A ^ X) ×ˢ A := by
  have hRes : ∀ f ∈ A ^ insert x X, f ↾ X ∈ A ^ X := by
    intro f hf
    letI : IsFunction f := IsFunction.of_mem hf
    letI : IsFunction (f ↾ X) := IsFunction.restrict f X
    have hDom : domain (f ↾ X) = X := by
      rw [domain_restrict_eq, domain_eq_of_mem_function hf]
      exact inter_eq_right_of_subset (by simp)
    have hFun : f ↾ X ∈ range (f ↾ X) ^ X := by
      simpa [hDom] using IsFunction.mem_function (f ↾ X)
    exact mem_function_of_mem_function_of_subset hFun
      (range_subset_of_subset_prod (subset_trans (restrict_subset f X) (subset_prod_of_mem_function hf)))
  rcases graph_exists_mem_function_of_definableFunction (A ^ insert x X) ((A ^ X) ×ˢ A)
    (fun f ↦ ⟨f ↾ X, f ‘ x⟩ₖ) (by definability) (by
      intro f hf
      exact kpair_mem_iff.mpr ⟨hRes f hf,
        range_subset_of_mem_function hf _ (value_mem_range hf (by simp))⟩) with ⟨F, hF, hGraph⟩
  refine ⟨F, hF, ?_⟩
  intro f g v hfv hgv
  have hf := (mem_of_mem_functions hF hfv).1
  have hg := (mem_of_mem_functions hF hgv).1
  have hEq := kpair_inj (((hGraph f hf v).mp hfv).symm.trans ((hGraph g hg v).mp hgv))
  apply function_ext hf hg
  intro y hy z _hz hyz
  rcases mem_insert.mp hy with rfl | hyX
  · rcases exists_of_mem_function hg y (by simp) with ⟨w, _hw, hyw⟩
    have hzw := (value_eq_of_kpair_mem hf hyz).symm.trans
      (hEq.2.trans (value_eq_of_kpair_mem hg hyw))
    exact hzw.symm ▸ hyw
  · exact (kpair_mem_restrict_iff.mp
      (hEq.1 ▸ (kpair_mem_restrict_iff.mpr ⟨hyz, hyX⟩))).1

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

lemma IsFinite.of_cardLE {X Y : V} (hY : IsFinite Y) (hXY : X ≤# Y) : IsFinite X := by
  rcases hY with ⟨n, hn, hYn⟩
  exact IsFinite.of_cardLE_mem_ω (hXY.trans hYn.le) hn

lemma IsFinite.prod {X Y : V} (hX : IsFinite X) (hY : IsFinite Y) : IsFinite (X ×ˢ Y) := by
  rcases hX with ⟨m, hm, hXm⟩
  rcases hY with ⟨n, hn, hYn⟩
  have hmOrd := IsOrdinal.nat hm
  have hnOrd := IsOrdinal.nat hn
  refine ⟨cardMul m n, ?_, (hXm.prod hYn).trans (cardMul_cardEQ_of_isOrdinal hmOrd hnOrd).symm⟩
  simpa [cardMul_eq_mulValue_of_mem_ω hm hn] using
    (Ordinal.mulValue_mem_ω (α := ⟨m, hmOrd⟩) (β := ⟨n, hnOrd⟩) hm hn)

/-- Finite powers of a finite base are finite, provably in ZF. -/
lemma IsFinite.function_nat {A n : V} (hA : IsFinite A) (hn : n ∈ (ω : V)) :
    IsFinite (A ^ n) := by
  apply naturalNumber_induction (P := fun n ↦ IsFinite (A ^ n)) (by definability) ?_ ?_ n hn
  · have hZero : A ^ (0 : V) = (1 : V) := by
      ext f
      simp only [mem_function_iff, zero_def, empty_prod, subset_empty_iff_eq_empty,
        not_mem_empty, false_implies, forall_const, and_true, one_def', mem_singleton_iff]
    rw [hZero]
    exact IsFinite.of_mem_ω one_mem_ω
  · intro k _hk ih
    exact (ih.prod hA).of_cardLE (function_insert_cardLE_prod A k k)

/-- An infinite ordinal cannot inject into a finite set. -/
lemma IsFinite.not_cardLE_of_omega_subset {X κ : V} (hX : IsFinite X)
    (hωκ : (ω : V) ⊆ κ) : ¬ κ ≤# X := by
  rcases hX with ⟨n, hn, hXn⟩
  letI : IsOrdinal n := IsOrdinal.nat hn
  intro hκX
  have hSucc : succ n ≤# κ := cardLE_of_subset
    (subset_trans (IsOrdinal.succ_subset_of_mem hn) hωκ)
  exact not_cardLE_succ_of_mem_ω hn ((hSucc.trans hκX).trans hXn.le)

/-- Graph coding bounds any function space whose domain and codomain both
embed by inclusion into the same infinite cardinal. -/
lemma function_cardLE_two_pow_of_subsets {A B κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hA : A ⊆ κ) (hB : B ⊆ κ) :
    A ^ B ≤# (2 : V) ^ κ :=
  (cardLE_of_subset (function_subset_power_prod B A)).trans
    (((cardLE_of_subset (prod_subset_prod_of_subset hB hA)).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le).power.trans
        (two_pow_cardEQ_power κ).ge)

/-- If `2 ≤ A ≤ κ` and `κ` is an infinite cardinal, then `A^κ ≋ 2^κ`.
The base need not itself be a cardinal. -/
theorem function_cardEQ_two_pow_of_subset {A κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (h2 : (2 : V) ⊆ A) (hA : A ⊆ κ) :
    A ^ κ ≋ (2 : V) ^ κ :=
  ⟨function_cardLE_two_pow_of_subsets hκ hωκ hA (subset_refl κ),
    cardLE_of_subset (function_subset_function_of_subset h2 κ)⟩

/-- If `2 ≤ A ≤# 2^κ` and `κ` is infinite, then `A^κ ≋ 2^κ`.
The hypothesis is an injection into a function space, not a comparison of
default-valued cardinal representatives. -/
theorem function_cardEQ_two_pow_of_cardLE {A κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (h2 : (2 : V) ≤# A) (hA : A ≤# (2 : V) ^ κ) :
    A ^ κ ≋ (2 : V) ^ κ := by
  refine ⟨?_, h2.function_base κ⟩
  exact (hA.function_base κ).trans ((binary_power_function_cardLE κ κ).trans
    ((two_pow_cardEQ_power (κ ×ˢ κ)).le.trans
      ((prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le.power.trans
        (two_pow_cardEQ_power κ).ge)))

/-- For an infinite cardinal base, every exponent below it gives the
unconditional upper bound `κ^λ ≤# 2^κ`. -/
theorem function_cardLE_two_pow_base {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμκ : μ ⊆ κ) :
    κ ^ μ ≤# (2 : V) ^ κ :=
  function_cardLE_two_pow_of_subsets hκ hωκ (subset_refl κ) hμκ

/-- First comparison in ordered-cardinal form. Only the larger cardinal
needs to be assumed infinite. -/
theorem cardinal_function_cardEQ_two_pow_of_le {κ μ : V}
    (_hκ : IsCardinal κ) (hμ : IsCardinal μ) (h2κ : (2 : V) ⊆ κ) (hκμ : κ ⊆ μ)
    (hInf : (ω : V) ⊆ κ ∨ (ω : V) ⊆ μ) : κ ^ μ ≋ (2 : V) ^ μ :=
  function_cardEQ_two_pow_of_subset hμ (hInf.elim (fun h ↦ subset_trans h hκμ) id) h2κ hκμ

/-- The second comparison, including the case where only the higher
cardinal was initially known to be infinite. The injection hypothesis
rules out a finite lower cardinal. -/
theorem cardinal_function_cardEQ_two_pow_of_le_binary_power {κ μ : V}
    (hκ : IsCardinal κ) (_hμ : IsCardinal μ) (h2κ : (2 : V) ⊆ κ) (hκμ : κ ⊆ μ)
    (hInf : (ω : V) ⊆ κ ∨ (ω : V) ⊆ μ) (hPower : μ ≤# (2 : V) ^ κ) :
    μ ^ κ ≋ (2 : V) ^ κ := by
  have hωμ := hInf.elim (fun h ↦ subset_trans h hκμ) id
  have hωκ : (ω : V) ⊆ κ := by
    letI : IsOrdinal κ := hκ.1
    rcases IsOrdinal.mem_trichotomy (α := κ) (β := (ω : V)) with hFinite | hEq | hInfinite
    · exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hFinite).not_cardLE_of_omega_subset hωμ hPower |>.elim
    · rw [hEq]
    · exact hκ.1.transitive _ hInfinite
  exact function_cardEQ_two_pow_of_cardLE hκ hωκ
    (cardLE_of_subset (subset_trans h2κ hκμ)) hPower

/-- In either orientation the larger cardinal gives an unconditional
binary-power bound. This in particular handles the cases not covered by
the two equality criteria above. -/
theorem cardinal_function_cardLE_two_pow_max {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ)
    (hInf : (ω : V) ⊆ κ ∨ (ω : V) ⊆ μ) :
    κ ^ μ ≤# (2 : V) ^ (ordinalMax κ μ) := by
  letI : IsOrdinal κ := hκ.1
  letI : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset (α := κ) (β := μ) with hκμ | hμκ
  · have hMax : ordinalMax κ μ = μ := union_eq_iff_left.mpr hκμ
    rw [hMax]
    exact function_cardLE_two_pow_of_subsets hμ
      (hInf.elim (fun h ↦ subset_trans h hκμ) id) hκμ (subset_refl μ)
  · have hMax : ordinalMax κ μ = κ := union_eq_iff_right.mpr hμκ
    rw [hMax]
    exact function_cardLE_two_pow_base hκ
      (hInf.elim id (fun h ↦ subset_trans h hμκ)) hμκ

end ZF
end LO.FirstOrder.SetTheory
