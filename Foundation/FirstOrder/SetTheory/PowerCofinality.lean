module

public import Foundation.FirstOrder.SetTheory.Konig

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Cofinality of cardinal powers

For infinite cardinal `κ` and a base with at least two elements,
`cf (|X ^ κ|) > κ`. The ZF theorem assumes a cardinal representative for
the single function space `X ^ κ`; AC is used only to supply that witness.

The proof combines the existing cofinality diagonal inequality
`μ < μ ^ cf μ` with flattening `(X ^ κ) ^ κ` into `X ^ κ`.
Thus a hypothetical `cf μ ≤ κ` would contradict the same diagonal
obstruction as König's sum/product inequality.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Precomposition with a surjection embeds function spaces, without AC. -/
lemma function_cardLE_of_surjective_domain {e A B : V} (he : e ∈ A ^ B)
    (hOnto : range e = A) (X : V) : X ^ A ≤# X ^ B := by
  rcases graph_exists_mem_function_of_definableFunction (X ^ A) (X ^ B) (fun f ↦ compose e f)
    (by definability) (fun _ hf ↦ compose_function he hf) with ⟨E, hE, hGraph⟩
  refine ⟨E, hE, ?_⟩
  intro f g p hfp hgp
  have hf := (mem_of_mem_functions hE hfp).1
  have hg := (mem_of_mem_functions hE hgp).1
  have hEq := ((hGraph f hf p).mp hfp).symm.trans ((hGraph g hg p).mp hgp)
  apply function_ext hf hg
  intro a ha x _hx hax
  have haR : a ∈ range e := hOnto.symm ▸ ha
  rcases mem_range_iff.mp haR with ⟨b, hba⟩
  have hbx : ⟨b, x⟩ₖ ∈ compose e g := hEq ▸ kpair_mem_compose_iff.mpr ⟨a, hba, hax⟩
  rcases kpair_mem_compose_iff.mp hbx with ⟨a', hba', ha'x⟩
  letI : IsFunction e := IsFunction.of_mem he
  exact (IsFunction.unique hba hba').symm ▸ ha'x

lemma CardEQ.function_domain {A B : V} (hAB : A ≋ B) (X : V) [V ⊧ₘ* 𝗭𝗙] :
    X ^ A ≋ X ^ B := by
  rcases hAB.exists_bijective with ⟨e, he⟩
  exact ⟨function_cardLE_of_surjective_domain he.symm.1 he.symm.range_eq X,
    function_cardLE_of_surjective_domain he.1 he.range_eq X⟩

/-- Uncurry a function whose values are themselves functions. -/
noncomputable def flattenFunction (X A B f : V) : V :=
  {p ∈ (B ×ˢ A) ×ˢ X ; kpair.π₂ p = (f ‘ (kpair.π₁ (kpair.π₁ p))) ‘ (kpair.π₂ (kpair.π₁ p))}

instance flattenFunction.definable : ℒₛₑₜ-function₄[V] flattenFunction := by
  show ℒₛₑₜ-relation₅[V] (fun E X A B f ↦ E = flattenFunction X A B f)
  have hEq : (fun E X A B f : V ↦ E = flattenFunction X A B f) =
      (fun E X A B f : V ↦ ∀ p : V, p ∈ E ↔ p ∈ ((B ×ˢ A) ×ˢ X) ∧
        kpair.π₂ p = (f ‘ (kpair.π₁ (kpair.π₁ p))) ‘ (kpair.π₂ (kpair.π₁ p))) := by
    funext E X A B f
    apply propext
    simp only [flattenFunction, mem_ext_iff, mem_sep_iff]
  rw [hEq]
  definability

@[simp] lemma kpair_mem_flattenFunction {X A B f b a x : V} :
    ⟨⟨b, a⟩ₖ, x⟩ₖ ∈ flattenFunction X A B f ↔ b ∈ B ∧ a ∈ A ∧ x ∈ X ∧ x = (f ‘ b) ‘ a := by
  simp [flattenFunction, and_assoc]

lemma flattenFunction_mem {X A B f : V} (hf : f ∈ (X ^ A) ^ B) :
    flattenFunction X A B f ∈ X ^ (B ×ˢ A) := by
  apply mem_function.intro sep_subset
  intro p hp
  rcases mem_prod_iff.mp hp with ⟨b, hb, a, ha, rfl⟩
  have hfb := range_subset_of_mem_function hf _ (value_mem_range hf hb)
  have hx := range_subset_of_mem_function hfb _ (value_mem_range hfb ha)
  refine ⟨(f ‘ b) ‘ a, kpair_mem_flattenFunction.mpr ⟨hb, ha, hx, rfl⟩, ?_⟩
  intro y hy
  exact (kpair_mem_flattenFunction.mp hy).2.2.2

lemma flattenFunction_injective {X A B f g : V}
    (hf : f ∈ (X ^ A) ^ B) (hg : g ∈ (X ^ A) ^ B)
    (hEq : flattenFunction X A B f = flattenFunction X A B g) : f = g := by
  apply function_ext hf hg
  intro b hb u hu hbu
  rcases exists_of_mem_function hg b hb with ⟨v, hv, hbv⟩
  have huv : u = v := by
    apply function_ext hu hv
    intro a ha x hx hax
    have hxCode : ⟨⟨b, a⟩ₖ, x⟩ₖ ∈ flattenFunction X A B f := by
      apply kpair_mem_flattenFunction.mpr
      refine ⟨hb, ha, hx, ?_⟩
      rw [value_eq_of_kpair_mem hf hbu, value_eq_of_kpair_mem hu hax]
    have hxVal := (kpair_mem_flattenFunction.mp (hEq ▸ hxCode)).2.2.2
    rw [value_eq_of_kpair_mem hg hbv] at hxVal
    rcases exists_of_mem_function hv a ha with ⟨y, _hy, hay⟩
    rw [value_eq_of_kpair_mem hv hay] at hxVal
    exact hxVal.symm ▸ hay
  exact huv.symm ▸ hbv

/-- The exponent-product upper bound is choice-free and allows empty sets. -/
lemma function_function_cardLE_prod (X A B : V) : (X ^ A) ^ B ≤# X ^ (B ×ˢ A) := by
  rcases graph_exists_mem_function_of_definableFunction ((X ^ A) ^ B) (X ^ (B ×ˢ A))
    (flattenFunction X A B) (by apply Language.DefinableFunction₄.comp <;> infer_instance)
    (fun _ hf ↦ flattenFunction_mem hf) with ⟨E, hE, hGraph⟩
  refine ⟨E, hE, ?_⟩
  intro f g p hfp hgp
  have hf := (mem_of_mem_functions hE hfp).1
  have hg := (mem_of_mem_functions hE hgp).1
  exact flattenFunction_injective hf hg
    (((hGraph f hf p).mp hfp).symm.trans ((hGraph g hg p).mp hgp))

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

lemma iterated_power_cardLE_self {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (X : V) :
    (X ^ κ) ^ κ ≤# X ^ κ :=
  (function_function_cardLE_prod X κ κ).trans
    ((prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).function_domain X).le

/-- Any cardinal representative of the power is infinite; no AC is needed
once the representative is supplied. -/
lemma omega_subset_power_cardinal {X κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hTwo : (2 : V) ≤# X) (hμ : IsCardinal μ) (hRep : μ ≋ X ^ κ) : (ω : V) ⊆ μ := by
  have hκμ : κ ≤# μ := (cardLT_power κ).1.trans
    ((two_pow_cardEQ_power κ).ge.trans ((hTwo.function_base κ).trans hRep.ge))
  exact subset_trans hωκ ((cardLE_iff_subset_of_isCardinal hκ hμ).mp hκμ)

/-- ZF form of the cofinality theorem, with an explicit cardinal
representative for the function space in place of a global AC hypothesis. -/
theorem power_cardinal_cofinality_gt {X κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hTwo : (2 : V) ≤# X)
    (hμ : IsCardinal μ) (hRep : μ ≋ X ^ κ) : κ <# cofinality μ := by
  have hωμ := omega_subset_power_cardinal hκ hωκ hTwo hμ hRep
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hμ hωμ
  have hCof := cofinality_isCardinal_of_isLimitOrdinal hLim
  have hAbsorb : μ ^ κ ≤# μ := (hRep.le.function_base κ).trans
    ((iterated_power_cardLE_self hκ hωκ X).trans hRep.ge)
  have hNo : ¬ cofinality μ ⊆ κ := by
    intro hSub
    have hNe : IsNonempty μ := ⟨0, hωμ _ zero_mem_ω⟩
    exact not_cardLE_power_cofinality_of_isCardinal_of_ω_subset hμ hωμ
      ((function_cardLE_of_domain_subset hNe hSub).trans hAbsorb)
  apply (cardLT_iff_mem_of_isCardinal hκ hCof).mpr
  letI : IsOrdinal κ := hκ.1
  letI : IsOrdinal (cofinality μ) := hCof.1
  rcases IsOrdinal.mem_trichotomy (α := κ) (β := cofinality μ) with hLt | hEq | hGt
  · exact hLt
  · exact (hNo (hEq ▸ subset_refl κ)).elim
  · exact (hNo (hκ.1.transitive _ hGt)).elim

/-- AC supplies the cardinal representative. The base may be any set with
two distinct elements, not necessarily a cardinal or a well-ordered set. -/
theorem HasChoice.cofinality_power_gt (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hTwo : (2 : V) ≤# X) :
    κ <# cofinality (card (X ^ κ)) :=
  power_cardinal_cofinality_gt hκ hωκ hTwo (hAC.card_spec _).1 (hAC.card_spec _).2

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem cofinality_power_gt_of_choice {X κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hTwo : (2 : V) ≤# X) :
    κ <# cofinality (card (X ^ κ)) :=
  (models_AC_iff.mp inferInstance).cofinality_power_gt hκ hωκ hTwo

theorem cofinality_two_power_gt_of_choice {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    κ <# cofinality (card ((2 : V) ^ κ)) :=
  cofinality_power_gt_of_choice hκ hωκ (CardLE.refl _)

end ZFC
end ZF
end LO.FirstOrder.SetTheory
