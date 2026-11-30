module

public import Foundation.FirstOrder.SetTheory.InnerModelAbsoluteness
public import Foundation.FirstOrder.SetTheory.MostowskiCollapse

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Equality of Transitive `ZF` Inner Models with the Same Sets of Ordinals (Vopěnka–Hrbáček)

We prove in pure ambient `ZF` that if `M₁, M₂ ⊆ V` are two transitive inner models of `ZF`
(containing all ordinals and inheriting ambient `∈`), at least one of which satisfies the Axiom of
Choice, and `M₁` and `M₂` have the same sets of ordinals, then `M₁ = M₂`:
1. **Pairs of ordinals** (`ordinalPairs_mem_of_ordSets_subset`): the canonical lexicographic
   well-ordering on `θ ×ˢ θ` is absolute, so its unique order-isomorphism with an ordinal `τ`
   yields a single bijection `f : τ ≃ θ ×ˢ θ` belonging to both `M₁` and `M₂`. Pulling any
   `S ⊆ θ ×ˢ θ` back to a set of ordinals transfers `S ∈ M₁ → S ∈ M₂`.
2. **Inclusion `M₁ ⊆ M₂` (`innerModel_subset_of_ordSets_subset_of_hasChoice`)**: assuming
   `HasChoice M₁` and `OrdSets(M₁) ⊆ M₂`, for any `x ∈ M₁` we well-order `T = TC({x})` in `M₁`
   via `g : θ ≃ T`, pull membership back to `E ⊆ θ ×ˢ θ` (hence `E ∈ M₂`), collapse `(θ, E)` via
   Mostowski collapse inside `M₂` to a transitive set `D ∈ M₂`, and identify `D = T` in `V` by
   `classMembershipIso_unique`, giving `x ∈ T = D ∈ M₂`.
3. **Reverse inclusion `M₂ ⊆ M₁` (`innerModel_rev_subset_of_hasChoice_and_ordSets_subset`)**:
   assuming `HasChoice M₁`, `M₁ ⊆ M₂`, and `OrdSets(M₂) ⊆ M₁`:
   - *Induction step* (`mem_of_subset_of_hasChoice_and_ordSets_subset`): if `y ∈ M₂` and `y ⊆ M₁`,
     then `y ⊆ V_{rank y}^{M₁} ∈ M₁` (by `mem_cumulativeHierarchy_subtype_val`); well-ordering
     `V_{rank y}^{M₁}` via `g : θ ≃ V_{rank y}^{M₁}` in `M₁` (hence also in `M₂`), the index set
     `A = {ξ ∈ θ | g ‘ ξ ∈ y} ∈ M₂` is a set of ordinals, hence `A ∈ M₁`, recovering
     `y = g “ A ∈ M₁`.
   - *Closing the induction*: on `TC({x})`, membership in `M₁` coincides with membership in the
     single ambient set `W = (V_{succ (rank x)}^{M₁}).val ∈ V` (again by
     `mem_cumulativeHierarchy_subtype_val`), so ambient Foundation on `{y ∈ TC({x}) ; y ∉ W}`
     closes the induction without assuming `M₁` or `M₂` is definable in `V`.
4. **Main Theorem (`innerModel_eq_of_same_ordSets_of_hasChoice`)**: if `HasChoice M₁ ∨ HasChoice M₂`
   and `∀ S, (∀ α ∈ S, IsOrdinal α) → (S ∈ M₁ ↔ S ∈ M₂)`, then `M₁ = M₂`. -/

/-! ### Absoluteness of Images, Ordinal Membership Relations, Lexicographic Products, and Order Isomorphisms -/

section SubtypeOrderAbsoluteness
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭]

theorem image_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f A : U) :
    (f “ A).val = f.val “ A.val := by
  apply mem_ext
  intro y
  rw [mem_image_iff]
  constructor
  · intro hy
    let yU : U := ⟨y, hU _ (f “ A).property y hy⟩
    obtain ⟨xU, hxA, hxy⟩ := mem_image_iff.mp (show yU ∈ f “ A from hy)
    exact ⟨xU.val, hxA, (kpair_mem_subtype_iff hU f xU yU).mp hxy⟩
  · rintro ⟨x, hxA, hxy⟩
    have hxU : x ∈ U := hU _ A.property x hxA
    have hyU : y ∈ U := (kpair_components_mem_of_mem_transitive hU (hU _ f.property _ hxy)).2
    exact (mem_image_iff.mpr ⟨(⟨x, hxU⟩ : U), hxA,
      (kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨y, hyU⟩).mpr hxy⟩ : (⟨y, hyU⟩ : U) ∈ f “ A)

theorem memRelOn_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (α : U) :
    (IsOrdinal.memRelOn α).val = IsOrdinal.memRelOn α.val := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    let pU : U := ⟨p, hU _ (IsOrdinal.memRelOn α).property p hp⟩
    obtain ⟨x, hx, y, hy, hpEq⟩ := mem_prod_iff.mp (sep_subset pU (show pU ∈ IsOrdinal.memRelOn α from hp))
    have hxy : x ∈ y := (IsOrdinal.kpair_mem_memRelOn_iff.mp (hpEq ▸ (show pU ∈ IsOrdinal.memRelOn α from hp))).2.2
    have hpVal : p = ⟨x.val, y.val⟩ₖ :=
      (congrArg Subtype.val hpEq).trans (transitiveSubtype_kpair_val hU x y)
    rw [hpVal]
    exact IsOrdinal.kpair_mem_memRelOn_iff.mpr ⟨hx, hy, hxy⟩
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (sep_subset p hp)
    have hxy : x ∈ y := (IsOrdinal.kpair_mem_memRelOn_iff.mp hp).2.2
    let xU : U := ⟨x, hU _ α.property x hx⟩
    let yU : U := ⟨y, hU _ α.property y hy⟩
    have hMem : (⟨xU, yU⟩ₖ : U) ∈ IsOrdinal.memRelOn α :=
      IsOrdinal.kpair_mem_memRelOn_iff.mpr ⟨hx, hy, hxy⟩
    exact (transitiveSubtype_kpair_val hU xU yU) ▸ hMem

theorem orderProdRel_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (R X S Y : U) :
    (orderProdRel R X S Y).val = orderProdRel R.val X.val S.val Y.val := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    let pU : U := ⟨p, hU _ (orderProdRel R X S Y).property p hp⟩
    have hpMem : pU ∈ orderProdRel R X S Y := hp
    obtain ⟨q₁, hq₁, q₂, hq₂, hpEq⟩ := mem_prod_iff.mp (orderProdRel_subset_prod R X S Y pU hpMem)
    obtain ⟨x₁, hx₁, y₁, hy₁, hq₁Eq⟩ := mem_prod_iff.mp hq₁
    obtain ⟨x₂, hx₂, y₂, hy₂, hq₂Eq⟩ := mem_prod_iff.mp hq₂
    have hpKpair : pU = ⟨⟨x₁, y₁⟩ₖ, ⟨x₂, y₂⟩ₖ⟩ₖ := by rw [hpEq, hq₁Eq, hq₂Eq]
    have hLex := (kpair_mem_orderProdRel_iff.mp (hpKpair ▸ hpMem)).2.2.2.2
    have hpVal : p = ⟨⟨x₁.val, y₁.val⟩ₖ, ⟨x₂.val, y₂.val⟩ₖ⟩ₖ := by
      rw [show p = pU.val from rfl, hpKpair, transitiveSubtype_kpair_val hU,
        transitiveSubtype_kpair_val hU, transitiveSubtype_kpair_val hU]
    rw [hpVal]
    refine kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₂, hy₂, ?_⟩
    rcases hLex with hS | ⟨hEq, hR⟩
    · exact Or.inl ((kpair_mem_subtype_iff hU S y₁ y₂).mp hS)
    · exact Or.inr ⟨congrArg Subtype.val hEq, (kpair_mem_subtype_iff hU R x₁ x₂).mp hR⟩
  · intro hp
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := mem_prod_iff.mp (orderProdRel_subset_prod R.val X.val S.val Y.val p hp)
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_prod_iff.mp hq₁
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := mem_prod_iff.mp hq₂
    have hLex := (kpair_mem_orderProdRel_iff.mp hp).2.2.2.2
    let x₁U : U := ⟨x₁, hU _ X.property x₁ hx₁⟩
    let y₁U : U := ⟨y₁, hU _ Y.property y₁ hy₁⟩
    let x₂U : U := ⟨x₂, hU _ X.property x₂ hx₂⟩
    let y₂U : U := ⟨y₂, hU _ Y.property y₂ hy₂⟩
    have hMem : (⟨⟨x₁U, y₁U⟩ₖ, ⟨x₂U, y₂U⟩ₖ⟩ₖ : U) ∈ orderProdRel R X S Y := by
      refine kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₂, hy₂, ?_⟩
      rcases hLex with hS | ⟨hEq, hR⟩
      · exact Or.inl ((kpair_mem_subtype_iff hU S y₁U y₂U).mpr hS)
      · exact Or.inr ⟨Subtype.ext hEq, (kpair_mem_subtype_iff hU R x₁U x₂U).mpr hR⟩
    have hVal : (⟨⟨x₁U, y₁U⟩ₖ, ⟨x₂U, y₂U⟩ₖ⟩ₖ : U).val = ⟨⟨x₁, y₁⟩ₖ, ⟨x₂, y₂⟩ₖ⟩ₖ := by
      rw [transitiveSubtype_kpair_val hU, transitiveSubtype_kpair_val hU,
        transitiveSubtype_kpair_val hU]
    exact hVal ▸ hMem

theorem bijective_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f X Y : U) :
    Bijective f X Y ↔ Bijective f.val X.val Y.val := by
  simp only [Bijective, mem_function_subtype_iff hU, injective_subtype_iff hU]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h; rw [← range_subtype_val hU, h]
  · intro h; exact Subtype.ext ((range_subtype_val hU f).trans h)

theorem isOrderIso_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (R X S Y f : U) :
    IsOrderIso R X S Y f ↔ IsOrderIso R.val X.val S.val Y.val f.val := by
  simp only [IsOrderIso, mem_function_subtype_iff hU, injective_subtype_iff hU]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · intro h; rw [← range_subtype_val hU, h]
    · intro h; exact Subtype.ext ((range_subtype_val hU f).trans h)
  · constructor
    · intro h x₁ hx₁ x₂ hx₂
      let x₁U : U := ⟨x₁, hU _ X.property x₁ hx₁⟩
      let x₂U : U := ⟨x₂, hU _ X.property x₂ hx₂⟩
      have hU' := h x₁U hx₁ x₂U hx₂
      rw [kpair_mem_subtype_iff hU R x₁U x₂U, kpair_mem_subtype_iff hU S (f ‘ x₁U) (f ‘ x₂U),
        value_subtype_val hU f x₁U, value_subtype_val hU f x₂U] at hU'
      exact hU'
    · intro h x₁ hx₁ x₂ hx₂
      rw [kpair_mem_subtype_iff hU R x₁ x₂, kpair_mem_subtype_iff hU S (f ‘ x₁) (f ‘ x₂),
        value_subtype_val hU f x₁, value_subtype_val hU f x₂]
      exact h x₁.val hx₁ x₂.val hx₂

end SubtypeOrderAbsoluteness

/-! ### Step 1: Transferring Sets of Pairs of Ordinals Between Inner Models -/

section TwoInnerModels
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {M₁ M₂ : Set V}
variable [Nonempty M₁] [M₁ ⊧ₘ* 𝗭] [M₁ ⊧ₘ* 𝗭𝗙]
variable [Nonempty M₂] [M₂ ⊧ₘ* 𝗭] [M₂ ⊧ₘ* 𝗭𝗙]

/-- For any ordinal `θ` belonging to both transitive `ZF` models `M₁` and `M₂`, the canonical
lexicographic well-order on `θ ×ˢ θ` has the exact same order type `τ` and unique order
isomorphism `f : τ ≃ θ ×ˢ θ` in `M₁`, `M₂`, and `V`. -/
theorem exists_shared_ordinalProd_bijection
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    {θ : V} (hθ : IsOrdinal θ) (hθ₁ : θ ∈ M₁) (hθ₂ : θ ∈ M₂) :
    ∃ (τ f : V) (hτ₁ : τ ∈ M₁) (hτ₂ : τ ∈ M₂) (hf₁ : f ∈ M₁) (hf₂ : f ∈ M₂),
      IsOrdinal τ ∧
      Bijective (⟨f, hf₁⟩ : M₁) ⟨τ, hτ₁⟩ ((⟨θ, hθ₁⟩ : M₁) ×ˢ (⟨θ, hθ₁⟩ : M₁)) ∧
      Bijective (⟨f, hf₂⟩ : M₂) ⟨τ, hτ₂⟩ ((⟨θ, hθ₂⟩ : M₂) ×ˢ (⟨θ, hθ₂⟩ : M₂)) ∧
      Bijective f τ (θ ×ˢ θ) := by
  let θ₁ : M₁ := ⟨θ, hθ₁⟩
  let θ₂ : M₂ := ⟨θ, hθ₂⟩
  have hθOrd₁ : IsOrdinal θ₁ := (isOrdinal_subtype_iff hTrans₁ θ₁).mpr hθ
  have hθOrd₂ : IsOrdinal θ₂ := (isOrdinal_subtype_iff hTrans₂ θ₂).mpr hθ
  letI : IsOrdinal θ := hθ
  letI : IsOrdinal θ₁ := hθOrd₁
  letI : IsOrdinal θ₂ := hθOrd₂
  let R₁ : M₁ := orderProdRel (IsOrdinal.memRelOn θ₁) θ₁ (IsOrdinal.memRelOn θ₁) θ₁
  let R₂ : M₂ := orderProdRel (IsOrdinal.memRelOn θ₂) θ₂ (IsOrdinal.memRelOn θ₂) θ₂
  let RV : V := orderProdRel (IsOrdinal.memRelOn θ) θ (IsOrdinal.memRelOn θ) θ
  have hR₁Val : R₁.val = RV := by
    simp only [R₁, RV]
    rw [orderProdRel_subtype_val hTrans₁, memRelOn_subtype_val hTrans₁]
  have hR₂Val : R₂.val = RV := by
    simp only [R₂, RV]
    rw [orderProdRel_subtype_val hTrans₂, memRelOn_subtype_val hTrans₂]
  have hWO₁ : IsWellOrderOn R₁ (θ₁ ×ˢ θ₁) :=
    orderProd_isWellOrderOn (IsOrdinal.wellOrderOn_memRelOn (α := θ₁))
      (IsOrdinal.wellOrderOn_memRelOn (α := θ₁))
  have hWO₂ : IsWellOrderOn R₂ (θ₂ ×ˢ θ₂) :=
    orderProd_isWellOrderOn (IsOrdinal.wellOrderOn_memRelOn (α := θ₂))
      (IsOrdinal.wellOrderOn_memRelOn (α := θ₂))
  have hWOV : IsWellOrderOn RV (θ ×ˢ θ) :=
    orderProd_isWellOrderOn (IsOrdinal.wellOrderOn_memRelOn (α := θ))
      (IsOrdinal.wellOrderOn_memRelOn (α := θ))
  obtain ⟨hτ₁Ord, f₁, hf₁Iso⟩ := Ordinal.wellOrderTypeVal_spec R₁ (θ₁ ×ˢ θ₁) hWO₁
  obtain ⟨hτ₂Ord, f₂, hf₂Iso⟩ := Ordinal.wellOrderTypeVal_spec R₂ (θ₂ ×ˢ θ₂) hWO₂
  let τ₁ : M₁ := Ordinal.wellOrderTypeVal R₁ (θ₁ ×ˢ θ₁) hWO₁
  let τ₂ : M₂ := Ordinal.wellOrderTypeVal R₂ (θ₂ ×ˢ θ₂) hWO₂
  have hf₁V : IsOrderIso (IsOrdinal.memRelOn τ₁.val) τ₁.val RV (θ ×ˢ θ) f₁.val := by
    have h := (isOrderIso_subtype_iff hTrans₁ (IsOrdinal.memRelOn τ₁) τ₁ R₁ (θ₁ ×ˢ θ₁) f₁).mp hf₁Iso
    rwa [memRelOn_subtype_val hTrans₁, hR₁Val, transitiveSubtype_prod_val hTrans₁] at h
  have hf₂V : IsOrderIso (IsOrdinal.memRelOn τ₂.val) τ₂.val RV (θ ×ˢ θ) f₂.val := by
    have h := (isOrderIso_subtype_iff hTrans₂ (IsOrdinal.memRelOn τ₂) τ₂ R₂ (θ₂ ×ˢ θ₂) f₂).mp hf₂Iso
    rwa [memRelOn_subtype_val hTrans₂, hR₂Val, transitiveSubtype_prod_val hTrans₂] at h
  have hτ₁V : IsOrdinal τ₁.val := (isOrdinal_subtype_iff hTrans₁ τ₁).mp hτ₁Ord
  have hτ₂V : IsOrdinal τ₂.val := (isOrdinal_subtype_iff hTrans₂ τ₂).mp hτ₂Ord
  have hτEq : τ₁.val = τ₂.val :=
    Ordinal.ordinal_isOrderIso_unique_of_wellOrderOn hWOV hτ₁V hτ₂V ⟨f₁.val, hf₁V⟩ ⟨f₂.val, hf₂V⟩
  have hf₂V' : IsOrderIso (IsOrdinal.memRelOn τ₁.val) τ₁.val RV (θ ×ˢ θ) f₂.val :=
    hτEq ▸ hf₂V
  have hfEq : f₁.val = f₂.val := by
    letI : IsOrdinal τ₁.val := hτ₁V
    exact IsOrderIso.unique_of_wellOrder (IsOrdinal.wellOrderOn_memRelOn (α := τ₁.val))
      hWOV.1 hf₁V hf₂V'
  have hτ₁M₂ : τ₁.val ∈ M₂ := hτEq ▸ τ₂.property
  have hf₁M₂ : f₁.val ∈ M₂ := hfEq ▸ f₂.property
  have hBij₁ : Bijective f₁ τ₁ (θ₁ ×ˢ θ₁) := IsOrderIso.bijective hf₁Iso
  have hBij₂ : Bijective (⟨f₁.val, hf₁M₂⟩ : M₂) ⟨τ₁.val, hτ₁M₂⟩ (θ₂ ×ˢ θ₂) := by
    have hEqF : (⟨f₁.val, hf₁M₂⟩ : M₂) = f₂ := Subtype.ext hfEq
    have hEqT : (⟨τ₁.val, hτ₁M₂⟩ : M₂) = τ₂ := Subtype.ext hτEq
    rw [hEqF, hEqT]
    exact IsOrderIso.bijective hf₂Iso
  exact ⟨τ₁.val, f₁.val, τ₁.property, hτ₁M₂, f₁.property, hf₁M₂, hτ₁V, hBij₁, hBij₂,
    IsOrderIso.bijective hf₁V⟩

/-- If every set of ordinals in `M₁` belongs to `M₂`, then every subset of `θ ×ˢ θ` (for an
ordinal `θ`) in `M₁` also belongs to `M₂`. -/
theorem ordinalProd_subset_mem_of_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hOrdSub : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₁ → A ∈ M₂)
    {θ S : V} (hθ : IsOrdinal θ) (hS : S ⊆ θ ×ˢ θ) (hSM₁ : S ∈ M₁) :
    S ∈ M₂ := by
  obtain ⟨τ, f, hτ₁, hτ₂, hf₁, hf₂, hτOrd, hBij₁, hBij₂, hBijV⟩ :=
    exists_shared_ordinalProd_bijection hTrans₁ hTrans₂ hθ (hOrd₁ θ hθ) (hOrd₂ θ hθ)
  let τ₁ : M₁ := ⟨τ, hτ₁⟩
  let f₁ : M₁ := ⟨f, hf₁⟩
  let S₁ : M₁ := ⟨S, hSM₁⟩
  let A₁ : M₁ := {ξ ∈ τ₁ ; f₁ ‘ ξ ∈ S₁}
  have hA₁Ord : ∀ α ∈ A₁.val, IsOrdinal α := fun α hα ↦
    hτOrd.of_mem ((mem_sep_iff.mp (show (⟨α, hTrans₁ _ A₁.property α hα⟩ : M₁) ∈ A₁ from hα)).1)
  have hA₁M₂ : A₁.val ∈ M₂ := hOrdSub A₁.val hA₁Ord A₁.property
  let A₂ : M₂ := ⟨A₁.val, hA₁M₂⟩
  let f₂ : M₂ := ⟨f, hf₂⟩
  let S₂ : M₂ := f₂ “ A₂
  have hS₂Eq : S₂.val = S := by
    rw [image_subtype_val hTrans₂ f₂ A₂]
    apply mem_ext
    intro p
    rw [mem_image_iff]
    constructor
    · rintro ⟨ξ, hξA, hξp⟩
      have hξM₁ : ξ ∈ M₁ := hTrans₁ _ A₁.property ξ hξA
      let ξ₁ : M₁ := ⟨ξ, hξM₁⟩
      have hSpec := mem_sep_iff.mp (show ξ₁ ∈ A₁ from hξA)
      have hfp : f ‘ ξ = p := value_eq_of_kpair_mem hBijV.mem_function hξp
      have hfVal : (f₁ ‘ ξ₁).val = p := (value_subtype_val hTrans₁ f₁ ξ₁).trans hfp
      exact hfVal ▸ hSpec.2
    · intro hpS
      have hpRan : p ∈ range f := hBijV.range_eq.symm ▸ hS p hpS
      obtain ⟨ξ, hξp⟩ := mem_range_iff.mp hpRan
      have hξτ : ξ ∈ τ := (mem_of_mem_functions hBijV.mem_function hξp).1
      have hξM₁ : ξ ∈ M₁ := hTrans₁ τ hτ₁ ξ hξτ
      let ξ₁ : M₁ := ⟨ξ, hξM₁⟩
      have hfp : f ‘ ξ = p := value_eq_of_kpair_mem hBijV.mem_function hξp
      have hξA : ξ₁ ∈ A₁ := by
        refine mem_sep_iff.mpr ⟨hξτ, ?_⟩
        change (f₁ ‘ ξ₁).val ∈ S
        rw [value_subtype_val hTrans₁ f₁ ξ₁, hfp]
        exact hpS
      exact ⟨ξ, hξA, hξp⟩
  exact hS₂Eq ▸ S₂.property

/-- If every set of ordinals in `M₁` belongs to `M₂`, then every set of pairs of ordinals in `M₁`
also belongs to `M₂`. -/
theorem ordinalPairs_mem_of_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hOrdSub : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₁ → A ∈ M₂)
    {S : V} (hPairs : ∀ p ∈ S, ∃ α β : V, IsOrdinal α ∧ IsOrdinal β ∧ p = ⟨α, β⟩ₖ)
    (hSM₁ : S ∈ M₁) : S ∈ M₂ := by
  have hSub : S ⊆ rank S ×ˢ rank S := by
    intro p hp
    obtain ⟨α, β, hα, hβ, rfl⟩ := hPairs p hp
    have hDbl : SetTheory.doubleton α β ∈ (⟨α, β⟩ₖ : V) := by
      simp [SetTheory.kpair, pair_eq_doubleton]
    have hαLt : α ∈ rank S := by
      rw [← rank_ordinal hα]
      exact (rank_isOrdinal S).transitive _ (rank_lt_of_mem hp) _
        ((rank_isOrdinal _).transitive _ (rank_lt_of_mem hDbl) _
          (rank_lt_of_mem (mem_doubleton_iff.mpr (Or.inl rfl))))
    have hβLt : β ∈ rank S := by
      rw [← rank_ordinal hβ]
      exact (rank_isOrdinal S).transitive _ (rank_lt_of_mem hp) _
        ((rank_isOrdinal _).transitive _ (rank_lt_of_mem hDbl) _
          (rank_lt_of_mem (mem_doubleton_iff.mpr (Or.inr rfl))))
    exact kpair_mem_iff.mpr ⟨hαLt, hβLt⟩
  exact ordinalProd_subset_mem_of_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hOrd₂ hOrdSub
    (rank_isOrdinal S) hSub hSM₁

/-! ### Step 2: `M₁ ⊆ M₂` when `HasChoice M₁` and `OrdSets(M₁) ⊆ M₂` -/

private noncomputable def memPullbackRel {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    (θ g : W) : W :=
  {p ∈ θ ×ˢ θ ; ∃ α ∈ θ, ∃ β ∈ θ, p = ⟨α, β⟩ₖ ∧ g ‘ α ∈ g ‘ β}

private theorem kpair_mem_memPullbackRel {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    {θ g α β : W} (hα : α ∈ θ) (hβ : β ∈ θ) :
    ⟨α, β⟩ₖ ∈ memPullbackRel θ g ↔ g ‘ α ∈ g ‘ β := by
  simp only [memPullbackRel, mem_sep_iff, kpair_mem_iff, kpair_iff]
  constructor
  · rintro ⟨_, α', _, β', _, ⟨rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨⟨hα, hβ⟩, α, hα, β, hβ, ⟨rfl, rfl⟩, h⟩

private theorem memPullbackRel_subset {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    (θ g : W) : memPullbackRel θ g ⊆ θ ×ˢ θ := sep_subset

private noncomputable def setRelPreds {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    (θ E y : W) : W :=
  {α ∈ θ ; ⟨α, y⟩ₖ ∈ E}

private theorem mem_setRelPreds {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    {θ E y α : W} : α ∈ setRelPreds θ E y ↔ α ∈ θ ∧ ⟨α, y⟩ₖ ∈ E := mem_sep_iff

private theorem transitiveSet_eq_of_mem_iso
    (θ E T D g f : V) (hT : IsTransitive T) (hD : IsTransitive D)
    (hIsoG : IsClassMembershipIso (fun α : V ↦ α ∈ θ) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E)
      (fun z : V ↦ z ∈ T) (fun α : V ↦ g ‘ α))
    (hIsoF : IsClassMembershipIso (fun α : V ↦ α ∈ θ) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E)
      (fun z : V ↦ z ∈ D) (fun α : V ↦ f ‘ α)) :
    T = D := by
  have hEq := (classMembershipIso_unique
    (fun α : V ↦ α ∈ θ) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E)
    (fun z : V ↦ z ∈ T) (fun z : V ↦ z ∈ D)
    (fun α : V ↦ g ‘ α) (fun α : V ↦ f ‘ α)
    (by definability) (by definability) (by definability) (by definability)
    (fun a ha b hb ↦ hT.transitive a ha b hb)
    (fun a ha b hb ↦ hD.transitive a ha b hb)
    hIsoG hIsoF).1
  apply mem_ext
  intro z
  exact (congrFun hEq z).to_iff

/-- If `M₁` satisfies Choice and every set of ordinals in `M₁` belongs to `M₂`, then `M₁ ⊆ M₂`.
Proof: well-order `TC({x})` in `M₁`, transport the induced membership relation on ordinals to
`M₂`, collapse it inside `M₂` via Mostowski collapse, and identify the collapsed transitive set
with `TC({x})` in `V` by rigidity (`classMembershipIso_unique`). -/
theorem innerModel_subset_of_ordSets_subset_of_hasChoice
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hAC₁ : HasChoice M₁)
    (hOrdSub : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₁ → A ∈ M₂) :
    ∀ x : V, x ∈ M₁ → x ∈ M₂ := by
  intro x hxM₁
  let x₁ : M₁ := ⟨x, hxM₁⟩
  let T₁ : M₁ := transitiveClosure (SetTheory.singleton x₁)
  have hTVal : T₁.val = transitiveClosure (SetTheory.singleton x) := by
    rw [transitiveClosure_values_agree hTrans₁, singleton_subtype_eq hTrans₁]
  have hTTransV : IsTransitive T₁.val := hTVal ▸ transitiveClosure.isTransitive _
  have hxT : x ∈ T₁.val := by
    rw [hTVal, transitiveClosure_singleton_eq_insert]
    exact mem_insert.mpr (Or.inl rfl)
  obtain ⟨R₁, hR₁WO⟩ := hAC₁.hasWellOrdering T₁
  obtain ⟨hθ₁Ord, g₁, hg₁Iso⟩ := Ordinal.wellOrderTypeVal_spec R₁ T₁ hR₁WO
  let θ₁ : M₁ := Ordinal.wellOrderTypeVal R₁ T₁ hR₁WO
  have hg₁Bij : Bijective g₁ θ₁ T₁ := IsOrderIso.bijective hg₁Iso
  have hg₁BijV : Bijective g₁.val θ₁.val T₁.val :=
    (bijective_subtype_iff hTrans₁ g₁ θ₁ T₁).mp hg₁Bij
  have hθV : IsOrdinal θ₁.val := (isOrdinal_subtype_iff hTrans₁ θ₁).mp hθ₁Ord
  let E₁ : M₁ := memPullbackRel θ₁ g₁
  have hE₁Pair (α β : V) (hα : α ∈ θ₁.val) (hβ : β ∈ θ₁.val) :
      ⟨α, β⟩ₖ ∈ E₁.val ↔ g₁.val ‘ α ∈ g₁.val ‘ β := by
    let α₁ : M₁ := ⟨α, hTrans₁ _ θ₁.property α hα⟩
    let β₁ : M₁ := ⟨β, hTrans₁ _ θ₁.property β hβ⟩
    rw [← kpair_mem_subtype_iff hTrans₁ E₁ α₁ β₁,
      kpair_mem_memPullbackRel (show α₁ ∈ θ₁ from hα) (show β₁ ∈ θ₁ from hβ)]
    change (g₁ ‘ α₁).val ∈ (g₁ ‘ β₁).val ↔ _
    rw [value_subtype_val hTrans₁ g₁ α₁, value_subtype_val hTrans₁ g₁ β₁]
  have hE₁Sub : E₁.val ⊆ θ₁.val ×ˢ θ₁.val := by
    have hs := (subset_subtype_iff hTrans₁ E₁ (θ₁ ×ˢ θ₁)).mp (memPullbackRel_subset θ₁ g₁)
    rwa [transitiveSubtype_prod_val hTrans₁] at hs
  have hE₁M₂ : E₁.val ∈ M₂ :=
    ordinalProd_subset_mem_of_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hOrd₂ hOrdSub
      hθV hE₁Sub E₁.property
  let θ₂ : M₂ := ⟨θ₁.val, hOrd₂ θ₁.val hθV⟩
  let E₂ : M₂ := ⟨E₁.val, hE₁M₂⟩
  -- Verify `E₂` is well-founded and extensional on `θ₂` inside `M₂`.
  let C₂ : M₂ → Prop := fun α ↦ α ∈ θ₂
  let rel₂ : M₂ → M₂ → Prop := fun α β ↦ ⟨α, β⟩ₖ ∈ E₂
  have hC₂Def : ℒₛₑₜ-predicate[M₂] C₂ := by unfold C₂; definability
  have hRel₂Def : ℒₛₑₜ-relation[M₂] rel₂ := by unfold rel₂; definability
  have hWF₂ : IsWellFoundedClassRelation C₂ rel₂ := by
    refine ⟨?_, ?_⟩
    · intro y _hy
      refine ⟨setRelPreds θ₂ E₂ y, fun α ↦ ?_⟩
      exact mem_setRelPreds
    · intro A hASub hANe
      let img : V := g₁.val “ A.val
      have hImgNe : IsNonempty img := by
        obtain ⟨α₂, hα₂A⟩ := hANe
        have hαθ : α₂.val ∈ θ₁.val := hASub α₂ hα₂A
        obtain ⟨y, _, hαy⟩ := exists_of_mem_function hg₁BijV.mem_function α₂.val hαθ
        exact ⟨y, mem_image_iff.mpr ⟨α₂.val, hα₂A, hαy⟩⟩
      letI : IsNonempty img := hImgNe
      obtain ⟨y, hyImg, hMin⟩ := foundation img
      obtain ⟨α, hαA, hαy⟩ := mem_image_iff.mp hyImg
      have hαM₂ : α ∈ M₂ := hTrans₂ _ A.property α hαA
      let α₂ : M₂ := ⟨α, hαM₂⟩
      have hαθ : α ∈ θ₁.val := hASub α₂ hαA
      have hgα : g₁.val ‘ α = y := value_eq_of_kpair_mem hg₁BijV.mem_function hαy
      refine ⟨α₂, hαA, fun β₂ hβ₂A hRel ↦ ?_⟩
      have hβθ : β₂.val ∈ θ₁.val := hASub β₂ hβ₂A
      have hPairV : ⟨β₂.val, α⟩ₖ ∈ E₁.val := (kpair_mem_subtype_iff hTrans₂ E₂ β₂ α₂).mp hRel
      have hMemV : g₁.val ‘ β₂.val ∈ y := hgα ▸ (hE₁Pair β₂.val α hβθ hαθ).mp hPairV
      have hβImg : g₁.val ‘ β₂.val ∈ img := by
        obtain ⟨w, _, hβw⟩ := exists_of_mem_function hg₁BijV.mem_function β₂.val hβθ
        have hgw : g₁.val ‘ β₂.val = w := value_eq_of_kpair_mem hg₁BijV.mem_function hβw
        exact mem_image_iff.mpr ⟨β₂.val, hβ₂A, hgw.symm ▸ hβw⟩
      exact hMin (g₁.val ‘ β₂.val) hβImg hMemV
  have hExt₂ : IsExtensionalClassRelation C₂ rel₂ := by
    intro α₂ hα₂ β₂ hβ₂ hIff
    apply Subtype.ext
    have hEqVal : g₁.val ‘ α₂.val = g₁.val ‘ β₂.val := by
      have hαT : g₁.val ‘ α₂.val ∈ T₁.val :=
        hg₁BijV.range_eq ▸ value_mem_range hg₁BijV.mem_function hα₂
      have hβT : g₁.val ‘ β₂.val ∈ T₁.val :=
        hg₁BijV.range_eq ▸ value_mem_range hg₁BijV.mem_function hβ₂
      apply mem_ext
      intro z
      constructor
      · intro hz
        have hzT : z ∈ T₁.val := hTTransV.transitive _ hαT z hz
        obtain ⟨γ, hγz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hzT)
        have hγθ : γ ∈ θ₁.val := (mem_of_mem_functions hg₁BijV.mem_function hγz).1
        have hγVal : g₁.val ‘ γ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hγz
        let γ₂ : M₂ := ⟨γ, hTrans₂ _ θ₂.property γ hγθ⟩
        have h1 : rel₂ γ₂ α₂ :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ α₂).mpr
            ((hE₁Pair γ α₂.val hγθ hα₂).mpr (hγVal.symm ▸ hz))
        have h2 : ⟨γ, β₂.val⟩ₖ ∈ E₁.val :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ β₂).mp ((hIff γ₂ hγθ).mp h1)
        exact hγVal ▸ (hE₁Pair γ β₂.val hγθ hβ₂).mp h2
      · intro hz
        have hzT : z ∈ T₁.val := hTTransV.transitive _ hβT z hz
        obtain ⟨γ, hγz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hzT)
        have hγθ : γ ∈ θ₁.val := (mem_of_mem_functions hg₁BijV.mem_function hγz).1
        have hγVal : g₁.val ‘ γ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hγz
        let γ₂ : M₂ := ⟨γ, hTrans₂ _ θ₂.property γ hγθ⟩
        have h1 : rel₂ γ₂ β₂ :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ β₂).mpr
            ((hE₁Pair γ β₂.val hγθ hβ₂).mpr (hγVal.symm ▸ hz))
        have h2 : ⟨γ, α₂.val⟩ₖ ∈ E₁.val :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ α₂).mp ((hIff γ₂ hγθ).mpr h1)
        exact hγVal ▸ (hE₁Pair γ α₂.val hγθ hα₂).mp h2
    obtain ⟨w₁, _, hαw⟩ := exists_of_mem_function hg₁BijV.mem_function α₂.val hα₂
    obtain ⟨w₂, _, hβw⟩ := exists_of_mem_function hg₁BijV.mem_function β₂.val hβ₂
    have hwEq : w₁ = w₂ :=
      (value_eq_of_kpair_mem hg₁BijV.mem_function hαw).symm.trans
        (hEqVal.trans (value_eq_of_kpair_mem hg₁BijV.mem_function hβw))
    exact hg₁BijV.injective α₂.val β₂.val w₁ hαw (hwEq ▸ hβw)
  -- Collapse `(θ₂, E₂)` inside `M₂` to a transitive set `D₂ ∈ M₂`.
  let π₂ : M₂ → M₂ := transitiveCollapse C₂ rel₂ hC₂Def hRel₂Def hWF₂
  have hπ₂Def : ℒₛₑₜ-function₁[M₂] π₂ := transitiveCollapse.definable C₂ rel₂ hC₂Def hRel₂Def hWF₂
  have hπ₂Iso := transitiveCollapse_isClassMembershipIso C₂ rel₂ hC₂Def hRel₂Def hWF₂ hExt₂
  let f₂ : M₂ := classFunctionRestriction π₂ hπ₂Def θ₂
  let D₂ : M₂ := range f₂
  have hf₂FunU : f₂ ∈ D₂ ^ θ₂ := by
    letI := classFunctionRestriction.isFunction π₂ hπ₂Def θ₂
    have h := IsFunction.mem_function f₂
    rwa [domain_classFunctionRestriction] at h
  have hf₂FunV : f₂.val ∈ D₂.val ^ θ₁.val := by
    simpa only [θ₂] using (mem_function_subtype_iff hTrans₂ f₂ θ₂ D₂).mp hf₂FunU
  have hf₂Val (α : M₂) (hα : α ∈ θ₂) : f₂.val ‘ α.val = (π₂ α).val := by
    apply value_eq_of_kpair_mem hf₂FunV
    exact (kpair_mem_subtype_iff hTrans₂ f₂ α (π₂ α)).mp
      (kpair_mem_classFunctionRestriction.mpr ⟨hα, rfl⟩)
  have hD₂TransU : IsTransitive D₂ := by
    refine ⟨?_⟩
    intro z hz w hw
    obtain ⟨α₂, hαz⟩ := mem_range_iff.mp hz
    obtain ⟨hαθ, hπα⟩ := kpair_mem_classFunctionRestriction.mp hαz
    obtain ⟨β₂, hβθ, _, hπβ⟩ := (mem_transitiveCollapse C₂ rel₂ hC₂Def hRel₂Def hWF₂ hαθ).mp
      (hπα ▸ hw)
    exact mem_range_iff.mpr ⟨β₂, kpair_mem_classFunctionRestriction.mpr ⟨hβθ, hπβ⟩⟩
  have hD₂TransV : IsTransitive D₂.val := (isTransitive_subtype_iff hTrans₂ D₂).mp hD₂TransU
  -- Compare `g₁.val` and `f₂.val` as membership isomorphisms in `V` via `transitiveSet_eq_of_mem_iso`.
  have hIsoG : IsClassMembershipIso (fun α : V ↦ α ∈ θ₁.val) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E₁.val)
      (fun z : V ↦ z ∈ T₁.val) (fun α : V ↦ g₁.val ‘ α) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α hα
      exact hg₁BijV.range_eq ▸ value_mem_range hg₁BijV.mem_function hα
    · intro z hz
      obtain ⟨α, hαz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hz)
      exact ⟨α, (mem_of_mem_functions hg₁BijV.mem_function hαz).1,
        value_eq_of_kpair_mem hg₁BijV.mem_function hαz⟩
    · intro α hα β hβ hEq
      obtain ⟨w₁, _, hαw⟩ := exists_of_mem_function hg₁BijV.mem_function α hα
      obtain ⟨w₂, _, hβw⟩ := exists_of_mem_function hg₁BijV.mem_function β hβ
      have hw : w₁ = w₂ :=
        (value_eq_of_kpair_mem hg₁BijV.mem_function hαw).symm.trans
          (hEq.trans (value_eq_of_kpair_mem hg₁BijV.mem_function hβw))
      exact hg₁BijV.injective α β w₁ hαw (hw ▸ hβw)
    · intro α hα β hβ
      exact hE₁Pair α β hα hβ
  have hIsoF : IsClassMembershipIso (fun α : V ↦ α ∈ θ₁.val) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E₁.val)
      (fun z : V ↦ z ∈ D₂.val) (fun α : V ↦ f₂.val ‘ α) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α hα
      exact range_subset_of_mem_function hf₂FunV _ (value_mem_range hf₂FunV hα)
    · intro z hz
      let z₂ : M₂ := ⟨z, hTrans₂ _ D₂.property z hz⟩
      obtain ⟨α₂, hαz⟩ := mem_range_iff.mp (show z₂ ∈ range f₂ from hz)
      obtain ⟨hαθ, hπα⟩ := kpair_mem_classFunctionRestriction.mp hαz
      exact ⟨α₂.val, hαθ, (hf₂Val α₂ hαθ).trans (congrArg Subtype.val hπα).symm⟩
    · intro α hα β hβ hEq
      let α₂ : M₂ := ⟨α, hTrans₂ _ θ₂.property α hα⟩
      let β₂ : M₂ := ⟨β, hTrans₂ _ θ₂.property β hβ⟩
      rw [hf₂Val α₂ hα, hf₂Val β₂ hβ] at hEq
      exact congrArg Subtype.val (hπ₂Iso.injective α₂ hα β₂ hβ (Subtype.ext hEq))
    · intro α hα β hβ
      let α₂ : M₂ := ⟨α, hTrans₂ _ θ₂.property α hα⟩
      let β₂ : M₂ := ⟨β, hTrans₂ _ θ₂.property β hβ⟩
      rw [hf₂Val α₂ hα, hf₂Val β₂ hβ, ← kpair_mem_subtype_iff hTrans₂ E₂ α₂ β₂]
      exact hπ₂Iso.mem_iff α₂ hα β₂ hβ
  have hSetEq : T₁.val = D₂.val :=
    transitiveSet_eq_of_mem_iso θ₁.val E₁.val T₁.val D₂.val g₁.val f₂.val
      hTTransV hD₂TransV hIsoG hIsoF
  have hxD₂ : x ∈ D₂.val := hSetEq ▸ hxT
  exact hTrans₂ D₂.val D₂.property x hxD₂

/-! ### Step 3: `M₂ ⊆ M₁` when `HasChoice M₁`, `M₁ ⊆ M₂`, and `OrdSets(M₂) ⊆ M₁` -/

omit [M₂ ⊧ₘ* 𝗭𝗙] in
/-- Induction step for `M₂ ⊆ M₁`: if `y ∈ M₂` has all its members in `M₁`, then `y ⊆ V_{rank y}^{M₁}`,
and pulling `y` back along a `M₁`-well-ordering of `V_{rank y}^{M₁}` (which also lies in `M₂`)
gives a set of ordinals in `M₂`, hence in `M₁`, recovering `y ∈ M₁`. -/
theorem mem_of_subset_of_hasChoice_and_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hAC₁ : HasChoice M₁)
    (hSub : ∀ x : V, x ∈ M₁ → x ∈ M₂)
    (hOrdSub₂ : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₂ → A ∈ M₁)
    {y : V} (hyM₂ : y ∈ M₂) (hySubM₁ : ∀ z ∈ y, z ∈ M₁) :
    y ∈ M₁ := by
  let α₁ : M₁ := ⟨rank y, hOrd₁ (rank y) (rank_isOrdinal y)⟩
  have hα₁Ord : IsOrdinal α₁ := (isOrdinal_subtype_iff hTrans₁ α₁).mpr (rank_isOrdinal y)
  let W₁ : M₁ := cumulativeHierarchy α₁
  have hySubW₁ : y ⊆ W₁.val := fun z hz ↦
    (mem_cumulativeHierarchy_subtype_val hTrans₁ hα₁Ord z).mpr
      ⟨subset_cumulativeHierarchy_rank y z hz, hySubM₁ z hz⟩
  obtain ⟨R₁, hR₁WO⟩ := hAC₁.hasWellOrdering W₁
  obtain ⟨hθ₁Ord, g₁, hg₁Iso⟩ := Ordinal.wellOrderTypeVal_spec R₁ W₁ hR₁WO
  let θ₁ : M₁ := Ordinal.wellOrderTypeVal R₁ W₁ hR₁WO
  have hθV : IsOrdinal θ₁.val := (isOrdinal_subtype_iff hTrans₁ θ₁).mp hθ₁Ord
  have hg₁BijV : Bijective g₁.val θ₁.val W₁.val :=
    (bijective_subtype_iff hTrans₁ g₁ θ₁ W₁).mp (IsOrderIso.bijective hg₁Iso)
  let θ₂ : M₂ := ⟨θ₁.val, hSub θ₁.val θ₁.property⟩
  let g₂ : M₂ := ⟨g₁.val, hSub g₁.val g₁.property⟩
  let y₂ : M₂ := ⟨y, hyM₂⟩
  let A₂ : M₂ := {ξ ∈ θ₂ ; g₂ ‘ ξ ∈ y₂}
  have hA₂Ord : ∀ ξ ∈ A₂.val, IsOrdinal ξ := fun ξ hξ ↦
    hθV.of_mem ((mem_sep_iff.mp (show (⟨ξ, hTrans₂ _ A₂.property ξ hξ⟩ : M₂) ∈ A₂ from hξ)).1)
  have hA₂M₁ : A₂.val ∈ M₁ := hOrdSub₂ A₂.val hA₂Ord A₂.property
  let A₁ : M₁ := ⟨A₂.val, hA₂M₁⟩
  let y₁ : M₁ := g₁ “ A₁
  have hy₁Eq : y₁.val = y := by
    rw [image_subtype_val hTrans₁ g₁ A₁]
    apply mem_ext
    intro z
    rw [mem_image_iff]
    constructor
    · rintro ⟨ξ, hξA, hξz⟩
      let ξ₂ : M₂ := ⟨ξ, hTrans₂ _ A₂.property ξ hξA⟩
      have hSpec := mem_sep_iff.mp (show ξ₂ ∈ A₂ from hξA)
      have hgz : g₁.val ‘ ξ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hξz
      have hg₂Val : (g₂ ‘ ξ₂).val = z := (value_subtype_val hTrans₂ g₂ ξ₂).trans hgz
      exact hg₂Val ▸ hSpec.2
    · intro hzy
      have hzW : z ∈ W₁.val := hySubW₁ z hzy
      obtain ⟨ξ, hξz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hzW)
      have hξθ : ξ ∈ θ₁.val := (mem_of_mem_functions hg₁BijV.mem_function hξz).1
      let ξ₂ : M₂ := ⟨ξ, hTrans₂ _ θ₂.property ξ hξθ⟩
      have hgz : g₁.val ‘ ξ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hξz
      have hξA : ξ₂ ∈ A₂ := by
        refine mem_sep_iff.mpr ⟨hξθ, ?_⟩
        change (g₂ ‘ ξ₂).val ∈ y
        rw [value_subtype_val hTrans₂ g₂ ξ₂, hgz]
        exact hzy
      exact ⟨ξ, hξA, hξz⟩
  exact hy₁Eq ▸ y₁.property

/-- Closing the membership induction internally via Foundation on `TC({x}) \ V_{succ (rank x)}^{M₁}`,
requiring no definability assumption on `M₁` or `M₂`. -/
theorem innerModel_rev_subset_of_hasChoice_and_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hAC₁ : HasChoice M₁)
    (hSub : ∀ x : V, x ∈ M₁ → x ∈ M₂)
    (hOrdSub₂ : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₂ → A ∈ M₁) :
    ∀ x : V, x ∈ M₂ → x ∈ M₁ := by
  intro x hxM₂
  let x₂ : M₂ := ⟨x, hxM₂⟩
  let T₂ : M₂ := transitiveClosure (SetTheory.singleton x₂)
  have hTVal : T₂.val = transitiveClosure (SetTheory.singleton x) := by
    rw [transitiveClosure_values_agree hTrans₂, singleton_subtype_eq hTrans₂]
  have hTTrans : IsTransitive T₂.val := hTVal ▸ transitiveClosure.isTransitive _
  have hTSubV : T₂.val ⊆ cumulativeHierarchy (succ (rank x)) := by
    have hSub : transitiveClosure (SetTheory.singleton x) ⊆ cumulativeHierarchy (succ (rank x)) := by
      apply transitiveClosure_minimal (cumulativeHierarchy_isTransitive (rank_isOrdinal x).succ)
      intro z hz
      rw [mem_singleton_iff.mp hz]
      exact mem_cumulativeHierarchy_succ_rank x
    exact hTVal ▸ hSub
  let α₁ : M₁ := ⟨succ (rank x), hOrd₁ _ (rank_isOrdinal x).succ⟩
  have hα₁Ord : IsOrdinal α₁ := (isOrdinal_subtype_iff hTrans₁ α₁).mpr (rank_isOrdinal x).succ
  let W : V := (cumulativeHierarchy α₁).val
  have hW_iff (y : V) (hyT : y ∈ T₂.val) : y ∈ W ↔ y ∈ M₁ := by
    rw [mem_cumulativeHierarchy_subtype_val hTrans₁ hα₁Ord y]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTSubV y hyT, h⟩⟩
  let Bad : V := {y ∈ T₂.val ; y ∉ W}
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    letI : IsNonempty Bad := ne_empty_iff_isNonempty.mp hNe
    obtain ⟨y, hyBad, hMin⟩ := foundation Bad
    obtain ⟨hyT, hyNotW⟩ := mem_sep_iff.mp hyBad
    have hyM₂ : y ∈ M₂ := hTrans₂ T₂.val T₂.property y hyT
    have hySubM₁ : ∀ z ∈ y, z ∈ M₁ := by
      intro z hzy
      have hzT : z ∈ T₂.val := hTTrans.transitive y hyT z hzy
      have hzNotBad : z ∉ Bad := fun hBad ↦ hMin z hBad hzy
      have hzW : z ∈ W := by
        by_contra hzNotW
        exact hzNotBad (mem_sep_iff.mpr ⟨hzT, hzNotW⟩)
      exact (hW_iff z hzT).mp hzW
    have hyM₁ : y ∈ M₁ :=
      mem_of_subset_of_hasChoice_and_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hAC₁ hSub hOrdSub₂
        hyM₂ hySubM₁
    exact hyNotW ((hW_iff y hyT).mpr hyM₁)
  have hxT : x ∈ T₂.val := by
    rw [hTVal, transitiveClosure_singleton_eq_insert]
    exact mem_insert.mpr (Or.inl rfl)
  by_contra hxNotM₁
  have hxBad : x ∈ Bad := mem_sep_iff.mpr ⟨hxT, fun hxW ↦ hxNotM₁ ((hW_iff x hxT).mp hxW)⟩
  rw [hBadEmpty] at hxBad
  exact not_mem_empty hxBad

/-! ### Step 4: Vopěnka–Hrbáček / Balcar–Vopěnka Equality Theorem -/

/-- **Vopěnka–Hrbáček Theorem**: two transitive `ZF` inner models with the same sets of ordinals,
where the first satisfies the Axiom of Choice, contain the exact same sets. -/
theorem innerModel_eq_of_same_ordSets_of_hasChoice_left
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hAC₁ : HasChoice M₁)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ := by
  have hSub : ∀ x : V, x ∈ M₁ → x ∈ M₂ :=
    innerModel_subset_of_ordSets_subset_of_hasChoice hTrans₁ hTrans₂ hOrd₁ hOrd₂ hAC₁
      (fun A hA hAM₁ ↦ (hSameOrdSets A hA).mp hAM₁)
  have hRev : ∀ x : V, x ∈ M₂ → x ∈ M₁ :=
    innerModel_rev_subset_of_hasChoice_and_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hAC₁ hSub
      (fun A hA hAM₂ ↦ (hSameOrdSets A hA).mpr hAM₂)
  exact Set.ext fun x ↦ ⟨hSub x, hRev x⟩

/-- **Symmetric Vopěnka–Hrbáček Theorem**: if `M₁, M₂` are two transitive `ZF` inner models
having the same sets of ordinals and at least one of them satisfies Choice, then `M₁ = M₂`. -/
theorem innerModel_eq_of_same_ordSets_of_hasChoice
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hAC : HasChoice M₁ ∨ HasChoice M₂)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ := by
  rcases hAC with hAC₁ | hAC₂
  · exact innerModel_eq_of_same_ordSets_of_hasChoice_left hTrans₁ hTrans₂ hOrd₁ hOrd₂ hAC₁
      hSameOrdSets
  · exact (innerModel_eq_of_same_ordSets_of_hasChoice_left hTrans₂ hTrans₁ hOrd₂ hOrd₁ hAC₂
      (fun A hA ↦ (hSameOrdSets A hA).symm)).symm

theorem innerModel_eq_of_same_ordSets_of_AC_left [M₁ ⊧ₘ* 𝗔𝗖]
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ :=
  innerModel_eq_of_same_ordSets_of_hasChoice_left hTrans₁ hTrans₂ hOrd₁ hOrd₂
    (models_AC_iff.mp inferInstance) hSameOrdSets

theorem innerModel_eq_of_same_ordSets_of_AC_right [M₂ ⊧ₘ* 𝗔𝗖]
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ :=
  (innerModel_eq_of_same_ordSets_of_AC_left hTrans₂ hTrans₁ hOrd₂ hOrd₁
    (fun A hA ↦ (hSameOrdSets A hA).symm)).symm

end TwoInnerModels

end LO.FirstOrder.SetTheory
