module

public import Foundation.FirstOrder.SetTheory.TransitiveSetOperations
public import Foundation.FirstOrder.SetTheory.Cardinal
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
variable {U : Set V}

/-- Transitivity recovers both components of a native Kuratowski pair.
No choice of graph presentations is involved. -/
theorem kpair_components_mem_of_mem_transitive
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {x y : V} (hxy : ⟨x, y⟩ₖ ∈ U) :
    x ∈ U ∧ y ∈ U := by
  have hPair : doubleton x y ∈ U := hU _ hxy _ (by simp [kpair, pair_eq_doubleton])
  exact ⟨hU _ hPair _ (by simp), hU _ hPair _ (by simp)⟩

variable [Nonempty U] [U ⊧ₘ* 𝗭]

theorem kpair_mem_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f x y : U) :
    (⟨x, y⟩ₖ : U) ∈ f ↔ ⟨x.val, y.val⟩ₖ ∈ f.val := by
  change (⟨x, y⟩ₖ : U).val ∈ f.val ↔ _
  rw [transitiveSubtype_kpair_val hU]

theorem domain_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    (domain f).val = domain f.val := by
  ext x
  constructor
  · intro hx
    let xU : U := ⟨x, hU _ (domain f).property _ hx⟩
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp (show xU ∈ domain f from hx)
    exact mem_domain_iff.mpr ⟨y.val, (kpair_mem_subtype_iff hU f xU y).mp hxy⟩
  · intro hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    obtain ⟨hxU, hyU⟩ := kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxy)
    exact (mem_domain_iff.mpr ⟨(⟨y, hyU⟩ : U),
      (kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨y, hyU⟩).mpr hxy⟩ :
        (⟨x, hxU⟩ : U) ∈ domain f)

theorem range_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    (range f).val = range f.val := by
  ext y
  constructor
  · intro hy
    let yU : U := ⟨y, hU _ (range f).property _ hy⟩
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (show yU ∈ range f from hy)
    exact mem_range_iff.mpr ⟨x.val, (kpair_mem_subtype_iff hU f x yU).mp hxy⟩
  · intro hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    obtain ⟨hxU, hyU⟩ := kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxy)
    exact (mem_range_iff.mpr ⟨(⟨x, hxU⟩ : U),
      (kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨y, hyU⟩).mpr hxy⟩ :
        (⟨y, hyU⟩ : U) ∈ range f)

/-- The range bound in the native definition of graph value is redundant
once its witnessing pair is supplied. This holds for arbitrary graphs. -/
theorem mem_value_iff_exists_kpair {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    {f x z : W} : z ∈ f ‘ x ↔ ∃ y, z ∈ y ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · intro h
    exact (mem_sep_iff.mp h).2
  · rintro ⟨y, hzy, hxy⟩
    exact mem_sep_iff.mpr ⟨mem_sUnion_iff.mpr
      ⟨y, mem_range_iff.mpr ⟨x, hxy⟩, hzy⟩, y, hzy, hxy⟩

theorem value_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f x : U) :
    (f ‘ x).val = f.val ‘ x.val := by
  ext z
  constructor
  · intro hz
    let zU : U := ⟨z, hU _ (f ‘ x).property _ hz⟩
    obtain ⟨y, hzy, hxy⟩ := mem_value_iff_exists_kpair.mp
      (show zU ∈ f ‘ x from hz)
    exact mem_value_iff_exists_kpair.mpr ⟨y.val, hzy,
      (kpair_mem_subtype_iff hU f x y).mp hxy⟩
  · intro hz
    obtain ⟨y, hzy, hxy⟩ := mem_value_iff_exists_kpair.mp hz
    have hyU := (kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxy)).2
    have hzU := hU y hyU z hzy
    exact (mem_value_iff_exists_kpair.mpr ⟨(⟨y, hyU⟩ : U), hzy,
      (kpair_mem_subtype_iff hU f x ⟨y, hyU⟩).mpr hxy⟩ :
        (⟨z, hzU⟩ : U) ∈ f ‘ x)

/-- Functionhood with specified native domain and codomain is absolute
for a transitive inherited-membership subtype. -/
theorem mem_function_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f X Y : U) :
    f ∈ Y ^ X ↔ f.val ∈ Y.val ^ X.val := by
  constructor
  · intro hf
    apply mem_function.intro
    · have hs := (subset_subtype_iff hU f (X ×ˢ Y)).mp (subset_prod_of_mem_function hf)
      simpa only [transitiveSubtype_prod_val hU] using hs
    · intro x hx
      let xU : U := ⟨x, hU _ X.property _ hx⟩
      obtain ⟨y, hxy, hUnique⟩ := exists_unique_of_mem_function hf xU hx
      refine ⟨y.val, (kpair_mem_subtype_iff hU f xU y).mp hxy, ?_⟩
      intro z hxz
      have hzU := (kpair_components_mem_of_mem_transitive hU
        (hU _ f.property _ hxz)).2
      exact congrArg Subtype.val (hUnique ⟨z, hzU⟩
        ((kpair_mem_subtype_iff hU f xU ⟨z, hzU⟩).mpr hxz))
  · intro hf
    apply mem_function.intro
    · apply (subset_subtype_iff hU f (X ×ˢ Y)).mpr
      simpa only [transitiveSubtype_prod_val hU] using subset_prod_of_mem_function hf
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := exists_of_mem_function hf x.val hx
      let yU : U := ⟨y, hU _ Y.property _ hy⟩
      refine ⟨yU, (kpair_mem_subtype_iff hU f x yU).mpr hxy, ?_⟩
      intro z hxz
      apply Subtype.ext
      exact (exists_unique_of_mem_function hf x.val hx).unique
        ((kpair_mem_subtype_iff hU f x z).mp hxz) hxy

theorem isFunction_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    IsFunction f ↔ IsFunction f.val := by
  rw [isFunction_iff, isFunction_iff,
    mem_function_subtype_iff hU, domain_subtype_val hU, range_subtype_val hU]

theorem injective_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    Injective f ↔ Injective f.val := by
  constructor
  · intro hf x y z hxz hyz
    obtain ⟨hxU, hzU⟩ := kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxz)
    have hyU := (kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hyz)).1
    exact congrArg Subtype.val (hf ⟨x, hxU⟩ ⟨y, hyU⟩ ⟨z, hzU⟩
      ((kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨z, hzU⟩).mpr hxz)
      ((kpair_mem_subtype_iff hU f ⟨y, hyU⟩ ⟨z, hzU⟩).mpr hyz))
  · intro hf x y z hxz hyz
    apply Subtype.ext
    exact hf x.val y.val z.val ((kpair_mem_subtype_iff hU f x z).mp hxz)
      ((kpair_mem_subtype_iff hU f y z).mp hyz)

/-- Full native powerset closure recovers every ambient function graph
between two members of the subtype. -/
theorem mem_of_mem_function_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) {X Y : U} {f : V}
    (hf : f ∈ Y.val ^ X.val) : f ∈ U := by
  apply transitiveSubtype_mem_of_subset hU hPow (X ×ˢ Y)
  simpa only [transitiveSubtype_prod_val hU] using subset_prod_of_mem_function hf

theorem cardLE_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (X Y : U) : X ≤# Y ↔ X.val ≤# Y.val := by
  constructor
  · rintro ⟨f, hf, hInj⟩
    exact ⟨f.val, (mem_function_subtype_iff hU f X Y).mp hf,
      (injective_subtype_iff hU f).mp hInj⟩
  · rintro ⟨f, hf, hInj⟩
    let fU : U := ⟨f, mem_of_mem_function_subtype hU hPow hf⟩
    exact ⟨fU, (mem_function_subtype_iff hU fU X Y).mpr hf,
      (injective_subtype_iff hU fU).mpr hInj⟩

theorem cardEQ_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (X Y : U) : X ≋ Y ↔ X.val ≋ Y.val :=
  and_congr (cardLE_subtype_iff hU hPow X Y) (cardLE_subtype_iff hU hPow Y X)

theorem cardLT_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (X Y : U) : X <# Y ↔ X.val <# Y.val :=
  and_congr (cardLE_subtype_iff hU hPow X Y) (not_congr (cardLE_subtype_iff hU hPow Y X))

/-- Cardinalhood is absolute because ordinalhood is bounded-absolute and
every possible smaller-cardinality graph witness is present. -/
theorem isCardinal_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (κ : U) : IsCardinal κ ↔ IsCardinal κ.val := by
  constructor
  · intro hκ
    refine ⟨(isOrdinal_subtype_iff hU κ).mp hκ.1, ?_⟩
    intro α hα hEq
    let αU : U := ⟨α, hU _ κ.property _ hα⟩
    exact hκ.2 αU hα ((cardEQ_subtype_iff hU hPow αU κ).mpr hEq)
  · intro hκ
    refine ⟨(isOrdinal_subtype_iff hU κ).mpr hκ.1, ?_⟩
    intro α hα hEq
    exact hκ.2 α.val hα ((cardEQ_subtype_iff hU hPow α κ).mp hEq)

end LO.FirstOrder.SetTheory
