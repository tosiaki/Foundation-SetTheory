module

public import Foundation.FirstOrder.SetTheory.FiniteFunctionCompression

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem value_mem_image {f X Y A x : V} (hf : f ∈ Y ^ X)
    (hx : x ∈ X) (hxA : x ∈ A) : f ‘ x ∈ image f A := by
  obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x hx
  exact mem_image_iff.mpr ⟨x, hxA, (value_eq_of_kpair_mem hf hxy).symm ▸ hxy⟩

theorem Bijective.inverse_image_image {e X Y A : V} (he : Bijective e X Y) (hA : A ⊆ X) :
    image (inverse e) (image e A) = A := by
  apply mem_ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_image_iff.mp hx
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hy
    exact he.injective z x y hzy (kpair_mem_inverse_iff.mp hyx) ▸ hz
  · intro hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he.mem_function x (hA x hx)
    exact mem_image_iff.mpr ⟨y, mem_image_iff.mpr ⟨x,hx,hxy⟩, kpair_mem_inverse_iff.mpr hxy⟩

theorem Bijective.image_inverse_image {e X Y A : V} (he : Bijective e X Y) (hA : A ⊆ Y) :
    image e (image (inverse e) A) = A := by
  apply mem_ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨z, hz, hzx⟩ := mem_image_iff.mp hx
    have heq := (value_eq_of_kpair_mem he.mem_function (kpair_mem_inverse_iff.mp hzx)).symm.trans
      (value_eq_of_kpair_mem he.mem_function hxy)
    exact heq ▸ hz
  · intro hy
    obtain ⟨x, _, hyx⟩ := exists_of_mem_function he.symm.mem_function y (hA y hy)
    exact mem_image_iff.mpr ⟨x, mem_image_iff.mpr ⟨y,hy,hyx⟩, kpair_mem_inverse_iff.mp hyx⟩

theorem Bijective.value_inverse_value {e X Y y : V} (he : Bijective e X Y) (hy : y ∈ Y) :
    e ‘ ((inverse e) ‘ y) = y := by
  obtain ⟨x, _, hyx⟩ := exists_of_mem_function he.symm.mem_function y hy
  rw [value_eq_of_kpair_mem he.symm.mem_function hyx]
  exact value_eq_of_kpair_mem he.mem_function (kpair_mem_inverse_iff.mp hyx)

/-- Compression of countable finitary operations is invariant under bijections. -/
theorem finiteElementFunction_compression_transport {e K X : V} (he : Bijective e K X)
    (hCompress : ∀ q ∈ ((K ^ (ω : V)) ^ (finiteSubsets K)),
      ∃ f ∈ K ^ (finiteSubsets K), ∀ a ⊆ K,
        IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a)
    {q : V} (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X))) :
    ∃ f ∈ X ^ (finiteSubsets X), ∀ a ⊆ X,
      IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a := by
  have hImage (s : V) (hs : s ∈ finiteSubsets K) : image e s ∈ finiteSubsets X :=
    mem_finiteSubsets.mpr ⟨image_subset_of_mem_function he.mem_function,
      (mem_finiteSubsets.mp hs).2.image_of_mem_function he.mem_function (mem_finiteSubsets.mp hs).1⟩
  have hInvImage (s : V) (hs : s ∈ finiteSubsets X) : image (inverse e) s ∈ finiteSubsets K :=
    mem_finiteSubsets.mpr ⟨image_subset_of_mem_function he.symm.mem_function,
      (mem_finiteSubsets.mp hs).2.image_of_mem_function he.symm.mem_function (mem_finiteSubsets.mp hs).1⟩
  have hVal (s : V) (hs : s ∈ finiteSubsets K) :
      compose (q ‘ (image e s)) (inverse e) ∈ K ^ (ω : V) :=
    compose_function (range_subset_of_mem_function hq _ (value_mem_range hq (hImage s hs)))
      he.symm.mem_function
  obtain ⟨r, hr, hrr⟩ := graph_exists_mem_function_of_definableFunction
    (finiteSubsets K) (K ^ (ω : V)) (fun s ↦ compose (q ‘ (image e s)) (inverse e))
    (by definability) hVal
  have hrv (s : V) (hs : s ∈ finiteSubsets K) :
      r ‘ s = compose (q ‘ (image e s)) (inverse e) :=
    value_eq_of_kpair_mem hr ((hrr s hs _).mpr rfl)
  obtain ⟨g, hg, hgClose⟩ := hCompress r hr
  have hfVal (s : V) (hs : s ∈ finiteSubsets X) : e ‘ (g ‘ (image (inverse e) s)) ∈ X :=
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function
      (range_subset_of_mem_function hg _ (value_mem_range hg (hInvImage s hs))))
  obtain ⟨f, hf, hff⟩ := graph_exists_mem_function_of_definableFunction
    (finiteSubsets X) X (fun s ↦ e ‘ (g ‘ (image (inverse e) s))) (by definability) hfVal
  have hfv (s : V) (hs : s ∈ finiteSubsets X) : f ‘ s = e ‘ (g ‘ (image (inverse e) s)) :=
    value_eq_of_kpair_mem hf ((hff s hs _).mpr rfl)
  refine ⟨f, hf, fun a ha hClosed ↦ ?_⟩
  let b := image (inverse e) a
  have hbK : b ⊆ K := image_subset_of_mem_function he.symm.mem_function
  have hEb : image e b = a := he.image_inverse_image ha
  have hbClosed : IsClosedUnderFiniteElementFunction g b := by
    intro t ht
    have htK := finiteSubsets_mono hbK t ht
    have hEt : image e t ∈ finiteSubsets a := mem_finiteSubsets.mpr
      ⟨hEb ▸ image_mono (mem_finiteSubsets.mp ht).1,
        (mem_finiteSubsets.mp ht).2.image_of_mem_function he.mem_function (mem_finiteSubsets.mp htK).1⟩
    have hOut := hClosed (image e t) hEt
    rw [hfv _ (hImage t htK), he.inverse_image_image (mem_finiteSubsets.mp htK).1] at hOut
    have hgK := range_subset_of_mem_function hg _ (value_mem_range hg htK)
    have hBack := value_mem_image he.symm.mem_function (ha _ hOut) hOut
    rw [he.inverse_value_value hgK] at hBack
    exact hBack
  have hbAll := hgClose b hbK hbClosed
  intro s hs n hn
  have hsX := finiteSubsets_mono ha s hs
  have hsB : image (inverse e) s ∈ finiteSubsets b := mem_finiteSubsets.mpr
    ⟨image_mono (mem_finiteSubsets.mp hs).1,
      (mem_finiteSubsets.mp hs).2.image_of_mem_function he.symm.mem_function (mem_finiteSubsets.mp hsX).1⟩
  have hOut := hbAll _ hsB n hn
  rw [hrv _ (hInvImage s hsX)] at hOut
  have hEnum := range_subset_of_mem_function hq _ (value_mem_range hq (hImage _ (hInvImage s hsX)))
  rw [value_compose_eq hEnum he.symm.mem_function hn,
    he.image_inverse_image (mem_finiteSubsets.mp hsX).1] at hOut
  have hForward := value_mem_image he.mem_function (hbK _ hOut) hOut
  have hqEnum := range_subset_of_mem_function hq _ (value_mem_range hq hsX)
  rw [he.value_inverse_value (range_subset_of_mem_function hqEnum _ (value_mem_range hqEnum hn))] at hForward
  exact hEb ▸ hForward

end LO.FirstOrder.SetTheory
