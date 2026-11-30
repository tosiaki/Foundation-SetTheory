module

public import Foundation.FirstOrder.SetTheory.InternalGodelBasicPresentations
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFunctionComposition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem internalGodelDoubletonFunctionCertificate :
    IsInternalSetBoundedFunctionCertificate (2 : V)
      (fun w : V ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) := by
  letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) := by
    definability
  exact internalGodelDoubletonPresentation.certificate

/-- General binary composition with doubleton, with arbitrary native input
arity and arbitrary certified functions. No intermediate graph is bound. -/
theorem IsInternalSetBoundedFunctionCertificate.doubleton {k : V} {F G : V → V}
    (hF : IsInternalSetBoundedFunctionCertificate k F)
    (hG : IsInternalSetBoundedFunctionCertificate k G) :
    IsInternalSetBoundedFunctionCertificate k (fun w ↦ doubleton (F w) (G w)) := by
  let H : Fin 2 → V → V := ![F,G]
  have hH : ∀ i, IsInternalSetBoundedFunctionCertificate k (H i) :=
    Fin.cases hF (Fin.cases hG (fun j ↦ Fin.elim0 j))
  apply (internalGodelDoubletonFunctionCertificate.comp hH).congr
  intro w
  have hZero : (quoteNativeTuple (fun i ↦ H i w)) ‘ (0 : V) = F w :=
    quoteNativeTuple_value (fun i ↦ H i w) 0
  have hOne : (quoteNativeTuple (fun i ↦ H i w)) ‘ (1 : V) = G w :=
    quoteNativeTuple_value (fun i ↦ H i w) 1
  exact congrArg₂ (LO.FirstOrder.SetTheory.doubleton (V := V)) hZero hOne

/-- Native Kuratowski pairing is obtained by composing actual doubleton
body transformers. This is a full arbitrary-native-body certificate,
not merely a bounded formula for the pair's graph. -/
theorem internalGodelKPairFunctionCertificate :
    IsInternalSetBoundedFunctionCertificate (2 : V)
      (fun w : V ↦ ⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ) := by
  have hZero : (0 : V) ∈ (2 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 0 2).mpr (by decide)
  have hOne : (1 : V) ∈ (2 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 1 2).mpr (by decide)
  have hP := IsInternalSetBoundedFunctionCertificate.projection hZero
  have hQ := IsInternalSetBoundedFunctionCertificate.projection hOne
  apply ((hP.doubleton hP).doubleton (hP.doubleton hQ)).congr
  intro w
  change doubleton (doubleton (w ‘ (0 : V)) (w ‘ (0 : V)))
    (doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) = ⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ
  unfold kpair
  rw [pair_eq_doubleton,pair_eq_doubleton]
  rfl

/-- Certified pairing of any two certified values over a native input
arity. Nested tuples and coordinate permutations can use this directly. -/
theorem IsInternalSetBoundedFunctionCertificate.kpair {k : V} {F G : V → V}
    (hF : IsInternalSetBoundedFunctionCertificate k F)
    (hG : IsInternalSetBoundedFunctionCertificate k G) :
    IsInternalSetBoundedFunctionCertificate k (fun w ↦ ⟨F w,G w⟩ₖ) := by
  let H : Fin 2 → V → V := ![F,G]
  have hH : ∀ i, IsInternalSetBoundedFunctionCertificate k (H i) :=
    Fin.cases hF (Fin.cases hG (fun j ↦ Fin.elim0 j))
  apply (internalGodelKPairFunctionCertificate.comp hH).congr
  intro w
  have hZero : (quoteNativeTuple (fun i ↦ H i w)) ‘ (0 : V) = F w :=
    quoteNativeTuple_value (fun i ↦ H i w) 0
  have hOne : (quoteNativeTuple (fun i ↦ H i w)) ‘ (1 : V) = G w :=
    quoteNativeTuple_value (fun i ↦ H i w) 1
  exact congrArg₂ (LO.FirstOrder.SetTheory.kpair (V := V)) hZero hOne

end LO.FirstOrder.SetTheory
