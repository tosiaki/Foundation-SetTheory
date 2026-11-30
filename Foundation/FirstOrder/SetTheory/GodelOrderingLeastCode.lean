module

public import Foundation.FirstOrder.SetTheory.GodelWellOrderStepSemantics
public import Foundation.FirstOrder.SetTheory.OrderedImageRestriction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The raw code retains both arguments, even when its label is unary. -/
theorem godelOrderingCodeDomain_code_iff {S l a b : V} :
    (⟨⟨l,b⟩ₖ,a⟩ₖ : V) ∈ godelOrderingCodeDomain S ↔
      l ∈ (godelOrderingLabelDomain : V) ∧ b ∈ S ∧ a ∈ S := by
  simp only [godelOrderingCodeDomain,kpair_mem_iff,and_assoc]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The unchanged nested product order compares first arguments, then
second arguments, and only then operation labels. -/
theorem godelOrderingCodeOrder_code_iff {R S l l' a a' b b' : V}
    (hl : l ∈ (godelOrderingLabelDomain : V)) (hl' : l' ∈ (godelOrderingLabelDomain : V))
    (ha : a ∈ S) (ha' : a' ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) :
    (⟨⟨⟨l,b⟩ₖ,a⟩ₖ,⟨⟨l',b'⟩ₖ,a'⟩ₖ⟩ₖ : V) ∈ godelOrderingCodeOrder R S ↔
      ⟨a,a'⟩ₖ ∈ R ∨
        (a = a' ∧ (⟨b,b'⟩ₖ ∈ R ∨ (b = b' ∧ ⟨l,l'⟩ₖ ∈ (godelOrderingLabelOrder : V)))) := by
  simp only [godelOrderingCodeOrder,kpair_mem_orderProdRel_iff,
    kpair_mem_iff,hl,hl',ha,ha',hb,hb',true_and]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- With the label and first argument fixed, the real code order is
exactly the second-argument order; it does not discard that coordinate. -/
theorem godelOrderingCodeOrder_same_label_first_iff {R S l a b b' : V}
    (hR : IsStrictLinearOrderOn R S) (hl : l ∈ (godelOrderingLabelDomain : V))
    (ha : a ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) :
    (⟨⟨⟨l,b⟩ₖ,a⟩ₖ,⟨⟨l,b'⟩ₖ,a⟩ₖ⟩ₖ : V) ∈ godelOrderingCodeOrder R S ↔
      ⟨b,b'⟩ₖ ∈ R := by
  rw [godelOrderingCodeOrder_code_iff hl hl ha ha hb hb']
  simp only [hR.irrefl ha,
    godelOrderingLabelOrder_isWellOrderOn.1.irrefl hl,false_or,true_and,
    and_false,or_false]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Unary evaluation ignores the second argument, although the original
code domain and code order still retain it. -/
theorem godelOrderingCodeValue_unary {l : V}
    (hUnary : kpair.π₂ l ≠ (0 : V)) (a b : V) :
    godelOrderingCodeValue (⟨⟨l,b⟩ₖ,a⟩ₖ : V) =
      internalGodelUnaryValue (kpair.π₁ l) a := by
  simp only [godelOrderingCodeValue,kpair.π₁_kpair,kpair.π₂_kpair]
  simp only [godelOrderingLabelValue,if_neg hUnary]

/-- Any least code whose output is independent of its second argument
must use the least possible second argument. This is a fiber statement,
not merely a surjectivity witness. -/
theorem IsLeastFiberCode.godelOrdering_secondArgument_isLeast
    {R S l a b y : V} (hR : IsStrictLinearOrderOn R S)
    (hc : IsLeastFiberCode (godelOrderingCodeOrder R S)
      (godelOrderingCodeDomain S) (godelOrderingEvaluation S) ⟨⟨l,b⟩ₖ,a⟩ₖ y)
    (hIndependent : ∀ d ∈ S,
      godelOrderingCodeValue (⟨⟨l,d⟩ₖ,a⟩ₖ : V) =
        godelOrderingCodeValue (⟨⟨l,b⟩ₖ,a⟩ₖ : V)) :
    IsLeastOf R S b := by
  obtain ⟨hl,hb,ha⟩ := godelOrderingCodeDomain_code_iff.mp hc.1
  have hy := (kpair_mem_godelOrderingEvaluation.mp hc.2.1).2
  refine ⟨hb,?_⟩
  intro d hd
  have hD : (⟨⟨l,d⟩ₖ,a⟩ₖ : V) ∈ godelOrderingCodeDomain S :=
    godelOrderingCodeDomain_code_iff.mpr ⟨hl,hd,ha⟩
  have hRow : (⟨⟨⟨l,d⟩ₖ,a⟩ₖ,y⟩ₖ : V) ∈ godelOrderingEvaluation S :=
    kpair_mem_godelOrderingEvaluation.mpr ⟨hD,hy.trans (hIndependent d hd).symm⟩
  rcases hc.2.2 _ hD hRow with he | hlt
  · exact Or.inl (kpair_iff.mp (kpair_iff.mp he).1).2
  · exact Or.inr
      ((godelOrderingCodeOrder_same_label_first_iff hR hl ha hb hd).mp hlt)

/-- In particular, the dummy argument of an original least unary code
is the least carrier element, not necessarily its first argument. -/
theorem IsLeastFiberCode.godelOrdering_unary_secondArgument_isLeast
    {R S l a b y : V} (hR : IsStrictLinearOrderOn R S)
    (hc : IsLeastFiberCode (godelOrderingCodeOrder R S)
      (godelOrderingCodeDomain S) (godelOrderingEvaluation S) ⟨⟨l,b⟩ₖ,a⟩ₖ y)
    (hUnary : kpair.π₂ l ≠ (0 : V)) : IsLeastOf R S b := by
  apply hc.godelOrdering_secondArgument_isLeast hR
  intro d _hd
  rw [godelOrderingCodeValue_unary hUnary,godelOrderingCodeValue_unary hUnary]

/-- Replacing a unary dummy argument by the least carrier element keeps
the exact output and never increases the unchanged original code order. -/
theorem godelOrderingUnaryCode_normalization {R S l a b m : V}
    (hl : l ∈ (godelOrderingLabelDomain : V)) (ha : a ∈ S) (hb : b ∈ S)
    (hUnary : kpair.π₂ l ≠ (0 : V)) (hm : IsLeastOf R S m) :
    (⟨⟨⟨l,m⟩ₖ,a⟩ₖ,godelOrderingCodeValue (⟨⟨l,b⟩ₖ,a⟩ₖ : V)⟩ₖ : V) ∈
      godelOrderingEvaluation S ∧
    ((⟨⟨l,m⟩ₖ,a⟩ₖ : V) = ⟨⟨l,b⟩ₖ,a⟩ₖ ∨
      (⟨⟨⟨l,m⟩ₖ,a⟩ₖ,⟨⟨l,b⟩ₖ,a⟩ₖ⟩ₖ : V) ∈ godelOrderingCodeOrder R S) := by
  constructor
  · apply kpair_mem_godelOrderingEvaluation.mpr
    refine ⟨godelOrderingCodeDomain_code_iff.mpr ⟨hl,hm.1,ha⟩,?_⟩
    rw [godelOrderingCodeValue_unary hUnary,godelOrderingCodeValue_unary hUnary]
  · rcases hm.2 b hb with he | hlt
    · exact Or.inl (he ▸ rfl)
    · exact Or.inr ((godelOrderingCodeOrder_code_iff hl hl ha ha hm.1 hb).mpr
        (Or.inr ⟨rfl,Or.inl hlt⟩))

/-- Retain every binary code and only unary codes using the least
carrier point as their dummy second argument. The ambient raw definitions
are not modified. -/
noncomputable def godelOrderingNormalizedCodeDomain (S m : V) : V :=
  {c ∈ godelOrderingCodeDomain S ;
    kpair.π₂ (kpair.π₁ (kpair.π₁ c)) = (0 : V) ∨ kpair.π₂ (kpair.π₁ c) = m}

instance godelOrderingNormalizedCodeDomain.definable :
    ℒₛₑₜ-function₂[V] godelOrderingNormalizedCodeDomain := by
  have hd : ℒₛₑₜ-relation₃[V] (fun E S m : V ↦ ∀ c,
      c ∈ E ↔ c ∈ godelOrderingCodeDomain S ∧
        (kpair.π₂ (kpair.π₁ (kpair.π₁ c)) = (0 : V) ∨ kpair.π₂ (kpair.π₁ c) = m)) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff,godelOrderingNormalizedCodeDomain,mem_sep_iff]
  rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem godelOrderingNormalizedCodeDomain_code_iff {S m l a b : V} :
    (⟨⟨l,b⟩ₖ,a⟩ₖ : V) ∈ godelOrderingNormalizedCodeDomain S m ↔
      l ∈ (godelOrderingLabelDomain : V) ∧ b ∈ S ∧ a ∈ S ∧
        (kpair.π₂ l = (0 : V) ∨ b = m) := by
  simp only [godelOrderingNormalizedCodeDomain,mem_sep_iff,
    godelOrderingCodeDomain_code_iff,kpair.π₁_kpair,kpair.π₂_kpair,and_assoc]

/-- Normalization is no-later in every original evaluation fiber,
including fibers shared by binary and unary operation codes. -/
theorem godelOrderingNormalizedCodeDomain_fiberDominating {R S m : V}
    (hm : IsLeastOf R S m) :
    IsFiberDominatingSubset (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S)
      (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m) := by
  refine ⟨sep_subset,?_⟩
  intro c hc y hcy
  obtain ⟨p,hp,a,ha,rfl⟩ := mem_prod_iff.mp hc
  obtain ⟨l,hl,b,hb,rfl⟩ := mem_prod_iff.mp hp
  by_cases hBinary : kpair.π₂ l = (0 : V)
  · refine ⟨⟨⟨l,b⟩ₖ,a⟩ₖ,?_,hcy,Or.inl rfl⟩
    exact godelOrderingNormalizedCodeDomain_code_iff.mpr ⟨hl,hb,ha,Or.inl hBinary⟩
  · have hNorm := godelOrderingUnaryCode_normalization hl ha hb hBinary hm
    have hy := (kpair_mem_godelOrderingEvaluation.mp hcy).2
    refine ⟨⟨⟨l,m⟩ₖ,a⟩ₖ,?_,?_,hNorm.2⟩
    · exact godelOrderingNormalizedCodeDomain_code_iff.mpr ⟨hl,hm.1,ha,Or.inr rfl⟩
    · exact hy.symm ▸ hNorm.1

/-- The normalized domain has exactly the original least representatives,
not merely enough representatives to give an isomorphic output order. -/
theorem isLeastFiberCode_godelOrderingNormalized_iff {R S m c y : V}
    (hR : IsWellOrderOn R S) (hm : IsLeastOf R S m) :
    IsLeastFiberCode
        (godelOrderingCodeOrder R S ∩
          (godelOrderingNormalizedCodeDomain S m ×ˢ godelOrderingNormalizedCodeDomain S m))
        (godelOrderingNormalizedCodeDomain S m)
        (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) c y ↔
      IsLeastFiberCode (godelOrderingCodeOrder R S)
        (godelOrderingCodeDomain S) (godelOrderingEvaluation S) c y :=
  isLeastFiberCode_restrict_iff_of_fiberDominatingSubset
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (godelOrderingNormalizedCodeDomain_fiberDominating hm)

theorem range_godelOrderingEvaluation_normalized {R S m : V} (hm : IsLeastOf R S m) :
    range (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) =
      range (godelOrderingEvaluation S) :=
  (godelOrderingNormalizedCodeDomain_fiberDominating hm).range_restrict
    (by rw [domain_godelOrderingEvaluation])

/-- The full least-code selector graph is unchanged by normalization. -/
theorem leastFiberCodeGraph_godelOrderingNormalized {R S m : V}
    (hR : IsWellOrderOn R S) (hm : IsLeastOf R S m) :
    leastFiberCodeGraph
        (godelOrderingCodeOrder R S ∩
          (godelOrderingNormalizedCodeDomain S m ×ˢ godelOrderingNormalizedCodeDomain S m))
        (godelOrderingNormalizedCodeDomain S m)
        (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) =
      leastFiberCodeGraph (godelOrderingCodeOrder R S)
        (godelOrderingCodeDomain S) (godelOrderingEvaluation S) :=
  leastFiberCodeGraph_restrict_of_fiberDominatingSubset
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (godelOrderingNormalizedCodeDomain_fiberDominating hm)
    (by rw [domain_godelOrderingEvaluation])

/-- In particular, the original primitive-round output order is literally
unchanged, with all binary/unary ties still resolved by the original codes. -/
theorem orderedImageOrder_godelOrderingNormalized {R S m : V}
    (hR : IsWellOrderOn R S) (hm : IsLeastOf R S m) :
    orderedImageOrder
        (godelOrderingCodeOrder R S ∩
          (godelOrderingNormalizedCodeDomain S m ×ˢ godelOrderingNormalizedCodeDomain S m))
        (godelOrderingNormalizedCodeDomain S m)
        (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) =
      orderedImageOrder (godelOrderingCodeOrder R S)
        (godelOrderingCodeDomain S) (godelOrderingEvaluation S) :=
  orderedImageOrder_restrict_of_fiberDominatingSubset
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (godelOrderingNormalizedCodeDomain_fiberDominating hm)
    (by rw [domain_godelOrderingEvaluation])


end LO.FirstOrder.SetTheory

