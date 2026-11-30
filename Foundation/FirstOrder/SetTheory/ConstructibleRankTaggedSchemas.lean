module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedTruth
public import Foundation.FirstOrder.SetTheory.ConstructiblePartialTruthSchemaSentence

@[expose] public section
namespace LO.FirstOrder.SetTheory
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
local notation "lift₄" => expandedPureSetFormula (Language.SingleSetRelation 4)

def rankTaggedSchemaUnary : Semisentence S₄ 3 :=
  let T := lift₄ (quoteNativeTuple.dfn 1)
  “ε x p. ∃ v, !T v x ∧ !rankTaggedTruth ε v p”

def rankTaggedSchemaBinary : Semisentence S₄ 4 :=
  let T := lift₄ (quoteNativeTuple.dfn 2)
  “ε x y p. ∃ v, !T v x y ∧ !rankTaggedTruth ε v p”

/-- Both schemas refer directly to the rank and the truth relation of
the same program, at the same free environment. Even a partial functional
relation suffices for the range assertion. -/
def constructibleRankTaggedSchemas : Sentence S₄ :=
  let C := lift₄ isConstructibleFormula
  let env := lift₄ nativeSchemaEnvironmentFormula
  let unary := lift₄ (nativeSchemaBodyFormula 1)
  let binary := lift₄ (nativeSchemaBodyFormula 2)
  let below := lift₄ rankTaggedBelow
  “∀ ε a, !rankTaggedRank ε a → !env ε → ∀ X, !C X →
    ((∀ p, !unary p → !below p a →
      ∃ Y, !C Y ∧ ∀ z, z ∈ Y ↔ (z ∈ X ∧ !rankTaggedSchemaUnary ε z p)) ∧
     (∀ p, !binary p → !below p a →
       (∀ x ∈ X, ∀ y z, !C y → !C z → !rankTaggedSchemaBinary ε x y p → !rankTaggedSchemaBinary ε x z p → y = z) →
       ∃ Y, !C Y ∧ ∀ y, y ∈ Y ↔ (!C y ∧ ∃ x ∈ X, !rankTaggedSchemaBinary ε x y p)))”

variable {M : Type*} [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙]

def NativeRankTaggedSchemas (P : (Fin 4 → M) → Prop) : Prop :=
  ∀ ε a : M, P ![1,ε,a,a] → ε ∈ range ε ^ (ω : M) → (∀ z ∈ range ε, IsConstructible z) →
    ∀ X : M, IsConstructible X →
      (∀ p : M, IsInternalSetFormula (ω : M) (1 : M) p → rank p ∈ a →
        ∃ Y : M, IsConstructible Y ∧ ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ![0,ε,quoteNativeTuple ![z],p]) ∧
      (∀ p : M, IsInternalSetFormula (ω : M) (2 : M) p → rank p ∈ a →
        (∀ x ∈ X, ∀ y z : M, IsConstructible y → IsConstructible z →
          P ![0,ε,quoteNativeTuple ![x,y],p] → P ![0,ε,quoteNativeTuple ![x,z],p] → y = z) →
        ∃ Y : M, IsConstructible Y ∧ ∀ y : M, y ∈ Y ↔ IsConstructible y ∧
          ∃ x ∈ X, P ![0,ε,quoteNativeTuple ![x,y],p])

theorem eval_constructibleRankTaggedSchemas [s : Structure S₄ M] [Structure.Eq S₄ M] [Structure.Mem S₄ M]
    (hr : s.lMap ι = standardStructure M) :
    Semiformula.Eval s ![] Empty.elim constructibleRankTaggedSchemas ↔
      NativeRankTaggedSchemas (s.rel (Language.singleSetRelationSymbol 4)) := by
  letI : Fact (s.lMap ι = standardStructure M) := ⟨hr⟩
  letI := rankTaggedTruth_defined s hr
  letI := rankTaggedRank_defined s hr
  let P := s.rel (Language.singleSetRelationSymbol 4)
  letI : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula :=
    ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  letI : ℒₛₑₜ-relation[M] (fun p a ↦ rank p ∈ a) via rankTaggedBelow :=
    ⟨fun e ↦ by simp [rankTaggedBelow]⟩
  letI : S₄-relation₃[M] (fun ε x p ↦ P ![0,ε,quoteNativeTuple ![x],p]) via rankTaggedSchemaUnary :=
    ⟨fun e ↦ by
      have h : (fun _ : Fin 1 ↦ e 1) = ![e 1] := Matrix.fun_eq_vec_one
      simp [rankTaggedSchemaUnary,P,h]⟩
  letI : S₄-relation₄[M] (fun ε x y p ↦ P ![0,ε,quoteNativeTuple ![x,y],p]) via rankTaggedSchemaBinary :=
    ⟨fun e ↦ by
      have h (v : M) : (fun i : Fin 2 ↦ Semiterm.val s (v :> e) Empty.elim (![ #2, #3 ] i)) = ![e 1,e 2] :=
        Matrix.fun_eq_vec_two
      simp [rankTaggedSchemaBinary,P,h]⟩
  simp [constructibleRankTaggedSchemas,NativeRankTaggedSchemas,P]

theorem NativeRankTaggedGood.schemas [s : Structure S₄ M] [Structure.Eq S₄ M] [Structure.Mem S₄ M]
    [M ⊧ₘ* (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory]
    (hr : s.lMap ι = standardStructure M) (hg : NativeRankTaggedGood (s.rel (Language.singleSetRelationSymbol 4))) :
    NativeRankTaggedSchemas (s.rel (Language.singleSetRelationSymbol 4)) := by
  let P := s.rel (Language.singleSetRelationSymbol 4)
  let T (ε v p : M) := P ![0,ε,v,p]
  letI : S₄-relation₃[M] T := (rankTaggedTruth_defined s hr).to_definable
  intro ε a ha hε hεL X hX
  obtain ⟨ho,hC⟩ := (hg ε).2 a ha
  have hR : S₄-relation[M] (T ε) :=
    Language.DefinableRel₃.comp (P := T) (.const ε) (.projection 0) (.projection 1)
  let D := cumulativeHierarchy a
  have hD : IsTransitive D := cumulativeHierarchy_isTransitive ho
  have hL := hC.constructibleFragmentLaws ho
  exact ⟨fun p hp hpRank ↦ expandedSetZF_fragment_separation hr (T ε) hR D hD hL hX hε hεL hp ((mem_cumulativeHierarchy_iff_rank_lt ho).mpr hpRank),
    fun p hp hpRank hu ↦ expandedSetZF_fragment_range hr (T ε) hR D hD hL hX hε hεL hp ((mem_cumulativeHierarchy_iff_rank_lt ho).mpr hpRank) hu⟩

/-- A coherent rank-tagged program proves both schemas through the rank
it actually names. No rank or environment is supplied by an external choice. -/
theorem expandedZF_proves_constructibleRankTaggedSchemas :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedGood ➝ constructibleRankTaggedSchemas := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,eval_constructibleRankTaggedGood s hr,eval_constructibleRankTaggedSchemas hr]
  exact NativeRankTaggedGood.schemas hr

end LO.FirstOrder.SetTheory
