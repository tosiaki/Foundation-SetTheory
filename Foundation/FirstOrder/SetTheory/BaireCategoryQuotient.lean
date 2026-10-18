module

public import Foundation.FirstOrder.SetTheory.BaireQuotientDensity
public import Foundation.FirstOrder.SetTheory.BaireCategoryQuotientComparison
public import Foundation.FirstOrder.SetTheory.BooleanIsomorphismCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The Baire-property quotient by meager sets is a complete Boolean
algebra with a countable order-dense basis and countable antichains. Its
canonical Borel presentation is isomorphic and complete as well.
The carrier is the actual internal set of equivalence classes, and the
onto projection sends each set to its class. The nonmeager-space premise
ensures that zero and one are distinct, as required by our Boolean-algebra
convention. In particular it applies to every nonempty second-countable
Baire space. Full choice is not assumed. -/
theorem exists_complete_baireCategoryQuotient {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T)
    (hCC : HasCountableChoice V) (hNotMeager : ¬ IsMeager T (Topology.space T)) :
    ∃ j m c, IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c ∧
      let S := bairePropertySets T
      let I := meagerSets T ∩ S
      let R := booleanIdealRelation I S j m c
      let Q := booleanQuotient I S j m c
      let Z := eqClass R S ∅
      let O := eqClass R S (Topology.space T)
      ∃ J M C π, IsCompleteBooleanAlgebraOn Q J M C Z O ∧
        IsBooleanHomomorphism π S Q j m c ∅ (Topology.space T) J M C Z O ∧
        range π = Q ∧ (∀ A ∈ S, π ‘ A = eqClass R S A) ∧
        booleanKernel π S Z = I ∧
        (∀ H, IsBooleanAntichainOn H Q M Z → H ≤# (ω : V)) ∧
        (∃ B, IsBasisFor T B ∧ B ≤# (ω : V) ∧
          nonzeroBasisQuotientClasses π B Z ≤# (ω : V) ∧
          IsDenseBooleanSubset (nonzeroBasisQuotientClasses π B Z) Q M C Z) ∧
        ∃ jb mb cb, IsSetBooleanAlgebraOn (borelSets T) (Topology.space T) jb mb cb ∧
          let Sb := borelSets T
          let Ib := meagerSets T ∩ Sb
          let Rb := booleanIdealRelation Ib Sb jb mb cb
          let Qb := booleanQuotient Ib Sb jb mb cb
          let Zb := eqClass Rb Sb ∅
          let Ob := eqClass Rb Sb (Topology.space T)
          ∃ Jb Mb Cb πb F, IsCompleteBooleanAlgebraOn Qb Jb Mb Cb Zb Ob ∧
            IsBooleanHomomorphism πb Sb Qb jb mb cb ∅ (Topology.space T) Jb Mb Cb Zb Ob ∧
            range πb = Qb ∧ (∀ A ∈ Sb, πb ‘ A = eqClass Rb Sb A) ∧
            booleanKernel πb Sb Zb = Ib ∧
            IsBooleanIsomorphism F Qb Q Jb Mb Cb Zb Ob J M C Z O ∧
            (∀ A ∈ Sb, F ‘ (πb ‘ A) = π ‘ A) := by
  have hIdeal := meagerSets_isIdealOn_of_space_not_meager hNotMeager
  have hSigmaIdeal := meagerSets_isSigmaCompleteIdealOn_of_space_not_meager hCC hNotMeager
  obtain ⟨j, m, c, hSets⟩ :=
    hT.bairePropertySets_isAlgebra.exists_setBooleanAlgebra hIdeal.space_nonempty
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hClass, hKer⟩ :=
    hSets.algebra.quotient_exists (hSets.restricted_ideal hIdeal)
  obtain ⟨hComplete, hCCC, B, hBasis, hCount, hECount, hDense⟩ :=
    hSets.baireQuotient_complete_of_secondCountable hT hSecond hCC hSigmaIdeal hQ hπ hOnto hKer
  obtain ⟨jb, mb, cb, hBorel, Jb, Mb, Cb, πb, F, hQb, hπb, hOntob, hClassb, hKerb, hF, hFactor⟩ :=
    hT.exists_borel_presentation_of_baireProperty_quotient hCC hNotMeager hSets hQ hπ hOnto hKer
  exact ⟨j, m, c, hSets, J, M, C, π, hComplete, hπ, hOnto, hClass, hKer,
    hCCC, ⟨B, hBasis, hCount, hECount, hDense⟩,
    jb, mb, cb, hBorel, Jb, Mb, Cb, πb, F, hF.complete_of_target hQb hComplete,
    hπb, hOntob, hClassb, hKerb, hF, hFactor⟩

end LO.FirstOrder.SetTheory
