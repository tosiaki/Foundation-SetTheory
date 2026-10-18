module

public import Foundation.FirstOrder.SetTheory.BaireProperty
public import Foundation.FirstOrder.SetTheory.SetAlgebraBooleanQuotients
public import Foundation.FirstOrder.SetTheory.BooleanHomomorphicImageIsomorphism

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Properness of the meager ideal requires only that the whole carrier is
not meager, not the stronger Baire-space property. -/
theorem meagerSets_isIdealOn_of_space_not_meager {T : V}
    (hNot : ¬ IsMeager T (Topology.space T)) : IsIdealOn (meagerSets T) (Topology.space T) := by
  constructor
  · intro A hA
    exact (mem_meagerSets.mp hA).1
  · exact mem_meagerSets.mpr (IsMeager.empty T)
  · intro hSpace
    exact hNot (mem_meagerSets.mp hSpace)
  · intro A hA B hB
    exact mem_meagerSets.mpr ((mem_meagerSets.mp hA).union (mem_meagerSets.mp hB))
  · intro A hA B hBA
    exact mem_meagerSets.mpr ((mem_meagerSets.mp hA).of_subset hBA)

/-- The raw proper meager ideal is sigma-complete under explicit countable
choice. No Baire-space assumption is needed. -/
theorem meagerSets_isSigmaCompleteIdealOn_of_space_not_meager (hCC : HasCountableChoice V)
    {T : V} (hNot : ¬ IsMeager T (Topology.space T)) :
    IsSigmaCompleteIdealOn (meagerSets T) (Topology.space T) :=
  ⟨meagerSets_isIdealOn_of_space_not_meager hNot,
    fun _ hH hCount ↦ meagerSets_sUnion_mem hCC hH hCount⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A Boolean homomorphism restricts to a smaller literal set algebra even
when its source operation graphs are separately calibrated, rather than
literal restrictions of the ambient graphs. -/
theorem IsSetBooleanAlgebraOn.restrict_hom_to_set_algebra
    {S D X j m c jd md cd Q J M C Z O π : V}
    (hS : IsSetBooleanAlgebraOn S X j m c) (hD : IsSetBooleanAlgebraOn D X jd md cd)
    (hSub : D ⊆ S)
    (hπ : IsBooleanHomomorphism π S Q j m c ∅ X J M C Z O) :
    IsBooleanHomomorphism (π ↾ D) D Q jd md cd ∅ X J M C Z O := by
  have hR : π ↾ D ∈ Q ^ D := restrict_mem_function_of_mapsTo hπ.mem_function hSub
    (fun A hA ↦ hπ.value_mem (hSub A hA))
  have hVal (A : V) (hA : A ∈ D) : (π ↾ D) ‘ A = π ‘ A :=
    restrict_value_eq_on_domain hπ.mem_function hR hA
  refine ⟨hR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hVal ∅ hD.sets.empty_mem]
    exact hπ.map_zero
  · rw [hVal X hD.sets.space_mem]
    exact hπ.map_one
  · intro A hA B hB
    rw [hVal _ (hD.algebra.join_mem hA hB), hVal A hA, hVal B hB,
      hD.join_eq A hA B hB, ← hS.join_eq A (hSub A hA) B (hSub B hB)]
    exact hπ.map_join (hSub A hA) (hSub B hB)
  · intro A hA B hB
    rw [hVal _ (hD.algebra.meet_mem hA hB), hVal A hA, hVal B hB,
      hD.meet_eq A hA B hB, ← hS.meet_eq A (hSub A hA) B (hSub B hB)]
    exact hπ.map_meet (hSub A hA) (hSub B hB)
  · intro A hA
    rw [hVal _ (hD.algebra.compl_mem hA), hVal A hA,
      hD.compl_eq A hA, ← hS.compl_eq A (hSub A hA)]
    exact hπ.map_compl (hSub A hA)

/-- Any onto presentations of the Borel and Baire-property algebras modulo
their restricted meager ideals are isomorphic. Restrict the Baire-property
map to the common Borel source; its onto-ness follows from open representatives.
Literal symmetric differences identify the two fibers, so the target graph
requires no representative-choice function or stronger choice principle. -/
theorem IsTopologicalSpace.borel_baireProperty_quotient_comparison
    {T j m c jb mb cb QBP QBorel J M C Z O Jb Mb Cb Zb Ob πBP πBorel : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBP : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hBorel : IsSetBooleanAlgebraOn (borelSets T) (Topology.space T) jb mb cb)
    (hQBP : IsBooleanAlgebraOn QBP J M C Z O)
    (hQBorel : IsBooleanAlgebraOn QBorel Jb Mb Cb Zb Ob)
    (hπBP : IsBooleanHomomorphism πBP (bairePropertySets T) QBP j m c ∅ (Topology.space T) J M C Z O)
    (hπBorel : IsBooleanHomomorphism πBorel (borelSets T) QBorel jb mb cb ∅ (Topology.space T) Jb Mb Cb Zb Ob)
    (hOntoBP : range πBP = QBP) (hOntoBorel : range πBorel = QBorel)
    (hKerBP : booleanKernel πBP (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T)
    (hKerBorel : booleanKernel πBorel (borelSets T) Zb = meagerSets T ∩ borelSets T) :
    ∃ F, IsBooleanIsomorphism F QBorel QBP Jb Mb Cb Zb Ob J M C Z O ∧
      ∀ A ∈ borelSets T, F ‘ (πBorel ‘ A) = πBP ‘ A := by
  have hSub := hT.borelSets_subset_bairePropertySets hCC
  have hRestricted := hBP.restrict_hom_to_set_algebra hBorel hSub hπBP
  have hRestrVal (A : V) (hA : A ∈ borelSets T) : (πBP ↾ (borelSets T)) ‘ A = πBP ‘ A :=
    restrict_value_eq_on_domain hπBP.mem_function hRestricted.mem_function hA
  have hRestrOnto : range (πBP ↾ (borelSets T)) = QBP := by
    apply subset_antisymm (range_subset_of_mem_function hRestricted.mem_function)
    intro q hq
    obtain ⟨A, hA, hAq⟩ := function_range_preimage hπBP.mem_function (hOntoBP.symm ▸ hq)
    obtain ⟨U, hU, hDiff⟩ := (mem_bairePropertySets.mp hA).2
    have hUBorel := hT.open_mem_borelSets hU
    have hEq : πBP ‘ A = πBP ‘ U :=
      (hBP.quotient_eq_iff_symmDiff_mem hQBP hπBP hKerBP hA (hSub U hUBorel)).mpr
        (mem_meagerSets.mpr hDiff)
    have hValue : (πBP ↾ (borelSets T)) ‘ U = q :=
      (hRestrVal U hUBorel).trans (hEq.symm.trans hAq)
    exact hValue ▸ value_mem_range hRestricted.mem_function hUBorel
  have hFibers : ∀ A ∈ borelSets T, ∀ B ∈ borelSets T,
      πBorel ‘ A = πBorel ‘ B ↔ (πBP ↾ (borelSets T)) ‘ A = (πBP ↾ (borelSets T)) ‘ B := by
    intro A hA B hB
    rw [hRestrVal A hA, hRestrVal B hB]
    exact (hBorel.quotient_eq_iff_symmDiff_mem hQBorel hπBorel hKerBorel hA hB).trans
      (hBP.quotient_eq_iff_symmDiff_mem hQBP hπBP hKerBP (hSub A hA) (hSub B hB)).symm
  obtain ⟨F, hF, hFactor⟩ := exists_booleanIsomorphism_of_same_fibers
    hBorel.algebra hQBorel hQBP hπBorel hRestricted hOntoBorel hRestrOnto hFibers
  exact ⟨F, hF, fun A hA ↦ (hFactor A hA).trans (hRestrVal A hA)⟩

/-- Present a supplied Baire-property quotient by the canonical Borel
quotient of the same meager ideal. The existing BP quotient data is retained;
only the Borel source algebra, canonical quotient, and comparison map are
constructed. Properness is supplied by the weaker whole-space nonmeagerness. -/
theorem IsTopologicalSpace.exists_borel_presentation_of_baireProperty_quotient
    {T j m c QBP J M C Z O πBP : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hNot : ¬ IsMeager T (Topology.space T))
    (hBP : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hQBP : IsBooleanAlgebraOn QBP J M C Z O)
    (hπBP : IsBooleanHomomorphism πBP (bairePropertySets T) QBP j m c ∅ (Topology.space T) J M C Z O)
    (hOntoBP : range πBP = QBP)
    (hKerBP : booleanKernel πBP (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T) :
    ∃ jb mb cb, IsSetBooleanAlgebraOn (borelSets T) (Topology.space T) jb mb cb ∧
      let Rb := booleanIdealRelation (meagerSets T ∩ borelSets T) (borelSets T) jb mb cb
      let Qb := booleanQuotient (meagerSets T ∩ borelSets T) (borelSets T) jb mb cb
      ∃ Jb Mb Cb πb F,
        IsBooleanAlgebraOn Qb Jb Mb Cb (eqClass Rb (borelSets T) ∅) (eqClass Rb (borelSets T) (Topology.space T)) ∧
        IsBooleanHomomorphism πb (borelSets T) Qb jb mb cb ∅ (Topology.space T)
          Jb Mb Cb (eqClass Rb (borelSets T) ∅) (eqClass Rb (borelSets T) (Topology.space T)) ∧
        range πb = Qb ∧ (∀ A ∈ borelSets T, πb ‘ A = eqClass Rb (borelSets T) A) ∧
        booleanKernel πb (borelSets T) (eqClass Rb (borelSets T) ∅) = meagerSets T ∩ borelSets T ∧
        IsBooleanIsomorphism F Qb QBP Jb Mb Cb (eqClass Rb (borelSets T) ∅)
          (eqClass Rb (borelSets T) (Topology.space T)) J M C Z O ∧
        (∀ A ∈ borelSets T, F ‘ (πb ‘ A) = πBP ‘ A) := by
  have hX : IsNonempty (Topology.space T) := ne_empty_iff_isNonempty.mp
    (fun hEmpty ↦ hBP.algebra.zero_ne_one hEmpty.symm)
  obtain ⟨jb, mb, cb, hBorel⟩ := (borelSets_isSigmaAlgebra T).1.exists_setBooleanAlgebra hX
  have hIdeal := hBorel.restricted_ideal (meagerSets_isIdealOn_of_space_not_meager hNot)
  obtain ⟨Jb, Mb, Cb, πb, hQb, hπb, hOntob, hValb, hKerb⟩ := hBorel.algebra.quotient_exists hIdeal
  obtain ⟨F, hF, hFactor⟩ := hT.borel_baireProperty_quotient_comparison hCC hBP hBorel
    hQBP hQb hπBP hπb hOntoBP hOntob hKerBP hKerb
  exact ⟨jb, mb, cb, hBorel, Jb, Mb, Cb, πb, F, hQb, hπb, hOntob, hValb, hKerb, hF, hFactor⟩

end LO.FirstOrder.SetTheory
