module

public import Foundation.FirstOrder.SetTheory.InternalSetNameMembership
public import Foundation.FirstOrder.SetTheory.InternalSetNameSubsets
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameUniqueness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Signed atomic and subset diagrams for the decoded values of two raw
HF presentations. These are actual native derivations at all native term
labels, not satisfaction assertions or external finite-code enumerations. -/
def InternalSetHFAtomicDiagram (T c d : V) : Prop :=
  ((internalSetHFDecode c ∈ internalSetHFDecode d →
      InternalSetNameRel T (1 : V) (internalSetHFName c) (internalSetHFName d)) ∧
    (internalSetHFDecode c ∉ internalSetHFDecode d →
      InternalSetNameNRel T (1 : V) (internalSetHFName c) (internalSetHFName d))) ∧
  ((internalSetHFDecode c ⊆ internalSetHFDecode d →
      InternalSetNameSubset T (internalSetHFName c) (internalSetHFName d)) ∧
    (¬ internalSetHFDecode c ⊆ internalSetHFDecode d →
      InternalSetNameNSubset T (internalSetHFName c) (internalSetHFName d))) ∧
  ((internalSetHFDecode c = internalSetHFDecode d →
      InternalSetNameRel T (0 : V) (internalSetHFName c) (internalSetHFName d)) ∧
    (internalSetHFDecode c ≠ internalSetHFDecode d →
      InternalSetNameNRel T (0 : V) (internalSetHFName c) (internalSetHFName d)))

instance InternalSetHFAtomicDiagram.definable :
    ℒₛₑₜ-relation₃[V] InternalSetHFAtomicDiagram := by
  unfold InternalSetHFAtomicDiagram
  definability

private abbrev MemCases (c d : V) : Prop :=
  (internalSetHFDecode c ∈ internalSetHFDecode d →
    InternalSetNameRel (internalSetZFAxioms : V) (1 : V) (internalSetHFName c) (internalSetHFName d)) ∧
  (internalSetHFDecode c ∉ internalSetHFDecode d →
    InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) (internalSetHFName c) (internalSetHFName d))

private abbrev SubsetCases (c d : V) : Prop :=
  (internalSetHFDecode c ⊆ internalSetHFDecode d →
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d)) ∧
  (¬ internalSetHFDecode c ⊆ internalSetHFDecode d →
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d))

private abbrev EqCases (c d : V) : Prop :=
  (internalSetHFDecode c = internalSetHFDecode d →
    InternalSetNameRel (internalSetZFAxioms : V) (0 : V) (internalSetHFName c) (internalSetHFName d)) ∧
  (internalSetHFDecode c ≠ internalSetHFDecode d →
    InternalSetNameNRel (internalSetZFAxioms : V) (0 : V) (internalSetHFName c) (internalSetHFName d))

private theorem membership_step (c d : V)
    (ih : ∀ e, rankPrecedes e d → InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c e) :
    MemCases c d := by
  by_cases hd : IsKPair d
  · obtain ⟨x,y,rfl⟩ := hd
    have hx := ih x (rank_lt_kpair_left x y)
    have hy := ih y (rank_lt_kpair_right x y)
    constructor
    · intro hMem
      have hCases : internalSetHFDecode c = internalSetHFDecode x ∨
          internalSetHFDecode c ∈ internalSetHFDecode y := by
        simpa only [internalSetHFDecode_kpair,mem_insert] using hMem
      rw [internalSetHFName_kpair]
      rcases hCases with hEq | hMem
      · exact internalSetZFNameRel_mem_insert_of_eq (internalSetHFName_formula c)
          (internalSetHFName_formula x) (internalSetHFName_formula y) (hx.2.2.1 hEq)
      · exact internalSetZFNameRel_mem_insert_of_mem (internalSetHFName_formula c)
          (internalSetHFName_formula x) (internalSetHFName_formula y) (hy.1.1 hMem)
    · intro hNMem
      have hNEq : internalSetHFDecode c ≠ internalSetHFDecode x := by
        intro hEq
        apply hNMem
        rw [internalSetHFDecode_kpair,hEq]
        exact mem_insert.mpr (.inl rfl)
      have hNMemTail : internalSetHFDecode c ∉ internalSetHFDecode y := by
        intro hMem
        apply hNMem
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inr hMem)
      rw [internalSetHFName_kpair]
      exact internalSetZFNameNRel_not_mem_insert (internalSetHFName_formula c)
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (hx.2.2.2 hNEq) (hy.1.2 hNMemTail)
  · constructor
    · intro hMem
      rw [internalSetHFDecode_of_not_pair hd] at hMem
      exact (not_mem_empty hMem).elim
    · intro _hNMem
      rw [internalSetHFName_of_not_pair hd]
      exact internalSetZFNameNRel_emptyName_right (internalSetHFName_formula c)

private theorem subset_step (c d : V)
    (ih : ∀ e, rankPrecedes e c → InternalSetHFAtomicDiagram (internalSetZFAxioms : V) e d) :
    SubsetCases c d := by
  by_cases hc : IsKPair c
  · obtain ⟨x,y,rfl⟩ := hc
    have hx := ih x (rank_lt_kpair_left x y)
    have hy := ih y (rank_lt_kpair_right x y)
    constructor
    · intro hSub
      have hHead : internalSetHFDecode x ∈ internalSetHFDecode d := by
        apply hSub
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inl rfl)
      have hTail : internalSetHFDecode y ⊆ internalSetHFDecode d := by
        intro z hz
        apply hSub
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inr hz)
      rw [internalSetHFName_kpair]
      exact internalSetZFNameSubset_insertName (internalSetHFName_formula x)
        (internalSetHFName_formula y) (internalSetHFName_formula d)
        (hx.1.1 hHead) (hy.2.1.1 hTail)
    · intro hNSub
      rw [internalSetHFName_kpair]
      by_cases hHead : internalSetHFDecode x ∈ internalSetHFDecode d
      · have hNTail : ¬ internalSetHFDecode y ⊆ internalSetHFDecode d := by
          intro hTail
          apply hNSub
          intro z hz
          rw [internalSetHFDecode_kpair,mem_insert] at hz
          rcases hz with rfl | hz
          · exact hHead
          · exact hTail z hz
        exact internalSetZFNameNSubset_insert_tail (internalSetHFName_formula x)
          (internalSetHFName_formula y) (internalSetHFName_formula d) (hy.2.1.2 hNTail)
      · exact internalSetZFNameNSubset_insert_head (internalSetHFName_formula x)
          (internalSetHFName_formula y) (internalSetHFName_formula d) (hx.1.2 hHead)
  · constructor
    · intro _hSub
      rw [internalSetHFName_of_not_pair hc]
      exact internalSetZFNameSubset_emptyName_left (internalSetHFName_formula d)
    · intro hNSub
      apply False.elim
      apply hNSub
      rw [internalSetHFDecode_of_not_pair hc]
      exact empty_subset _

private theorem equality_from_subsets (c d : V)
    (hCD : SubsetCases c d) (hDC : SubsetCases d c) : EqCases c d := by
  constructor
  · intro hEq
    have hSub : internalSetHFDecode c ⊆ internalSetHFDecode d := hEq ▸ subset_refl _
    have hRev : internalSetHFDecode d ⊆ internalSetHFDecode c := hEq ▸ subset_refl _
    exact internalSetZFNameRel_eq_of_subsets (internalSetHFName_formula c)
      (internalSetHFName_formula d) (hCD.1 hSub) (hDC.1 hRev)
  · intro hNEq
    by_cases hSub : internalSetHFDecode c ⊆ internalSetHFDecode d
    · have hNRev : ¬ internalSetHFDecode d ⊆ internalSetHFDecode c :=
        fun hRev ↦ hNEq (subset_antisymm hSub hRev)
      exact (internalSetZFNameNRel_ne_of_not_subset (internalSetHFName_formula d)
        (internalSetHFName_formula c) (hDC.2 hNRev)).eq_symm
        (internalSetHFName_formula d) (internalSetHFName_formula c)
        (quoteSetSentence_mem_internalSetZFAxioms
          (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    · exact internalSetZFNameNRel_ne_of_not_subset (internalSetHFName_formula c)
        (internalSetHFName_formula d) (hCD.2 hSub)

/-- Simultaneous native signed HF atomic proof production. The outer
and inner rank inductions retain both orientations, so each recursive
call lowers one raw-code coordinate without assuming external finiteness. -/
theorem internalSetZF_hfAtomicDiagram (c d : V) :
    InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d := by
  have hAll : ∀ c : V, True → ∀ d,
      InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
        InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ d, InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
        InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c) (by definability)
    intro c _ ihC
    have hInner : ∀ d : V, True →
        InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
          InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c := by
      apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
        rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
        (fun d ↦ InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
          InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c) (by definability)
      intro d _ ihD
      have hLeft (e : V) (he : rankPrecedes e c) := ihC e trivial he d
      have hRight (e : V) (he : rankPrecedes e d) := ihD e trivial he
      have hMCD := membership_step c d (fun e he ↦ (hRight e he).1)
      have hMDC := membership_step d c (fun e he ↦ (hLeft e he).2)
      have hSCD := subset_step c d (fun e he ↦ (hLeft e he).1)
      have hSDC := subset_step d c (fun e he ↦ (hRight e he).2)
      exact ⟨⟨hMCD,hSCD,equality_from_subsets c d hSCD hSDC⟩,
        ⟨hMDC,hSDC,equality_from_subsets d c hSDC hSCD⟩⟩
    exact fun d ↦ hInner d trivial
  exact (hAll c trivial d).1

theorem internalSetZFNameRel_hfName_mem {c d : V}
    (h : internalSetHFDecode c ∈ internalSetHFDecode d) :
    InternalSetNameRel (internalSetZFAxioms : V) (1 : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).1.1 h

theorem internalSetZFNameNRel_hfName_not_mem {c d : V}
    (h : internalSetHFDecode c ∉ internalSetHFDecode d) :
    InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).1.2 h

theorem internalSetZFNameSubset_hfName_subset {c d : V}
    (h : internalSetHFDecode c ⊆ internalSetHFDecode d) :
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.1.1 h

theorem internalSetZFNameNSubset_hfName_not_subset {c d : V}
    (h : ¬ internalSetHFDecode c ⊆ internalSetHFDecode d) :
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.1.2 h

theorem internalSetZFNameRel_hfName_eq {c d : V}
    (h : internalSetHFDecode c = internalSetHFDecode d) :
    InternalSetNameRel (internalSetZFAxioms : V) (0 : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.2.1 h

theorem internalSetZFNameNRel_hfName_ne {c d : V}
    (h : internalSetHFDecode c ≠ internalSetHFDecode d) :
    InternalSetNameNRel (internalSetZFAxioms : V) (0 : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.2.2 h

/-- Every native extension of ZF inherits the same six signed diagrams. -/
theorem internalSetHFAtomicDiagram_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c d : V) : InternalSetHFAtomicDiagram T c d := by
  have h := internalSetZF_hfAtomicDiagram c d
  exact ⟨⟨fun hm ↦ (h.1.1 hm).mono hT,fun hn ↦ (h.1.2 hn).mono hT⟩,
    ⟨fun hs ↦ (h.2.1.1 hs).mono hT,fun hn ↦ (h.2.1.2 hn).mono hT⟩,
    ⟨fun he ↦ (h.2.2.1 he).mono hT,fun hn ↦ (h.2.2.2 hn).mono hT⟩⟩

end LO.FirstOrder.SetTheory
