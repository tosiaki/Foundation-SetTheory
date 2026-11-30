module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruthRelativized

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Fixed coding of the six inputs to an optional proof-environment invariant.
Packing avoids any requirement on the internal sizes of the two assignments. -/
noncomputable def rowComparisonInput (Γ n b f ε v : V) : V := ⟨Γ,⟨n,⟨b,⟨f,⟨ε,v⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ

local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple

/-- Native disquotation with arbitrary substitutions. The same rank marker
bounds the whole syntax tree; its name and the input formula's name are
derivations in the current sequent. No proof of a global truth predicate
is included in the hypotheses. -/
def ConstructibleRowComparison (Adm : V → Prop) (G D a ca n q : V) : Prop :=
  ∀ Γ b f ε v A p c : V,
    b ∈ internalSetTerms (ω : V) 0 ^ n → f ∈ internalSetTerms (ω : V) 0 ^ D →
    Term ε → Term v → Term A → Term p →
    Adm (rowComparisonInput Γ n b f ε v) →
    RowHFNameIn Γ A ca → internalSetHFDecode c = q → RowHFNameIn Γ p c → rank q ∈ a →
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetSubst ω 0 b f (internalSetRelativize G q))

theorem constructibleRowComparison_definable (Adm : V → Prop) (hAdm : ℒₛₑₜ-predicate[V] Adm) (G D a ca : V) :
    ℒₛₑₜ-relation[V] (ConstructibleRowComparison Adm G D a ca) := by
  letI := hAdm
  letI : ℒₛₑₜ-relation₄[V] InternalSetSignedEquivalenceIn := InternalSetSignedEquivalenceIn.defined.to_definable
  unfold ConstructibleRowComparison rowComparisonInput RowHFNameIn
  iterate 8 apply Language.Definable.all
  iterate 11
    apply Language.Definable.imp
    · definability
  exact Language.DefinableRel₄.comp (P := InternalSetSignedEquivalenceIn)
    (.const (internalSetZFAxioms : V)) (.projection 7)
    (Language.DefinableFunction₄.comp (F := constructibleRowTruth) (.const a) (.projection 4) (.projection 3) (.projection 1))
    (Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const (0 : V))
      (.projection 6) (.projection 5) (Language.DefinableFunction₂.comp (F := internalSetRelativize) (.const G) (.projection 9)))

/-- Preservation required to open HF names. This is a property of the
proof environment, not a coherence condition for the truth row. -/
def RowComparisonAdmitsFresh (Adm : V → Prop) : Prop :=
  ∀ (Γ n b f ε v c : V), Adm (rowComparisonInput Γ n b f ε v) →
    Adm (rowComparisonInput (rowHFGuard c Γ) n (sm b) (sm f) (sf ε) (sf v))

namespace ConstructibleRowComparison
open SetSatisfactionNode

private theorem constantCase (verum : Bool) (Adm : V → Prop) {G D a ca : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) (n : V) :
    ConstructibleRowComparison Adm G D a ca n (if verum then internalSetVerum else internalSetFalsum) := by
  intro Γ b f ε v A p c _ _ hε hv hA hp _ hNA hc hNP hr
  rw [← hc] at hr
  cases verum
  · have H := rowTruth_falsum_named ha hca hε hA hv hp hNA hNP hr hc
    change EqIn Γ _ (internalSetSubst (ω : V) 0 b f (internalSetRelativize G internalSetFalsum))
    rw [internalSetRelativize_falsum,internalSetSubst,internalSetSubstAt_falsum zero_mem_ω]
    exact H
  · have H := rowTruth_verum_named ha hca hε hA hv hp hNA hNP hr hc
    change EqIn Γ _ (internalSetSubst (ω : V) 0 b f (internalSetRelativize G internalSetVerum))
    rw [internalSetRelativize_verum,internalSetSubst,internalSetSubstAt_verum zero_mem_ω]
    exact H

private theorem binaryCase (disjunction : Bool) {Adm : V → Prop} (fresh : RowComparisonAdmitsFresh Adm)
    {G D a ca n x y : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hx : IsInternalSetFormula D n x) (hy : IsInternalSetFormula D n y)
    (ihx : ConstructibleRowComparison Adm G D a ca n x) (ihy : ConstructibleRowComparison Adm G D a ca n y) :
    ConstructibleRowComparison Adm G D a ca n ((if disjunction then internalSetOr else internalSetAnd) x y) := by
  intro Γ b f ε v A p c hb hf hε hv hA hp hAdm hNA hc hNP hr
  have hrx : rank x ∈ a := (IsOrdinal.nat ha).transitive _ hr _ (by cases disjunction; exact rank_lt_internalSetAnd_left x y; exact rank_lt_internalSetOr_left x y)
  have hry : rank y ∈ a := (IsOrdinal.nat ha).transitive _ hr _ (by cases disjunction; exact rank_lt_internalSetAnd_right x y; exact rank_lt_internalSetOr_right x y)
  obtain ⟨ct,_,hct⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr (IsOrdinal.ω.transitive a ha _ hrx))
  obtain ⟨cu,_,hcu⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr (IsOrdinal.ω.transitive a ha _ hry))
  rw [← hc] at hr ⊢
  apply rowTruth_binary_relativized disjunction ha hca hε hA hv hp hNA hNP hr hc hx hy hct hcu hG hb hf
  dsimp only
  intro hName ht hu
  have hAdm' := fresh _ _ _ _ _ _ cu (fresh _ _ _ _ _ _ ct hAdm)
  have hb' := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hb)
  have hf' := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hf)
  have hZ : Term (internalSetFvar (0 : V)) := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  exact ⟨ihx _ _ _ _ _ _ _ ct hb' hf' hε.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift hA.termFreeShift.termFreeShift hZ.termFreeShift hAdm' hName hct ht hrx,
    ihy _ _ _ _ _ _ _ cu hb' hf' hε.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift hA.termFreeShift.termFreeShift hZ hAdm' hName hcu hu hry⟩

/-- Only the atomic and truly quantified cases remain as callbacks. The
Boolean cases, including the opening and discharge of fresh child names,
are proved here and are not assumptions. Induction is internal, so it
covers nonstandard finite input syntax as well as standard quotations. -/
theorem of_atoms_and_binders {Adm : V → Prop} (hAdm : ℒₛₑₜ-predicate[V] Adm) (fresh : RowComparisonAdmitsFresh Adm)
    {G D a ca : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (atoms : ∀ (negative : Bool) n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm D n t → IsInternalSetTerm D n u →
      ConstructibleRowComparison Adm G D a ca n ((if negative then internalSetNRel else internalSetRel) r t u))
    (binders : ∀ (existential : Bool) n q, n ∈ (ω : V) → IsInternalSetFormula D (succ n) q →
      ConstructibleRowComparison Adm G D a ca (succ n) q →
      ConstructibleRowComparison Adm G D a ca n ((if existential then internalSetExs else internalSetAll) q))
    {n q : V} (hq : IsInternalSetFormula D n q) : ConstructibleRowComparison Adm G D a ca n q :=
  IsInternalSetFormula.induction _ (constructibleRowComparison_definable Adm hAdm G D a ca)
    (atoms false) (atoms true) (fun n _ ↦ constantCase true Adm ha hca n) (fun n _ ↦ constantCase false Adm ha hca n)
    (fun _ _ _ ↦ binaryCase false fresh ha hca hG) (fun _ _ _ ↦ binaryCase true fresh ha hca hG)
    (binders false) (binders true) hq

end ConstructibleRowComparison
end LO.FirstOrder.SetTheory
