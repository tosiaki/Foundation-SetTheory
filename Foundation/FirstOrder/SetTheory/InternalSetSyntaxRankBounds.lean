module

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction
public import Foundation.FirstOrder.SetTheory.RankStageClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native omega is a nonzero limit ordinal. No external standardness of
its elements is used. -/
theorem isLimitOrdinal_omega : IsLimitOrdinal (ω : V) := by
  refine ⟨IsOrdinal.ω, ?_, ?_⟩
  · intro h
    have he := empty_mem_ω (V := V)
    rw [h] at he
    exact not_mem_empty (by simpa only [zero_def] using he)
  · rintro ⟨β, h⟩
    have hβ : β ∈ (ω : V) := by
      rw [h]
      exact mem_succ_self β
    have hs := ω_succ_closed hβ
    rw [← h] at hs
    exact mem_irrefl (ω : V) hs

variable [V ⊧ₘ* 𝗭𝗙]

/-- Kuratowski pairing stays in every nonzero limit hierarchy stage. -/
theorem IsLimitOrdinal.kpair_mem_cumulativeHierarchy {κ x y : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ)
    (hy : y ∈ cumulativeHierarchy κ) : ⟨x,y⟩ₖ ∈ cumulativeHierarchy κ := by
  have hSingleton : ({x} : V) ∈ cumulativeHierarchy κ :=
    hκ.doubleton_mem_cumulativeHierarchy hx hx
  simpa only [kpair, pair_eq_doubleton] using
    hκ.doubleton_mem_cumulativeHierarchy hSingleton
      (hκ.doubleton_mem_cumulativeHierarchy hx hy)

theorem omega_subset_cumulativeHierarchy_omega :
    (ω : V) ⊆ cumulativeHierarchy (ω : V) :=
  ordinal_subset_cumulativeHierarchy IsOrdinal.ω

theorem mem_cumulativeHierarchy_omega_of_mem_omega {i : V} (hi : i ∈ (ω : V)) :
    i ∈ cumulativeHierarchy (ω : V) := omega_subset_cumulativeHierarchy_omega i hi

private theorem syntaxTag_mem_cumulativeHierarchy_omega (k : ℕ) :
    (k : V) ∈ cumulativeHierarchy (ω : V) :=
  mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k)

private theorem syntaxEmpty_mem_cumulativeHierarchy_omega :
    (∅ : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- The following constructor bounds require only hereditarily finite
payloads, not native grammar or externally standard variable indices. -/
theorem internalSetBvar_mem_cumulativeHierarchy_omega {i : V}
    (hi : i ∈ cumulativeHierarchy (ω : V)) :
    internalSetBvar i ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 0) hi

theorem internalSetFvar_mem_cumulativeHierarchy_omega {i : V}
    (hi : i ∈ cumulativeHierarchy (ω : V)) :
    internalSetFvar i ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 1) hi

theorem internalSetRel_mem_cumulativeHierarchy_omega {r t u : V}
    (hr : r ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V))
    (hu : u ∈ cumulativeHierarchy (ω : V)) :
    internalSetRel r t u ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 0)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (syntaxTag_mem_cumulativeHierarchy_omega 2)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hr
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ht
          (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hu
            syntaxEmpty_mem_cumulativeHierarchy_omega))))

theorem internalSetNRel_mem_cumulativeHierarchy_omega {r t u : V}
    (hr : r ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V))
    (hu : u ∈ cumulativeHierarchy (ω : V)) :
    internalSetNRel r t u ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 1)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (syntaxTag_mem_cumulativeHierarchy_omega 2)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hr
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ht
          (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hu
            syntaxEmpty_mem_cumulativeHierarchy_omega))))

theorem internalSetVerum_mem_cumulativeHierarchy_omega :
    (internalSetVerum : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 2) syntaxEmpty_mem_cumulativeHierarchy_omega

theorem internalSetFalsum_mem_cumulativeHierarchy_omega :
    (internalSetFalsum : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 3) syntaxEmpty_mem_cumulativeHierarchy_omega

theorem internalSetAnd_mem_cumulativeHierarchy_omega {p q : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hq : q ∈ cumulativeHierarchy (ω : V)) :
    internalSetAnd p q ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 4)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp hq)

theorem internalSetOr_mem_cumulativeHierarchy_omega {p q : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hq : q ∈ cumulativeHierarchy (ω : V)) :
    internalSetOr p q ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 5)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp hq)

theorem internalSetAll_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetAll p ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 6) hp

theorem internalSetExs_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetExs p ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 7) hp

/-- Every native term with hereditarily finite free names has finite
native rank. Its bound context and indices may be internally nonstandard. -/
theorem IsInternalSetTerm.mem_cumulativeHierarchy_omega_of_free_codes {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    t ∈ cumulativeHierarchy (ω : V) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n ht.1 i hi))
  · exact internalSetFvar_mem_cumulativeHierarchy_omega (hX x hx)

theorem IsInternalSetTerm.mem_cumulativeHierarchy_omega_of_free_subset {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : X ⊆ (ω : V)) :
    t ∈ cumulativeHierarchy (ω : V) :=
  ht.mem_cumulativeHierarchy_omega_of_free_codes
    (subset_trans hX omega_subset_cumulativeHierarchy_omega)

theorem IsInternalSetTerm.mem_cumulativeHierarchy_omega {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) : t ∈ cumulativeHierarchy (ω : V) :=
  ht.mem_cumulativeHierarchy_omega_of_free_codes omega_subset_cumulativeHierarchy_omega

/-- Genuine native grammar induction puts every formula with
hereditarily finite free-name codes in Vω. No external syntax decoding or
external well-foundedness of the model is assumed. -/
theorem IsInternalSetFormula.mem_cumulativeHierarchy_omega_of_free_codes {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    p ∈ cumulativeHierarchy (ω : V) := by
  refine IsInternalSetFormula.induction
    (fun _ p ↦ p ∈ cumulativeHierarchy (ω : V)) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _hn hr ht hu
    have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr
    exact internalSetRel_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega hrω)
      (ht.mem_cumulativeHierarchy_omega_of_free_codes hX)
      (hu.mem_cumulativeHierarchy_omega_of_free_codes hX)
  · intro n r t u _hn hr ht hu
    have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr
    exact internalSetNRel_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega hrω)
      (ht.mem_cumulativeHierarchy_omega_of_free_codes hX)
      (hu.mem_cumulativeHierarchy_omega_of_free_codes hX)
  · intro _n _hn
    exact internalSetVerum_mem_cumulativeHierarchy_omega
  · intro _n _hn
    exact internalSetFalsum_mem_cumulativeHierarchy_omega
  · intro _n _p _q _hp _hq ihp ihq
    exact internalSetAnd_mem_cumulativeHierarchy_omega ihp ihq
  · intro _n _p _q _hp _hq ihp ihq
    exact internalSetOr_mem_cumulativeHierarchy_omega ihp ihq
  · intro _n _p _hn _hp ih
    exact internalSetAll_mem_cumulativeHierarchy_omega ih
  · intro _n _p _hn _hp ih
    exact internalSetExs_mem_cumulativeHierarchy_omega ih

theorem IsInternalSetFormula.mem_cumulativeHierarchy_omega_of_free_subset {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ (ω : V)) :
    p ∈ cumulativeHierarchy (ω : V) :=
  hp.mem_cumulativeHierarchy_omega_of_free_codes
    (subset_trans hX omega_subset_cumulativeHierarchy_omega)

theorem IsInternalSetFormula.mem_cumulativeHierarchy_omega {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) : p ∈ cumulativeHierarchy (ω : V) :=
  hp.mem_cumulativeHierarchy_omega_of_free_codes omega_subset_cumulativeHierarchy_omega

theorem IsInternalSetSentence.mem_cumulativeHierarchy_omega {p : V}
    (hp : IsInternalSetSentence p) : p ∈ cumulativeHierarchy (ω : V) :=
  IsInternalSetFormula.mem_cumulativeHierarchy_omega_of_free_codes hp (empty_subset _)

end LO.FirstOrder.SetTheory
