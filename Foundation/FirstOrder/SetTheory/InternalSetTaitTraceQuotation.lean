module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitTraces
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The actual native graph of the supplied external trace, with its
quoted finite set of labels as the codomain. -/
noncomputable def quoteInternalSetTaitTrace (l : List V) : V :=
  quoteInternalAssignment (internalSetTaitTraceLabels l) (fun i : Fin l.length ↦ l.get i)

theorem quoteInternalSetTaitTrace_valid (l : List V) :
    IsInternalAssignment (internalSetTaitTraceLabels l) (l.length : V)
      (quoteInternalSetTaitTrace l) :=
  quoteInternalAssignment_valid _ (fun i ↦ mem_internalSetTaitTraceLabels.mpr (List.get_mem l i))

theorem quoteInternalSetTaitTrace_value (l : List V) (i : Fin l.length) :
    (quoteInternalSetTaitTrace l) ‘ ((i : ℕ) : V) = l.get i := by
  simpa only [quoteInternalSetTaitTrace, SetSyntaxQuotation.natCode] using
    quoteInternalAssignment_value (A := internalSetTaitTraceLabels l)
      (fun i : Fin l.length ↦ l.get i)
      (fun i ↦ mem_internalSetTaitTraceLabels.mpr (List.get_mem l i)) i

theorem quoteInternalSetTaitTrace_domain (l : List V) :
    domain (quoteInternalSetTaitTrace l) = (l.length : V) :=
  (quoteInternalSetTaitTrace_valid l).domain_eq

@[simp] theorem kpair_mem_quoteInternalSetTaitTrace_iff (l : List V) (i : Fin l.length) (Γ : V) :
    ⟨((i : ℕ) : V), Γ⟩ₖ ∈ quoteInternalSetTaitTrace l ↔ Γ = l.get i := by
  simpa only [quoteInternalSetTaitTrace, SetSyntaxQuotation.natCode] using
    pair_mem_quoteInternalAssignment_iff (A := internalSetTaitTraceLabels l)
      (fun i : Fin l.length ↦ l.get i)
      (fun i ↦ mem_internalSetTaitTraceLabels.mpr (List.get_mem l i)) i Γ

@[simp] theorem mem_range_quoteInternalSetTaitTrace {l : List V} {Γ : V} :
    Γ ∈ range (quoteInternalSetTaitTrace l) ↔ Γ ∈ l := by
  constructor
  · intro hΓ
    obtain ⟨x, hxΓ⟩ := mem_range_iff.mp hΓ
    have hx : x ∈ (l.length : V) :=
      (quoteInternalSetTaitTrace_domain l) ▸ mem_domain_of_kpair_mem hxΓ
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin l.length x).mp hx
    have he := (kpair_mem_quoteInternalSetTaitTrace_iff l i Γ).mp hxΓ
    exact he ▸ List.get_mem l i
  · intro hΓ
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hΓ
    exact mem_range_iff.mpr ⟨((i : ℕ) : V),
      (kpair_mem_quoteInternalSetTaitTrace_iff l i Γ).mpr hi.symm⟩

theorem quoteInternalSetTaitTrace_range (l : List V) :
    range (quoteInternalSetTaitTrace l) = internalSetTaitTraceLabels l := by
  ext Γ
  simp

/-- The native earlier-proof-label set is exactly the quoted external
prefix set. Repeated rows are harmless: proof prefixes are sets of labels. -/
theorem quoteInternalSetTaitTrace_prefix (l : List V) (i : Fin l.length) :
    internalSetProofPrefix (quoteInternalSetTaitTrace l) ((i : ℕ) : V) =
      internalSetTaitTraceLabels (l.take (i : ℕ)) := by
  ext Γ
  change Γ ∈ range ((quoteInternalSetTaitTrace l) ↾ ((i : ℕ) : V)) ↔ _
  rw [mem_internalSetTaitTraceLabels]
  constructor
  · intro hΓ
    obtain ⟨x, hxΓ⟩ := mem_range_iff.mp hΓ
    obtain ⟨hxD, hxi⟩ := kpair_mem_restrict_iff.mp hxΓ
    obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin (i : ℕ) x).mp hxi
    let j' : Fin l.length := ⟨j, Nat.lt_trans j.isLt i.isLt⟩
    have he := (kpair_mem_quoteInternalSetTaitTrace_iff l j' Γ).mp hxD
    apply List.mem_take_iff_getElem.mpr
    refine ⟨j, lt_min_iff.mpr ⟨j.isLt, j'.isLt⟩, ?_⟩
    simpa only [List.get_eq_getElem] using he.symm
  · intro hΓ
    obtain ⟨j, hj, hΓ⟩ := List.mem_take_iff_getElem.mp hΓ
    have hji := (lt_min_iff.mp hj).1
    have hjLen := (lt_min_iff.mp hj).2
    let j' : Fin l.length := ⟨j, hjLen⟩
    apply mem_range_iff.mpr
    refine ⟨(j : V), kpair_mem_restrict_iff.mpr ⟨?_, ?_⟩⟩
    · apply (kpair_mem_quoteInternalSetTaitTrace_iff l j' Γ).mpr
      simpa only [List.get_eq_getElem] using hΓ.symm
    · simpa only [SetSyntaxQuotation.natCode] using
        (SetSyntaxQuotation.natCode_mem_iff j (i : ℕ)).mpr hji

variable [V ⊧ₘ* 𝗭𝗙]

/-- Serialize an external trace into a genuine internally finite proof
graph. Standardness is used only for this explicitly supplied list. -/
theorem IsInternalSetTaitTrace.derivation {T : V} {l : List V} (hl : IsInternalSetTaitTrace T l) :
    IsInternalSetTaitDerivation T (quoteInternalSetTaitTrace l) := by
  refine ⟨(quoteInternalSetTaitTrace_valid l).isFunction, ?_, ?_⟩
  · rw [quoteInternalSetTaitTrace_domain]
    exact ofNat_mem_ω l.length
  · intro x hx
    rw [quoteInternalSetTaitTrace_domain] at hx
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin l.length x).mp hx
    rw [quoteInternalSetTaitTrace_prefix, quoteInternalSetTaitTrace_value]
    exact hl.step i i.isLt

theorem IsInternalSetTaitTrace.provable {T Γ : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l) (hΓ : Γ ∈ l) : InternalSetTaitProvable T Γ :=
  ⟨quoteInternalSetTaitTrace l, hl.derivation, mem_range_quoteInternalSetTaitTrace.mpr hΓ⟩

end LO.FirstOrder.SetTheory
