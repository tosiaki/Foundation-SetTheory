module

public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Name a local support inside an extensible outer container.
Arguments are output, packed input, outer container. -/
def boundedSetSyntaxProductionLocal (φ : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (φ.subst ![#1,#2,#0])

theorem boundedSetSyntaxProductionLocal_membershipBounded
    {φ : Semisentence ℒₛₑₜ 3} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedSetSyntaxProductionLocal φ) :=
  .bex #2 (hφ.subst _)

/-- Literal composition; the actual intermediate is in the common
container. No full depth table or semantic predicate selects syntax. -/
def boundedSetSyntaxProductionComp (φ ψ : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (ψ.subst ![#0,#2,#3] ⋏ φ.subst ![#1,#0,#3])

theorem boundedSetSyntaxProductionComp_membershipBounded
    {φ ψ : Semisentence ℒₛₑₜ 3}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionComp φ ψ) :=
  .bex #2 (.and (hψ.subst _) (hφ.subst _))

/-- Pairing supports fixed finite-arity programs through packed inputs. -/
def boundedSetSyntaxProductionPair (φ ψ : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3
    (φ.subst ![#1,#3,#4] ⋏
      (ψ.subst ![#0,#3,#4] ⋏ boundedKPairGraph #2 #1 #0)))

theorem boundedSetSyntaxProductionPair_membershipBounded
    {φ ψ : Semisentence ℒₛₑₜ 3}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionPair φ ψ) :=
  .bex #2 (.bex #3 (.and (hφ.subst _)
    (.and (hψ.subst _) (boundedKPairGraph_membershipBounded _ _ _))))

/-- A fixed bounded input test selects the production branch; raw
soundness of each branch is retained without selecting semantic syntax. -/
def boundedSetSyntaxProductionIf (χ : Semisentence ℒₛₑₜ 1)
    (φ ψ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 3 :=
  (χ.subst ![#1] ⋏ φ) ⋎ (∼(χ.subst ![#1]) ⋏ ψ)

theorem boundedSetSyntaxProductionIf_membershipBounded
    {χ : Semisentence ℒₛₑₜ 1} {φ ψ : Semisentence ℒₛₑₜ 3}
    (hχ : IsMembershipBounded χ) (hφ : IsMembershipBounded φ)
    (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionIf χ φ ψ) :=
  .or (.and (hχ.subst _) hφ) (.and (hχ.subst _).neg hψ)


def boundedSetSyntaxProductionIdentity : Semisentence ℒₛₑₜ 3 :=
  Semiformula.rel Language.Set.Rel.eq ![#0,#1]

def boundedSetSyntaxProductionFst : Semisentence ℒₛₑₜ 3 :=
  boundedPi1Graph #0 #1

def boundedSetSyntaxProductionSnd : Semisentence ℒₛₑₜ 3 :=
  boundedPi2Graph #0 #1

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons {ξ : Type*} {n j : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin j → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] := by
  funext i
  exact Fin.elim0 i

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] theorem eval_boundedSetSyntaxProductionLocal_iff
    (φ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionLocal φ) ↔
      ∃ U ∈ e 2, V ⊧/![e 0,e 1,U] φ := by
  simp [boundedSetSyntaxProductionLocal,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] theorem eval_boundedSetSyntaxProductionComp_iff
    (φ ψ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionComp φ ψ) ↔
      ∃ z ∈ e 2, (V ⊧/![z,e 1,e 2] ψ) ∧ (V ⊧/![e 0,z,e 2] φ) := by
  simp [boundedSetSyntaxProductionComp,Matrix.constant_eq_singleton]

@[simp] theorem eval_boundedSetSyntaxProductionPair_iff
    (φ ψ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionPair φ ψ) ↔
      ∃ a ∈ e 2, ∃ b ∈ e 2,
        (V ⊧/![a,e 1,e 2] φ) ∧ (V ⊧/![b,e 1,e 2] ψ) ∧ e 0 = ⟨a,b⟩ₖ := by
  simp [boundedSetSyntaxProductionPair,eval_boundedKPairGraph_iff,
    Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] theorem eval_boundedSetSyntaxProductionIf_iff
    (χ : Semisentence ℒₛₑₜ 1) (φ ψ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionIf χ φ ψ) ↔
      ((V ⊧/![e 1] χ) ∧ (V ⊧/e φ)) ∨
        (¬ (V ⊧/![e 1] χ) ∧ (V ⊧/e ψ)) := by
  simp [boundedSetSyntaxProductionIf,Matrix.constant_eq_singleton]


/-- The matrix is explicit data. Soundness and support monotonicity
hold for all accepted raw inputs; only HF completeness has a guard.
No definability of the guard or semantic function is assumed. -/
structure IsInternalSetSyntaxProduction (P : V → Prop) (F : V → V)
    (φ : Semisentence ℒₛₑₜ 3) : Prop where
  bounded : IsMembershipBounded φ
  sound : ∀ {y x C : V}, (V ⊧/![y,x,C] φ) → y = F x
  mono : ∀ {y x C D : V}, C ⊆ D →
    (V ⊧/![y,x,C] φ) → (V ⊧/![y,x,D] φ)
  complete : ∀ {x : V}, P x → x ∈ cumulativeHierarchy (ω : V) →
    F x ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![F x,x,C] φ

namespace IsInternalSetSyntaxProduction
variable {P Q D : V → Prop} {F G : V → V}
variable {φ ψ : Semisentence ℒₛₑₜ 3}

theorem value_mem (hF : IsInternalSetSyntaxProduction P F φ)
    {x : V} (hP : P x) (hx : x ∈ cumulativeHierarchy (ω : V)) :
    F x ∈ cumulativeHierarchy (ω : V) := (hF.complete hP hx).1

theorem exists_hf (hF : IsInternalSetSyntaxProduction P F φ)
    {x : V} (hP : P x) (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![F x,x,C] φ := (hF.complete hP hx).2

theorem eq_iff_hf_certificate (hF : IsInternalSetSyntaxProduction P F φ)
    {x : V} (hP : P x) (hx : x ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = F x ↔ ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y,x,C] φ := by
  constructor
  · rintro rfl
    exact hF.exists_hf hP hx
  · rintro ⟨C,_hC,h⟩
    exact hF.sound h

theorem restrict (hF : IsInternalSetSyntaxProduction P F φ)
    (hDP : ∀ x, D x → P x) : IsInternalSetSyntaxProduction D F φ :=
  ⟨hF.bounded,hF.sound,hF.mono,fun hD hx ↦ hF.complete (hDP _ hD) hx⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- Local support conditions are kept on the inner witness; enlargement
applies only to the outer container, so transitivity is not presumed
upward-monotone. -/
theorem of_local (hφ : IsMembershipBounded φ)
    (hSound : ∀ {y x U : V}, (V ⊧/![y,x,U] φ) → y = F x)
    (hComplete : ∀ {x : V}, P x → x ∈ cumulativeHierarchy (ω : V) →
      F x ∈ cumulativeHierarchy (ω : V) ∧
        ∃ U ∈ cumulativeHierarchy (ω : V), V ⊧/![F x,x,U] φ) :
    IsInternalSetSyntaxProduction P F (boundedSetSyntaxProductionLocal φ) := by
  refine ⟨boundedSetSyntaxProductionLocal_membershipBounded hφ,?_,?_,?_⟩
  · intro y x C h
    obtain ⟨U,_hU,h⟩ := (eval_boundedSetSyntaxProductionLocal_iff _ _).mp h
    exact hSound h
  · intro y x C W hCW h
    obtain ⟨U,hU,h⟩ := (eval_boundedSetSyntaxProductionLocal_iff _ _).mp h
    exact (eval_boundedSetSyntaxProductionLocal_iff _ _).mpr ⟨U,hCW _ hU,h⟩
  · intro x hP hx
    obtain ⟨hy,U,hU,h⟩ := hComplete hP hx
    exact ⟨hy,doubleton U U,isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hU hU,
      (eval_boundedSetSyntaxProductionLocal_iff _ _).mpr ⟨U,by simp,h⟩⟩

/-- Explicit composition combines two actual HF support witnesses by
finite unions. It chooses no syntax and no native witness family. -/
theorem comp (hF : IsInternalSetSyntaxProduction P F φ)
    (hG : IsInternalSetSyntaxProduction Q G ψ)
    (hDQ : ∀ x, D x → Q x) (hDP : ∀ x, D x → P (G x)) :
    IsInternalSetSyntaxProduction D (fun x ↦ F (G x))
      (boundedSetSyntaxProductionComp φ ψ) := by
  refine ⟨boundedSetSyntaxProductionComp_membershipBounded hF.bounded hG.bounded,?_,?_,?_⟩
  · intro y x C h
    obtain ⟨z,_hz,hGz,hFy⟩ := (eval_boundedSetSyntaxProductionComp_iff _ _ _).mp h
    exact (hF.sound hFy).trans (congrArg F (hG.sound hGz))
  · intro y x C W hCW h
    obtain ⟨z,hz,hGz,hFy⟩ := (eval_boundedSetSyntaxProductionComp_iff _ _ _).mp h
    exact (eval_boundedSetSyntaxProductionComp_iff _ _ _).mpr
      ⟨z,hCW _ hz,hG.mono hCW hGz,hF.mono hCW hFy⟩
  · intro x hD hx
    obtain ⟨hz,CG,hCG,hGx⟩ := hG.complete (hDQ x hD) hx
    obtain ⟨hy,CF,hCF,hFx⟩ := hF.complete (hDP x hD) hz
    let C := (CG ∪ CF) ∪ doubleton (G x) (G x)
    have hGC : CG ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl ha)))
    have hFC : CF ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr ha)))
    refine ⟨hy,C,isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCG hCF)
      (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hz hz),?_⟩
    exact (eval_boundedSetSyntaxProductionComp_iff _ _ _).mpr
      ⟨G x,mem_union_iff.mpr (.inr (by simp)),hG.mono hGC hGx,hF.mono hFC hFx⟩

theorem pair (hF : IsInternalSetSyntaxProduction P F φ)
    (hG : IsInternalSetSyntaxProduction Q G ψ)
    (hDP : ∀ x, D x → P x) (hDQ : ∀ x, D x → Q x) :
    IsInternalSetSyntaxProduction D (fun x ↦ ⟨F x,G x⟩ₖ)
      (boundedSetSyntaxProductionPair φ ψ) := by
  refine ⟨boundedSetSyntaxProductionPair_membershipBounded hF.bounded hG.bounded,?_,?_,?_⟩
  · intro y x C h
    obtain ⟨a,_ha,b,_hb,hFa,hGb,hy⟩ := (eval_boundedSetSyntaxProductionPair_iff _ _ _).mp h
    exact hy.trans (congrArg₂ kpair (hF.sound hFa) (hG.sound hGb))
  · intro y x C W hCW h
    obtain ⟨a,ha,b,hb,hFa,hGb,hy⟩ := (eval_boundedSetSyntaxProductionPair_iff _ _ _).mp h
    exact (eval_boundedSetSyntaxProductionPair_iff _ _ _).mpr
      ⟨a,hCW _ ha,b,hCW _ hb,hF.mono hCW hFa,hG.mono hCW hGb,hy⟩
  · intro x hD hx
    obtain ⟨ha,CF,hCF,hFx⟩ := hF.complete (hDP x hD) hx
    obtain ⟨hb,CG,hCG,hGx⟩ := hG.complete (hDQ x hD) hx
    let C := (CF ∪ CG) ∪ doubleton (F x) (G x)
    have hFC : CF ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl ha)))
    have hGC : CG ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr ha)))
    refine ⟨isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ha hb,C,
      isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCF hCG)
        (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy ha hb),?_⟩
    exact (eval_boundedSetSyntaxProductionPair_iff _ _ _).mpr
      ⟨F x,mem_union_iff.mpr (.inr (by simp)),G x,mem_union_iff.mpr (.inr (by simp)),
        hF.mono hFC hFx,hG.mono hGC hGx,rfl⟩

theorem of_exact (hφ : IsMembershipBounded φ)
    (hEval : ∀ e : Fin 3 → V, (V ⊧/e φ) ↔ e 0 = F (e 1))
    (hHF : ∀ {x : V}, P x → x ∈ cumulativeHierarchy (ω : V) →
      F x ∈ cumulativeHierarchy (ω : V)) :
    IsInternalSetSyntaxProduction P F φ := by
  refine ⟨hφ,?_,?_,?_⟩
  · intro y x C h
    exact (hEval _).mp h
  · intro y x C W _hCW h
    exact (hEval ![y,x,W]).mpr ((hEval ![y,x,C]).mp h)
  · intro x hP hx
    exact ⟨hHF hP hx,∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,(hEval _).mpr rfl⟩

theorem identity :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) id boundedSetSyntaxProductionIdentity :=
  of_exact (.rel _ _) (fun _ ↦ by simp [boundedSetSyntaxProductionIdentity,standardStructure])
    (fun _ hx ↦ hx)

theorem fst :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) kpair.π₁ boundedSetSyntaxProductionFst :=
  of_exact (boundedPi1Graph_membershipBounded _ _)
    (fun _ ↦ by simp [boundedSetSyntaxProductionFst,eval_boundedPi1Graph_iff])
    (fun _ hx ↦ IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hx)

theorem snd :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) kpair.π₂ boundedSetSyntaxProductionSnd :=
  of_exact (boundedPi2Graph_membershipBounded _ _)
    (fun _ ↦ by simp [boundedSetSyntaxProductionSnd,eval_boundedPi2Graph_iff])
    (fun _ hx ↦ IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hx)


theorem numeral (k : ℕ) :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) (fun _ ↦ (k : V))
      (boundedNumeralGraph k #0) :=
  of_exact (boundedNumeralGraph_membershipBounded _ _)
    (fun e ↦ by simpa using eval_boundedNumeralGraph_iff k (#0 : Semiterm ℒₛₑₜ Empty 3) e Empty.elim)
    (fun _ _ ↦ mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem ite {R : V → Prop} {χ : Semisentence ℒₛₑₜ 1}
    (hF : IsInternalSetSyntaxProduction P F φ)
    (hG : IsInternalSetSyntaxProduction Q G ψ) (hχ : IsMembershipBounded χ)
    (hTest : ∀ x : V, (V ⊧/![x] χ) ↔ R x)
    (hDP : ∀ x, D x → R x → P x) (hDQ : ∀ x, D x → ¬ R x → Q x) :
    IsInternalSetSyntaxProduction D
      (fun x ↦ @ite V (R x) (Classical.propDecidable _) (F x) (G x))
      (boundedSetSyntaxProductionIf χ φ ψ) := by
  refine ⟨boundedSetSyntaxProductionIf_membershipBounded hχ hF.bounded hG.bounded,?_,?_,?_⟩
  · intro y x C h
    rcases (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mp h with ⟨hr,h⟩ | ⟨hr,h⟩
    · have hR := (hTest x).mp hr
      simpa only [if_pos hR] using hF.sound h
    · have hR : ¬ R x := fun hR ↦ hr ((hTest x).mpr hR)
      simpa only [if_neg hR] using hG.sound h
  · intro y x C W hCW h
    rcases (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mp h with ⟨hr,h⟩ | ⟨hr,h⟩
    · exact (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr (.inl ⟨hr,hF.mono hCW h⟩)
    · exact (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr (.inr ⟨hr,hG.mono hCW h⟩)
  · intro x hD hx
    by_cases hR : R x
    · obtain ⟨hy,C,hC,h⟩ := hF.complete (hDP x hD hR) hx
      refine ⟨by simpa only [if_pos hR] using hy,C,hC,?_⟩
      apply (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr
      exact .inl ⟨(hTest x).mpr hR,by simpa only [if_pos hR] using h⟩
    · obtain ⟨hy,C,hC,h⟩ := hG.complete (hDQ x hD hR) hx
      refine ⟨by simpa only [if_neg hR] using hy,C,hC,?_⟩
      apply (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr
      exact .inr ⟨fun hr ↦ hR ((hTest x).mp hr),by simpa only [if_neg hR] using h⟩


end IsInternalSetSyntaxProduction
end LO.FirstOrder.SetTheory

