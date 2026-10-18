module

public import Foundation.FirstOrder.SetTheory.BairePrefixAssembly
public import Foundation.FirstOrder.SetTheory.BaireCategory
public import Foundation.FirstOrder.SetTheory.SuslinOperation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The length-tagged empty finite prefix. -/
noncomputable def baireSchemeRoot : V := ⟨(0 : V), (∅ : V)⟩ₖ

omit [V ⊧ₘ* 𝗭𝗙] in
theorem baireSchemeRoot_mem : (baireSchemeRoot : V) ∈ (denseSequencePrefixParameters : V) := by
  apply kpair_mem_denseSequencePrefixParameters_iff.mpr
  refine ⟨zero_mem_ω, ?_⟩
  apply mem_function.intro (empty_subset _)
  intro i hi
  have hiEmpty : i ∈ (∅ : V) := by simpa only [zero_def] using hi
  exact False.elim (not_mem_empty hiEmpty)

/-- Append one natural digit to a length-tagged finite prefix. -/
noncomputable def baireSchemeChild (p k : V) : V :=
  ⟨succ (kpair.π₁ p), bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) k⟩ₖ

instance baireSchemeChild.definable : ℒₛₑₜ-function₂[V] baireSchemeChild := by
  unfold baireSchemeChild
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem baireSchemeChild_fst (p k : V) :
    kpair.π₁ (baireSchemeChild p k) = succ (kpair.π₁ p) := by
  simp only [baireSchemeChild, kpair.π₁_kpair]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem baireSchemeChild_snd (p k : V) :
    kpair.π₂ (baireSchemeChild p k) = bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) k := by
  simp only [baireSchemeChild, kpair.π₂_kpair]

theorem baireSchemeChild_mem {p k : V} (hp : p ∈ (denseSequencePrefixParameters : V))
    (hk : k ∈ (ω : V)) : baireSchemeChild p k ∈ (denseSequencePrefixParameters : V) := by
  obtain ⟨hpProd, hpFun⟩ := mem_denseSequencePrefixParameters_iff.mp hp
  obtain ⟨n, hn, c, _, he⟩ := mem_prod_iff.mp hpProd
  have hc : c ∈ (ω : V) ^ n := by simpa only [he, kpair.π₁_kpair, kpair.π₂_kpair] using hpFun
  rw [he]
  simpa only [baireSchemeChild, kpair.π₁_kpair, kpair.π₂_kpair] using
    kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨ω_succ_closed hn, bairePrefixAppend_mem hc hk⟩

/-- A live prefix with a live child at every stage determines a full Baire
branch through the scheme. The least natural child is selected by a bounded
definable relation, and ordinary functional recursion builds its trajectory.
No monotonicity, countable choice, or dependent choice is assumed. -/
theorem exists_baireScheme_branch {X G x : V}
    (_hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V)) (_hx : x ∈ X)
    (hRoot : x ∈ G ‘ (baireSchemeRoot : V))
    (hChild : ∀ p ∈ (denseSequencePrefixParameters : V), x ∈ G ‘ p →
      ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k)) :
    ∃ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), x ∈ G ‘ ⟨n, c ↾ n⟩ₖ := by
  classical
  let H : V := {p ∈ (denseSequencePrefixParameters : V); x ∈ G ‘ p}
  have hRootH : (baireSchemeRoot : V) ∈ H := mem_sep_iff.mpr ⟨baireSchemeRoot_mem, hRoot⟩
  let R : V → V → Prop := fun p k ↦ x ∈ G ‘ (baireSchemeChild p k)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hLiveInfo (p : V) (hp : p ∈ H) :
      p ∈ (denseSequencePrefixParameters : V) ∧ x ∈ G ‘ p := mem_sep_iff.mp hp
  have hTotal : ∀ p ∈ H, ∃ k ∈ (ω : V), R p k := by
    intro p hp
    exact hChild p (hLiveInfo p hp).1 (hLiveInfo p hp).2
  obtain ⟨d, hd, hSelect⟩ := exists_leastCodeSelector (I := H) (B := (ω : V))
    (identity_mem_function (ω : V)) (identity_injective (ω : V)) hR hTotal
  have hNext (p : V) (hp : p ∈ H) : baireSchemeChild p (d ‘ p) ∈ H :=
    mem_sep_iff.mpr ⟨baireSchemeChild_mem (hLiveInfo p hp).1
      (range_subset_of_mem_function hd _ (value_mem_range hd hp)), hSelect p hp⟩
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    ((ω : V) ×ˢ H) H (fun q ↦ baireSchemeChild (kpair.π₂ q) (d ‘ (kpair.π₂ q)))
    (by definability) (by
      intro q hq
      obtain ⟨n, _, p, hp, rfl⟩ := mem_prod_iff.mp hq
      simpa only [kpair.π₂_kpair] using hNext p hp)
  have hFVal (n : V) (hn : n ∈ (ω : V)) (p : V) (hp : p ∈ H) :
      f ‘ ⟨n, p⟩ₖ = baireSchemeChild p (d ‘ p) := by
    simpa only [kpair.π₂_kpair] using
      value_eq_of_kpair_mem hf ((hGraph _ (kpair_mem_iff.mpr ⟨hn, hp⟩) _).mpr rfl)
  obtain ⟨b, hb, hZero, hSucc⟩ := exists_indexedIteration (f := f) hRootH (by
    intro n hn p hp
    rw [hFVal n hn p hp]
    exact hNext p hp)
  have hLive (n : V) (hn : n ∈ (ω : V)) : b ‘ n ∈ H :=
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hParam (n : V) (hn : n ∈ (ω : V)) : b ‘ n ∈ (denseSequencePrefixParameters : V) :=
    (hLiveInfo _ (hLive n hn)).1
  have hLength : ∀ n ∈ (ω : V), kpair.π₁ (b ‘ n) = n := by
    apply naturalNumber_induction (fun n ↦ kpair.π₁ (b ‘ n) = n) (by definability)
    · rw [hZero]
      simp only [baireSchemeRoot, kpair.π₁_kpair]
    · intro n hn ih
      rw [hSucc n hn, hFVal n hn _ (hLive n hn), baireSchemeChild_fst, ih]
  have hPrefix (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (b ‘ n) ∈ (ω : V) ^ n := by
    have hh := (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).2
    simpa only [hLength n hn] using hh
  have hBound (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (b ‘ n) ∈ ℘ ((ω : V) ×ˢ (ω : V)) := by
    obtain ⟨i, _, c, hc, he⟩ := mem_prod_iff.mp
      (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).1
    simpa only [he, kpair.π₂_kpair] using hc
  obtain ⟨a, ha, hAGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ ((ω : V) ×ˢ (ω : V))) (fun n ↦ kpair.π₂ (b ‘ n))
    (by definability) hBound
  have hAVal (n : V) (hn : n ∈ (ω : V)) : a ‘ n = kpair.π₂ (b ‘ n) :=
    value_eq_of_kpair_mem ha ((hAGraph n hn _).mpr rfl)
  have hPrefixes : ∀ n ∈ (ω : V), a ‘ n ∈ (ω : V) ^ n := by
    intro n hn
    rw [hAVal n hn]
    exact hPrefix n hn
  have hAppend : ∀ n ∈ (ω : V), ∃ k ∈ (ω : V),
      a ‘ (succ n) = bairePrefixAppend (a ‘ n) n k := by
    intro n hn
    refine ⟨d ‘ (b ‘ n), range_subset_of_mem_function hd _ (value_mem_range hd (hLive n hn)), ?_⟩
    rw [hAVal _ (ω_succ_closed hn), hSucc n hn, hFVal n hn _ (hLive n hn),
      baireSchemeChild_snd, hAVal n hn, hLength n hn]
  obtain ⟨c, hc, hAgree⟩ := exists_bairePoint_of_prefixes hPrefixes hAppend
  have hPrefixEq (n : V) (hn : n ∈ (ω : V)) : a ‘ n = c ↾ n := by
    apply function_ext (hPrefixes n hn) (restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn))
    intro i hi y _ hiy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hc i (IsOrdinal.ω.transitive _ hn _ hi)
    have hzy : z = y := (value_eq_of_kpair_mem hc hiz).symm.trans
      ((hAgree n hn i hi).trans (value_eq_of_kpair_mem (hPrefixes n hn) hiy))
    subst z
    exact kpair_mem_restrict_iff.mpr ⟨hiz, hi⟩
  have hNodeEq (n : V) (hn : n ∈ (ω : V)) : b ‘ n = ⟨n, a ‘ n⟩ₖ := by
    obtain ⟨i, _, v, _, he⟩ := mem_prod_iff.mp
      (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).1
    have hTag : i = n := by simpa only [he, kpair.π₁_kpair] using hLength n hn
    have hBody : a ‘ n = v := by rw [hAVal n hn, he, kpair.π₂_kpair]
    rw [he, hTag, hBody]
  refine ⟨c, hc, ?_⟩
  intro n hn
  have hLiveX : x ∈ G ‘ (b ‘ n) := (mem_sep_iff.mp (hLive n hn)).2
  rw [hNodeEq n hn, hPrefixEq n hn] at hLiveX
  exact hLiveX

end LO.FirstOrder.SetTheory
