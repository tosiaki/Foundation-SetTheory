module

public import Foundation.FirstOrder.SetTheory.TreeBranchDivergence
public import Foundation.FirstOrder.SetTheory.CardinalTreeCones

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSetTree.samePredecessors_incomparable {R T u v : V} (h : IsSetTree R T)
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v)
    (he : treePredecessors R T u = treePredecessors R T v) :
    ⟨u,v⟩ₖ ∉ R ∧ ⟨v,u⟩ₖ ∉ R := by
  constructor
  · intro hr
    have hm := he.symm ▸ mem_treePredecessors.mpr ⟨hu, hr, hne⟩
    exact (mem_treePredecessors.mp hm).2.2 rfl
  · intro hr
    have hm := he ▸ mem_treePredecessors.mpr ⟨hv, hr, hne.symm⟩
    exact (mem_treePredecessors.mp hm).2.2 rfl

/-- First splitting nodes exist without normality or limit separation. -/
theorem IsSetTree.incomparable_split {R T x y : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) (hy : y ∈ T)
    (hxy : ⟨x,y⟩ₖ ∉ R) (hyx : ⟨y,x⟩ₖ ∉ R) :
    ∃ u ∈ T, ∃ v ∈ T, ⟨u,x⟩ₖ ∈ R ∧ ⟨v,y⟩ₖ ∈ R ∧ u ≠ v ∧
      treePredecessors R T u = treePredecessors R T v := by
  obtain ⟨B, hB, hxB⟩ := h.exists_branch_through hAC hx
  obtain ⟨C, hC, hyC⟩ := h.exists_branch_through hAC hy
  have hb := mem_treeBranches.mp hB
  have hc := mem_treeBranches.mp hC
  have hn : B ≠ C := by
    intro he
    exact ((he ▸ hb).1.2 x (he ▸ hxB) y hyC).elim hxy hyx
  obtain ⟨u, hu, v, hv, huv, he⟩ := hb.exists_first_divergence hc h hn
  have hux : ⟨u,x⟩ₖ ∈ R := by
    rcases hb.1.2 u hu x hxB with hr | hr
    · exact hr
    · by_cases hxu : x = u
      · exact hxu ▸ h.1.2.1 u (hb.1.1 u hu)
      have hxp : x ∈ treePredecessors R T v := he ▸ mem_treePredecessors.mpr ⟨hx, hr, hxu⟩
      have hxC := (hc.downwardClosed h).2 v hv x hxp
      exact (hc.1.2 x hxC y hyC).elim (fun hh ↦ (hxy hh).elim) (fun hh ↦ (hyx hh).elim)
  have hvy : ⟨v,y⟩ₖ ∈ R := by
    rcases hc.1.2 v hv y hyC with hr | hr
    · exact hr
    · by_cases hyv : y = v
      · exact hyv ▸ h.1.2.1 v (hc.1.1 v hv)
      have hyp : y ∈ treePredecessors R T u := he.symm ▸ mem_treePredecessors.mpr ⟨hy, hr, hyv⟩
      have hyB := (hb.downwardClosed h).2 u hu y hyp
      exact (hb.1.2 x hxB y hyB).elim (fun hh ↦ (hxy hh).elim) (fun hh ↦ (hyx hh).elim)
  exact ⟨u, hb.1.1 u hu, v, hc.1.1 v hv, hux, hvy, huv, he⟩

/-- A pair of paths can have only one first splitting pair. -/
theorem IsSetTree.split_unique {R T x y u v p q : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T) (hu : u ∈ T) (hv : v ∈ T) (hp : p ∈ T) (hq : q ∈ T)
    (hux : ⟨u,x⟩ₖ ∈ R) (hvy : ⟨v,y⟩ₖ ∈ R) (hpx : ⟨p,x⟩ₖ ∈ R) (hqy : ⟨q,y⟩ₖ ∈ R)
    (huv : u ≠ v) (hpq : p ≠ q)
    (he : treePredecessors R T u = treePredecessors R T v)
    (hf : treePredecessors R T p = treePredecessors R T q) : u = p ∧ v = q := by
  have hleft : ∀ a b c d, a ∈ T → b ∈ T → c ∈ T → d ∈ T →
      ⟨a,x⟩ₖ ∈ R → ⟨b,y⟩ₖ ∈ R → ⟨c,x⟩ₖ ∈ R → ⟨d,y⟩ₖ ∈ R →
      a ≠ b → treePredecessors R T a = treePredecessors R T b →
      treePredecessors R T c = treePredecessors R T d →
      ⟨a,c⟩ₖ ∈ R → a = c := by
    intro a b c d ha hb hc hd hax hby hcx hdy hab habp hcdp hac
    by_contra hn
    have had : a ∈ treePredecessors R T d := hcdp ▸ mem_treePredecessors.mpr ⟨ha, hac, hn⟩
    have hay := h.1.2.2.2 a ha d hd y hy (mem_treePredecessors.mp had).2.1 hdy
    have hinc := h.samePredecessors_incomparable ha hb hab habp
    exact ((h.closedPredecessors_chain hy).2 a
      ((mem_treeClosedPredecessors h hy).mpr ⟨ha, hay⟩) b
      ((mem_treeClosedPredecessors h hy).mpr ⟨hb, hby⟩)).elim hinc.1 hinc.2
  have hup : u = p := by
    rcases (h.closedPredecessors_chain hx).2 u ((mem_treeClosedPredecessors h hx).mpr ⟨hu, hux⟩)
      p ((mem_treeClosedPredecessors h hx).mpr ⟨hp, hpx⟩) with hr | hr
    · exact hleft u v p q hu hv hp hq hux hvy hpx hqy huv he hf hr
    · exact (hleft p q u v hp hq hu hv hpx hqy hux hvy hpq hf he hr).symm
  refine ⟨hup, ?_⟩
  have hvq : treePredecessors R T v = treePredecessors R T q := he.symm.trans (hup ▸ hf)
  by_contra hn
  have hinc := h.samePredecessors_incomparable hv hq hn hvq
  exact ((h.closedPredecessors_chain hy).2 v ((mem_treeClosedPredecessors h hy).mpr ⟨hv, hvy⟩)
    q ((mem_treeClosedPredecessors h hy).mpr ⟨hq, hqy⟩)).elim hinc.1 hinc.2

/-- Compare the first distinct nodes of two paths by their ordinal codes. -/
def TreeConeLT (R T e x y : V) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, ⟨u,x⟩ₖ ∈ R ∧ ⟨v,y⟩ₖ ∈ R ∧ u ≠ v ∧
    treePredecessors R T u = treePredecessors R T v ∧ e ‘ u ∈ e ‘ v

instance TreeConeLT.definable : ℒₛₑₜ-relation₅[V] TreeConeLT := by
  unfold TreeConeLT
  definability

theorem TreeConeLT.extend {R T e x y a b : V} (h : TreeConeLT R T e x y)
    (hT : IsSetTree R T) (hx : x ∈ T) (hy : y ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (hxa : ⟨x,a⟩ₖ ∈ R) (hyb : ⟨y,b⟩ₖ ∈ R) : TreeConeLT R T e a b := by
  obtain ⟨u, hu, v, hv, hux, hvy, hn, he, hl⟩ := h
  exact ⟨u, hu, v, hv, hT.1.2.2.2 u hu x hx a ha hux hxa,
    hT.1.2.2.2 v hv y hy b hb hvy hyb, hn, he, hl⟩

theorem TreeConeLT.asymm {R T e κ x y : V} (h : TreeConeLT R T e x y)
    (hT : IsSetTree R T) (hκ : IsOrdinal κ) (he : e ∈ κ ^ T)
    (hx : x ∈ T) (hy : y ∈ T) : ¬ TreeConeLT R T e y x := by
  obtain ⟨u, hu, v, hv, hux, hvy, hn, huv, hl⟩ := h
  rintro ⟨p, hp, q, hq, hpy, hqx, hpq, hepq, hl'⟩
  obtain ⟨huq, hvp⟩ := hT.split_unique hx hy hu hv hq hp hux hvy hqx hpy hn hpq.symm huv hepq.symm
  rw [← huq, ← hvp] at hl'
  have hvκ := range_subset_of_mem_function he _ (value_mem_range he hv)
  exact mem_irrefl _ ((hκ.of_mem hvκ).transitive _ hl _ hl')

theorem IsSetTree.coneLT_or_coneLT {R T e κ x y : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hκ : IsOrdinal κ) (he : e ∈ κ ^ T) (hi : Injective e)
    (hx : x ∈ T) (hy : y ∈ T) (hxy : ⟨x,y⟩ₖ ∉ R) (hyx : ⟨y,x⟩ₖ ∉ R) :
    TreeConeLT R T e x y ∨ TreeConeLT R T e y x := by
  obtain ⟨u, hu, v, hv, hux, hvy, hn, hp⟩ := h.incomparable_split hAC hx hy hxy hyx
  letI := hκ.of_mem (range_subset_of_mem_function he _ (value_mem_range he hu))
  letI := hκ.of_mem (range_subset_of_mem_function he _ (value_mem_range he hv))
  rcases IsOrdinal.mem_trichotomy (e ‘ u) (e ‘ v) with hl | hh | hl
  · exact Or.inl ⟨u, hu, v, hv, hux, hvy, hn, hp, hl⟩
  · obtain ⟨a, _, hua⟩ := exists_of_mem_function he u hu
    obtain ⟨b, _, hvb⟩ := exists_of_mem_function he v hv
    have hab := (value_eq_of_kpair_mem he hua).symm.trans (hh.trans (value_eq_of_kpair_mem he hvb))
    subst b
    exact (hn (hi u v a hua hvb)).elim
  · exact Or.inr ⟨v, hv, u, hu, hvy, hux, hn.symm, hp.symm, hl⟩

end LO.FirstOrder.SetTheory
