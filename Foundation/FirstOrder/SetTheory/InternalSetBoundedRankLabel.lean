module

public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.BoundedSetFunctions
public import Foundation.FirstOrder.SetTheory.InternalSetHFCertifiedSupport
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A witness that rank(x)<a. Rows (y,b) label members of U by ordinals
below a. Every member of a labelled set has a strictly smaller label.
No powerset correctness or uniqueness of labels is part of the bounded test. -/
def boundedRankLabelWitness : Semisentence ℒₛₑₜ 4 :=
  IsOrdinal.dfn.subst ![#1] ⋏ (“x a U F. x ∈ U” ⋏
    (membershipBex #1 (boundedPairMemGraph #4 #1 #0) ⋏
    membershipBall #2 (membershipBall #2
      (boundedPairMemGraph #5 #1 #0 ➝ membershipBall #1
        (Semiformula.rel Language.Set.Rel.mem ![#0,#5] ⋏
          membershipBex #1 (boundedPairMemGraph #7 #1 #0))))))

theorem boundedRankLabelWitness_bounded : IsMembershipBounded boundedRankLabelWitness :=
  .and (isOrdinal_membershipBounded.subst _) (.and (.rel _ _)
    (.and (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)) (.ball _ (.ball _
      ((boundedPairMemGraph_membershipBounded _ _ _).imp (.ball _ (.and (.rel _ _)
        (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedRankLabelWitness (x a U F : V) :
    (V ⊧/![x,a,U,F] boundedRankLabelWitness) ↔
      IsOrdinal a ∧ x ∈ U ∧ (∃ b ∈ a, ⟨x,b⟩ₖ ∈ F) ∧
      ∀ y ∈ U, ∀ b ∈ a, ⟨y,b⟩ₖ ∈ F → ∀ w ∈ y, w ∈ U ∧ ∃ c ∈ b, ⟨w,c⟩ₖ ∈ F := by
  simp [boundedRankLabelWitness,Semiformula.eval_substs]
  exact fun _ _ _ _ _ ↦ Iff.rfl

theorem boundedRankLabelWitness_sound {x a U F : V} (h : V ⊧/![x,a,U,F] boundedRankLabelWitness) :
    rank x ∈ a := by
  obtain ⟨ha,hx,⟨b,hb,hr⟩,hstep⟩ := (eval_boundedRankLabelWitness ..).mp h
  have hall : ∀ i : Ordinal V, i.val ∈ a → ∀ y ∈ U, ⟨y,i.val⟩ₖ ∈ F → y ⊆ cumulativeHierarchy i.val := by
    apply transfinite_induction (P := fun i ↦ i ∈ a → ∀ y ∈ U, ⟨y,i⟩ₖ ∈ F → y ⊆ cumulativeHierarchy i) (by definability)
    intro i ih hi y hy hyi w hw
    obtain ⟨hwU,c,hc,hwc⟩ := hstep y hy i.val hi hyi w hw
    have co := i.ordinal.of_mem hc
    have hs := ih ⟨c,co⟩ (Ordinal.lt_def.mpr hc) (ha.transitive _ hi _ hc) w hwU hwc
    have hl := rank_le_of_subset_cumulativeHierarchy co hs
    letI := rank_isOrdinal w
    letI := co
    apply (mem_cumulativeHierarchy_iff_rank_lt i.ordinal).mpr
    rcases IsOrdinal.subset_iff.mp hl with he|hm
    · rwa [he]
    · exact i.ordinal.transitive _ hc _ hm
  letI := ha.of_mem hb
  letI := rank_isOrdinal x
  have hs := rank_le_of_subset_cumulativeHierarchy (ha.of_mem hb) (hall ⟨b,ha.of_mem hb⟩ hb x hx hr)
  rcases IsOrdinal.subset_iff.mp hs with he|hm
  · rwa [he]
  · exact ha.transitive _ hb _ hm

/-- For an internal finite ordinal bound even the witnesses are HF; a
bounded-proof compiler may therefore name them inside an actual proof. -/
theorem exists_hf_boundedRankLabelWitness {x a : V} (ha : a ∈ (ω : V)) (hx : rank x ∈ a) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ F ∈ cumulativeHierarchy (ω : V),
      V ⊧/![x,a,U,F] boundedRankLabelWitness := by
  let U := cumulativeHierarchy a
  let F : V := {z ∈ U ×ˢ a; kpair.π₂ z = rank (kpair.π₁ z)}
  have ho := IsOrdinal.nat ha
  have hU := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega ha
  have hrow (y b : V) : ⟨y,b⟩ₖ ∈ F ↔ (y ∈ U ∧ b ∈ a) ∧ b = rank y := by simp [F]
  refine ⟨U,hU,F,isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hU (mem_cumulativeHierarchy_omega_of_mem_omega ha)) sep_subset,?_⟩
  have hxU : x ∈ U := (mem_cumulativeHierarchy_iff_rank_lt ho).mpr hx
  refine (eval_boundedRankLabelWitness ..).mpr ⟨ho,hxU,⟨_,hx,(hrow ..).mpr ⟨⟨hxU,hx⟩,rfl⟩⟩,?_⟩
  intro y hy b hb h w hw
  have hwU := (cumulativeHierarchy_isTransitive ho).transitive y hy w hw
  obtain ⟨_,rfl⟩ := (hrow ..).mp h
  exact ⟨hwU,rank w,rank_lt_of_mem hw,(hrow ..).mpr ⟨⟨hwU,rank_mem_of_mem_cumulativeHierarchy ho hwU⟩,rfl⟩⟩

end LO.FirstOrder.SetTheory
