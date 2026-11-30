module

public import Foundation.FirstOrder.SetTheory.GodelBoundedSubsetComprehension
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory

private def identityRowFormula : Semisentence ℒₛₑₜ 1 :=
  boundedPairComponents #0 (.rel .eq ![#0,#1])

private theorem identityRowFormula_bounded : IsMembershipBounded identityRowFormula :=
  boundedPairComponents_membershipBounded _ (.rel _ _)

private def advanceRowFormula (right : Bool) : Semisentence ℒₛₑₜ 2 :=
  boundedPairRows #1 (boundedPairComponents #1
    (boundedKPairGraph #4 #2 (if right then #1 else #0)))

private theorem advanceRowFormula_bounded (right : Bool) :
    IsMembershipBounded (advanceRowFormula right) :=
  boundedPairRows_membershipBounded _
    (boundedPairComponents_membershipBounded _ (boundedKPairGraph_membershipBounded _ _ _))

private def atomicSieveFormula (r : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 3 :=
  boundedPairRows #1 (.rel .eq ![#0,#2] ⋏
    boundedPairRows #4 (.rel .eq ![#0,#4] ⋏ .rel r ![#3,#1]))

private theorem atomicSieveFormula_bounded (r : Language.Set.Rel 2) :
    IsMembershipBounded (atomicSieveFormula r) :=
  boundedPairRows_membershipBounded _ (.and (.rel _ _)
    (boundedPairRows_membershipBounded _ (.and (.rel _ _) (.rel _ _))))

private def sliceRowFormula : Semisentence ℒₛₑₜ 3 :=
  boundedPairRows #1 (.rel .eq ![#0,#4] ⋏ .rel .eq ![#1,#2])

private theorem sliceRowFormula_bounded : IsMembershipBounded sliceRowFormula :=
  boundedPairRows_membershipBounded _ (.and (.rel _ _) (.rel _ _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem eval_identityRowFormula (z : V) :
    V ⊧/![z] identityRowFormula ↔ ∃ x : V, z = ⟨x,x⟩ₖ := by
  rw [identityRowFormula,eval_boundedPairComponents]
  change (∃ x y : V, z = ⟨x,y⟩ₖ ∧ x = y) ↔ _
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨x,h⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x,rfl,rfl⟩

private theorem eval_advanceRowFormula (right : Bool) (R z : V) :
    V ⊧/![z,R] (advanceRowFormula right) ↔
      ∃ x a b : V, ⟨x,⟨a,b⟩ₖ⟩ₖ ∈ R ∧ z = ⟨x,if right then b else a⟩ₖ := by
  rw [advanceRowFormula,eval_boundedPairRows]
  have hBody (x y : V) :
      V ⊧/(x :> y :> ![z,R])
        (boundedPairComponents #1 (boundedKPairGraph #4 #2 (if right then #1 else #0))) ↔
        ∃ a b : V, y = ⟨a,b⟩ₖ ∧ z = ⟨x,if right then b else a⟩ₖ := by
    rw [eval_boundedPairComponents]
    simp only [eval_boundedKPairGraph_iff,Semiterm.val_bvar,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two]
    cases right <;> rfl
  simp only [hBody,Semiterm.val_bvar,Matrix.cons_val_one]
  constructor
  · rintro ⟨x,y,hxy,a,b,rfl,hz⟩
    exact ⟨x,a,b,hxy,hz⟩
  · rintro ⟨x,a,b,hxy,hz⟩
    exact ⟨x,⟨a,b⟩ₖ,hxy,a,b,rfl,hz⟩

private theorem eval_atomicSieveFormula (r : Language.Set.Rel 2) (T R S : V) :
    V ⊧/![T,R,S] (atomicSieveFormula r) ↔
      ∃ x y : V, ⟨T,x⟩ₖ ∈ R ∧ ⟨T,y⟩ₖ ∈ S ∧
        (standardStructure V).rel r ![x,y] := by
  rw [atomicSieveFormula,eval_boundedPairRows]
  have hInner (u x : V) :
      V ⊧/(u :> x :> ![T,R,S])
        (boundedPairRows #4 (.rel .eq ![#0,#4] ⋏ .rel r ![#3,#1])) ↔
        ∃ v y : V, ⟨v,y⟩ₖ ∈ S ∧ v = T ∧
          (standardStructure V).rel r ![x,y] := by
    rw [eval_boundedPairRows]
    cases r <;> rfl
  simp only [LogicalConnective.HomClass.map_and,hInner]
  change (∃ u x : V, ⟨u,x⟩ₖ ∈ R ∧ u = T ∧
    ∃ v y : V, ⟨v,y⟩ₖ ∈ S ∧ v = T ∧ (standardStructure V).rel r ![x,y]) ↔ _
  constructor
  · rintro ⟨u,x,hux,rfl,v,y,hvy,rfl,hxy⟩
    exact ⟨x,y,hux,hvy,hxy⟩
  · rintro ⟨x,y,htx,hty,hxy⟩
    exact ⟨T,x,htx,rfl,T,y,hty,rfl,hxy⟩

private theorem eval_sliceRowFormula (x R t : V) :
    V ⊧/![x,R,t] sliceRowFormula ↔ ⟨t,x⟩ₖ ∈ R := by
  rw [sliceRowFormula,eval_boundedPairRows]
  change (∃ u v : V, ⟨u,v⟩ₖ ∈ R ∧ u = t ∧ v = x) ↔ _
  constructor
  · rintro ⟨u,v,huv,rfl,rfl⟩
    exact huv
  · intro h
    exact ⟨t,x,h,rfl,rfl⟩

private theorem pair_components_mem_doubleUnion {R x a b : V}
    (h : ⟨x,⟨a,b⟩ₖ⟩ₖ ∈ R) :
    a ∈ ⋃ˢ ⋃ˢ range R ∧ b ∈ ⋃ˢ ⋃ˢ range R := by
  have hPair := mem_range_of_kpair_mem h
  have hDoubleton : doubleton a b ∈ ⋃ˢ range R :=
    mem_sUnion_iff.mpr ⟨⟨a,b⟩ₖ,hPair,by simp [kpair,←pair_eq_doubleton]⟩
  exact ⟨mem_sUnion_iff.mpr ⟨doubleton a b,hDoubleton,by simp⟩,
    mem_sUnion_iff.mpr ⟨doubleton a b,hDoubleton,by simp⟩⟩

/-- A fixed finite ten-operation template for the identity relation
on an arbitrary set, with no malformed output rows. -/
theorem exists_godelIdentityExpr :
    ∃ E : GodelExpr (Fin 1), ∀ T z : V,
      z ∈ E.eval ![T] ↔ ∃ x ∈ T, z = ⟨x,x⟩ₖ := by
  obtain ⟨F,hF⟩ := exists_godelBoundedSubsetExpr (V := V)
    identityRowFormula identityRowFormula_bounded
  let σ : Fin 1 → GodelExpr (Fin 1) := ![.prod (.var 0) (.var 0)]
  refine ⟨F.subst σ,?_⟩
  intro T z
  have hValues : (fun i ↦ (σ i).eval ![T]) = ![T ×ˢ T] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [GodelExpr.eval_subst,hValues,hF (T ×ˢ T) ![] z,eval_identityRowFormula]
  constructor
  · rintro ⟨hz,x,rfl⟩
    exact ⟨x,(kpair_mem_iff.mp hz).1,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨kpair_mem_iff.mpr ⟨hx,hx⟩,x,rfl⟩

/-- Advance either projection of a pair-valued relation. False selects
the left coordinate and true the right coordinate. Arbitrary raw input
rows are filtered by genuine bounded Kuratowski-pair tests. -/
theorem exists_godelAdvanceExpr (right : Bool) :
    ∃ E : GodelExpr (Fin 1), ∀ R z : V,
      z ∈ E.eval ![R] ↔
        ∃ x a b : V, ⟨x,⟨a,b⟩ₖ⟩ₖ ∈ R ∧ z = ⟨x,if right then b else a⟩ₖ := by
  obtain ⟨F,hF⟩ := exists_godelBoundedSubsetExpr (V := V)
    (advanceRowFormula right) (advanceRowFormula_bounded right)
  let B : GodelExpr (Fin 1) :=
    .prod (.domain (.var 0)) (.sUnion (.sUnion (GodelExpr.range (.var 0))))
  let σ : Fin 2 → GodelExpr (Fin 1) := ![B,.var 0]
  refine ⟨F.subst σ,?_⟩
  intro R z
  have hValues : (fun i ↦ (σ i).eval ![R]) = (domain R ×ˢ ⋃ˢ ⋃ˢ range R) :> ![R] := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    simp [σ,B,GodelExpr.eval,GodelExpr.range]
  rw [GodelExpr.eval_subst,hValues,hF _ ![R] z,eval_advanceRowFormula]
  constructor
  · exact And.right
  · rintro ⟨x,a,b,hRow,rfl⟩
    refine ⟨kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hRow,?_⟩,x,a,b,hRow,rfl⟩
    have hParts := pair_components_mem_doubleUnion hRow
    cases right
    · exact hParts.1
    · exact hParts.2

/-- Atomic equality or membership of two relation values, restricted to
the supplied input carrier. No functionality assumption is imposed on
either relation; the existential-value reading is exact. -/
theorem exists_godelAtomicSieveExpr (r : Language.Set.Rel 2) :
    ∃ E : GodelExpr (Fin 3), ∀ T R S t : V,
      t ∈ E.eval ![T,R,S] ↔ t ∈ T ∧
        ∃ x y : V, ⟨t,x⟩ₖ ∈ R ∧ ⟨t,y⟩ₖ ∈ S ∧ (standardStructure V).rel r ![x,y] := by
  obtain ⟨E,hE⟩ := exists_godelBoundedSubsetExpr (V := V)
    (atomicSieveFormula r) (atomicSieveFormula_bounded r)
  refine ⟨E,?_⟩
  intro T R S t
  exact (hE T ![R,S] t).trans (and_congr Iff.rfl (eval_atomicSieveFormula r t R S))

/-- A fixed slice template. Its only inputs are the raw relation and the
slice parameter, and every output is an actual second coordinate. -/
theorem exists_godelSliceExpr :
    ∃ E : GodelExpr (Fin 2), ∀ R t x : V,
      x ∈ E.eval ![R,t] ↔ ⟨t,x⟩ₖ ∈ R := by
  obtain ⟨F,hF⟩ := exists_godelBoundedSubsetExpr (V := V)
    sliceRowFormula sliceRowFormula_bounded
  let σ : Fin 3 → GodelExpr (Fin 2) := ![GodelExpr.range (.var 0),.var 0,.var 1]
  refine ⟨F.subst σ,?_⟩
  intro R t x
  have hValues : (fun i ↦ (σ i).eval ![R,t]) = range R :> ![R,t] := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
    simp [σ,GodelExpr.eval,GodelExpr.range]
  rw [GodelExpr.eval_subst,hValues,hF (range R) ![R,t] x,eval_sliceRowFormula]
  exact ⟨And.right,fun h ↦ ⟨mem_range_of_kpair_mem h,h⟩⟩

noncomputable def godelIdentityExpr : GodelExpr (Fin 1) :=
  Classical.choose (exists_godelIdentityExpr (V := V))

theorem mem_eval_godelIdentityExpr (T z : V) :
    z ∈ (godelIdentityExpr (V := V)).eval ![T] ↔ ∃ x ∈ T, z = ⟨x,x⟩ₖ :=
  Classical.choose_spec (exists_godelIdentityExpr (V := V)) T z

noncomputable def godelAdvanceExpr (right : Bool) : GodelExpr (Fin 1) :=
  Classical.choose (exists_godelAdvanceExpr (V := V) right)

theorem mem_eval_godelAdvanceExpr (right : Bool) (R z : V) :
    z ∈ (godelAdvanceExpr (V := V) right).eval ![R] ↔
      ∃ x a b : V, ⟨x,⟨a,b⟩ₖ⟩ₖ ∈ R ∧ z = ⟨x,if right then b else a⟩ₖ :=
  Classical.choose_spec (exists_godelAdvanceExpr (V := V) right) R z

noncomputable def godelAtomicSieveExpr (r : Language.Set.Rel 2) : GodelExpr (Fin 3) :=
  Classical.choose (exists_godelAtomicSieveExpr (V := V) r)

theorem mem_eval_godelAtomicSieveExpr (r : Language.Set.Rel 2) (T R S t : V) :
    t ∈ (godelAtomicSieveExpr (V := V) r).eval ![T,R,S] ↔ t ∈ T ∧
      ∃ x y : V, ⟨t,x⟩ₖ ∈ R ∧ ⟨t,y⟩ₖ ∈ S ∧ (standardStructure V).rel r ![x,y] :=
  Classical.choose_spec (exists_godelAtomicSieveExpr (V := V) r) T R S t

noncomputable def godelSliceExpr : GodelExpr (Fin 2) :=
  Classical.choose (exists_godelSliceExpr (V := V))

theorem mem_eval_godelSliceExpr (R t x : V) :
    x ∈ (godelSliceExpr (V := V)).eval ![R,t] ↔ ⟨t,x⟩ₖ ∈ R :=
  Classical.choose_spec (exists_godelSliceExpr (V := V)) R t x

end LO.FirstOrder.SetTheory
