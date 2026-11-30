module

public import Foundation.FirstOrder.SetTheory.InternalSetPartialTruthStep
public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflectionSentence
public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicReflectionSentences

@[expose] public section
namespace LO.FirstOrder.SetTheory

local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- The argument convention is tag, free assignment, bound assignment, code;
the rank tag instead reads its last two arguments as the same ordinal. -/
def rankTaggedHole : Semisentence S₄ 4 := .rel (Language.singleSetRelationSymbol 4) ![#0,#1,#2,#3]

def rankTaggedTruth : Semisentence S₄ 3 :=
  let Z := isEmpty.lMap ι
  “ε v p. ∃ z, !Z z ∧ !rankTaggedHole z ε v p”

def rankTaggedRank : Semisentence S₄ 2 :=
  let O := (SetCodeExpr.nat 1).name.lMap ι
  “ε a. ∃ o, !O o ∧ !rankTaggedHole o ε a a”

/-- The free assignment ε is preserved even when a constructible
quantifier witness is prepended to the bound assignment. -/
def rankTaggedTruthStep : Semisentence S₄ 3 :=
  let R := internalSetRel.dfn.lMap ι
  let N := internalSetNRel.dfn.lMap ι
  let T := internalSetVerum.dfn.lMap ι
  let A := internalSetAnd.dfn.lMap ι
  let O := internalSetOr.dfn.lMap ι
  let U := internalSetAll.dfn.lMap ι
  let S := internalSetExs.dfn.lMap ι
  let AT := InternalSetAtomicTruth.dfn.lMap ι
  let C := isConstructibleFormula.lMap ι
  let P := internalSetIntrinsicPrepend.dfn.lMap ι
  “ε v p.
    (∃ r t u, !R p r t u ∧ !AT ε v r t u) ∨
    (∃ r t u, !N p r t u ∧ ¬ !AT ε v r t u) ∨
    !T p ∨
    (∃ a b, !A p a b ∧ !rankTaggedTruth ε v a ∧ !rankTaggedTruth ε v b) ∨
    (∃ a b, !O p a b ∧ (!rankTaggedTruth ε v a ∨ !rankTaggedTruth ε v b)) ∨
    (∃ a, !U p a ∧ ∀ w, !C w → ∃ q, !P q w v ∧ !rankTaggedTruth ε q a) ∨
    (∃ a, !S p a ∧ ∃ w, !C w ∧ ∃ q, !P q w v ∧ !rankTaggedTruth ε q a)”

def constructibleRankTaggedStep : Semisentence S₄ 4 :=
  let Z := isEmpty.lMap ι
  let O := (SetCodeExpr.nat 1).name.lMap ι
  let S := succ.dfn.lMap ι
  “t ε v p. (!Z t ∧ !rankTaggedTruthStep ε v p) ∨ (!O t ∧ ∃ a, !rankTaggedRank ε a ∧ !S v a)”

def constructibleRankTaggedSeedPure : Semisentence ℒₛₑₜ 4 :=
  “t ε v p. !((SetCodeExpr.nat 1).name) t ∧ !isEmpty v”

def constructibleRankTaggedSeed : Semisentence S₄ 4 :=
  constructibleRankTaggedSeedPure.lMap ι

def rankTaggedBelow : Semisentence ℒₛₑₜ 2 := f“p a. !rank.dfn p ∈ a”

def constructibleRankTaggedGood : Sentence S₄ :=
  let O := IsOrdinal.dfn.lMap ι
  let Eq := (“x y. x = y” : Semisentence ℒₛₑₜ 2).lMap ι
  let B := rankTaggedBelow.lMap ι
  “∀ ε, (∃ a, !rankTaggedRank ε a ∧ ∀ b, !rankTaggedRank ε b → !Eq b a) ∧
    ∀ a, !rankTaggedRank ε a → !O a ∧
      ∀ v p, !B p a → (!rankTaggedTruth ε v p ↔ !rankTaggedTruthStep ε v p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The assertion tracked by the rank-tagged program. The rank does not
depend on the bound assignment or on the formula being tested. -/
def NativeRankTaggedGood (P : (Fin 4 → V) → Prop) : Prop :=
  ∀ ε : V, (∃! a : V, P ![1,ε,a,a]) ∧ ∀ a : V, P ![1,ε,a,a] →
    IsOrdinal a ∧ NativePartialTruthCoherent IsConstructible ε (fun v p ↦ P ![0,ε,v,p]) a

def nativeRankTaggedStep (P : (Fin 4 → V) → Prop) (e : Fin 4 → V) : Prop :=
  (e 0 = 0 ∧ nativePartialTruthStep IsConstructible (e 1) (fun v p ↦ P ![0,e 1,v,p]) (e 2) (e 3)) ∨
    (e 0 = 1 ∧ ∃ a : V, P ![1,e 1,a,a] ∧ e 2 = succ a)

@[simp] theorem nativeRankTaggedStep_truth (P : (Fin 4 → V) → Prop) (ε v p : V) :
    nativeRankTaggedStep P ![0,ε,v,p] ↔
      nativePartialTruthStep IsConstructible ε (fun w q ↦ P ![0,ε,w,q]) v p := by
  simp [nativeRankTaggedStep]

@[simp] theorem nativeRankTaggedStep_rank (P : (Fin 4 → V) → Prop) (ε v p : V) :
    nativeRankTaggedStep P ![1,ε,v,p] ↔ ∃ a : V, P ![1,ε,a,a] ∧ v = succ a := by
  simp [nativeRankTaggedStep]

theorem NativeRankTaggedGood.step {P : (Fin 4 → V) → Prop} (h : NativeRankTaggedGood P) :
    NativeRankTaggedGood (nativeRankTaggedStep P) := by
  intro ε
  obtain ⟨⟨a,ha,hu⟩,hgood⟩ := h ε
  obtain ⟨ho,hcoh⟩ := hgood a ha
  refine ⟨⟨succ a,(nativeRankTaggedStep_rank ..).mpr ⟨a,ha,rfl⟩,?_⟩,?_⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := (nativeRankTaggedStep_rank ..).mp hb
    rw [hu _ hc]
  · rintro b hb
    obtain ⟨c,hc,rfl⟩ := (nativeRankTaggedStep_rank ..).mp hb
    rw [hu _ hc]
    have hrs : (fun v p : V ↦ nativeRankTaggedStep P ![0,ε,v,p]) =
        nativePartialTruthStep IsConstructible ε (fun w q ↦ P ![0,ε,w,q]) :=
      funext₂ fun v p ↦ propext (nativeRankTaggedStep_truth P ε v p)
    rw [hrs]
    letI := ho
    exact ⟨IsOrdinal.succ,hcoh.succ ho⟩

theorem nativeRankTaggedGood_seed :
    NativeRankTaggedGood (fun e : Fin 4 → V ↦ e 0 = 1 ∧ e 2 = 0) := by
  intro ε
  refine ⟨⟨0,⟨rfl,rfl⟩,fun x hx ↦ hx.2⟩,?_⟩
  rintro a ⟨_,rfl⟩
  exact ⟨IsOrdinal.zero,fun _ _ h ↦ (not_mem_empty h).elim⟩

section Eval
variable (s : Structure S₄ V)
local notation "P" => s.rel (Language.singleSetRelationSymbol 4)

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem rankTaggedHole_defined :
    @Defined S₄ V s 4 (fun e ↦ P ![e 0,e 1,e 2,e 3]) rankTaggedHole := by
  refine ⟨fun e ↦ ?_⟩
  change s.rel _ _ ↔ _
  apply Eq.to_iff
  apply congrArg (s.rel (Language.singleSetRelationSymbol 4))
  exact Matrix.fun_eq_vec_four

variable (hr : s.lMap ι = standardStructure V)
include hr

omit [V ⊧ₘ* 𝗭𝗙] in
theorem rankTaggedTruth_defined :
    @Defined S₄ V s 3 (fun e ↦ P ![0,e 0,e 1,e 2]) rankTaggedTruth := by
  letI := s
  letI := rankTaggedHole_defined s
  exact ⟨fun e ↦ by simp [rankTaggedTruth,Semiformula.eval_lMap,hr,isEmpty_iff_eq_empty,zero_def]⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem rankTaggedRank_defined :
    @Defined S₄ V s 2 (fun e ↦ P ![1,e 0,e 1,e 1]) rankTaggedRank := by
  letI := s
  letI := rankTaggedHole_defined s
  exact ⟨fun e ↦ by simp [rankTaggedRank,Semiformula.eval_lMap,hr]⟩

private theorem rankTaggedTruthStep_defined :
    @Defined S₄ V s 3 (fun e ↦ nativePartialTruthStep IsConstructible (e 0)
      (fun v p ↦ P ![0,e 0,v,p]) (e 1) (e 2)) rankTaggedTruthStep := by
  letI := s
  letI := rankTaggedTruth_defined s hr
  exact ⟨fun e ↦ by simp [rankTaggedTruthStep,nativePartialTruthStep,Semiformula.eval_substs,
    Semiformula.eval_lMap,hr,eval_isConstructibleFormula]⟩

theorem eval_constructibleRankTaggedStep (e : Fin 4 → V) :
    Semiformula.Eval s e Empty.elim constructibleRankTaggedStep ↔ nativeRankTaggedStep P e := by
  letI := s
  letI := rankTaggedTruthStep_defined s hr
  letI := rankTaggedRank_defined s hr
  simp [constructibleRankTaggedStep,nativeRankTaggedStep,Semiformula.eval_lMap,hr,
    isEmpty_iff_eq_empty,zero_def]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_constructibleRankTaggedSeed (e : Fin 4 → V) :
    Semiformula.Eval s e Empty.elim constructibleRankTaggedSeed ↔ e 0 = 1 ∧ e 2 = 0 := by
  rw [constructibleRankTaggedSeed,Semiformula.eval_lMap,hr]
  simp [constructibleRankTaggedSeedPure,isEmpty_iff_eq_empty,zero_def]

theorem eval_constructibleRankTaggedGood :
    Semiformula.Eval s ![] Empty.elim constructibleRankTaggedGood ↔ NativeRankTaggedGood P := by
  letI := s
  letI := rankTaggedTruth_defined s hr
  letI := rankTaggedTruthStep_defined s hr
  letI := rankTaggedRank_defined s hr
  have hBelow (e : Fin 2 → V) : Semiformula.Evalbm V e rankTaggedBelow ↔ rank (e 0) ∈ e 1 := by
    simp [rankTaggedBelow]
  simp [constructibleRankTaggedGood,NativeRankTaggedGood,NativePartialTruthCoherent,ExistsUnique,
    Semiformula.eval_lMap,hr,hBelow]

end Eval

end LO.FirstOrder.SetTheory
