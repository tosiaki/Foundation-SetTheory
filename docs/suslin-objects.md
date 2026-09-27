# Trees, normal trees, and Suslin lines

All objects use internal set-coded carriers and relations. The definitions
and initial API are in ZF; no object-level choice hypothesis is needed.
Countability means an injection into omega, including finite and empty sets.

## Trees

`IsSetTree R T` uses the existing reflexive `IsPartialOrderOn R T`.
`treeStrictOrder R T` removes the identity relation, and
`treePredecessors R T x` consists of strict predecessors of x. The induced
strict relation on this set must well-order it.

- `treeNodeHeight R T x` is the predecessor order type. The totalized
  order-type function has a fallback outside well-orders; `nodeHeight_spec`
  ensures it has the intended ordinal/isomorphism specification for nodes
  of a tree.
- `treeLevel R T alpha` is the set of nodes of height alpha.
- `treeHeightSpectrum R T` is the set of realized node heights.
- `treePredecessorHeightSup R T` is the supremum of those heights, exactly
  as in the requested Suslin condition. It is not defined as the supremum
  of their successors, which differs for trees with a last level.
- `IsTreeAntichain R T A` requires distinct members of A to be incomparable.

`IsSuslinTree R T` requires a tree, predecessor-height supremum omega_1
(represented by `hartogs omega`), and countability of every chain and every
antichain. It uses all chains, not just maximal chains.

## Normality

`IsNormalTree R T` packages a tree and five individually definable clauses:

1. `HasUniqueTreeRoot`: exactly one node has no strict predecessors.
2. `HasCountableTreeLevels`: every level injects into omega.
3. `HasInfiniteTreeSplitting`: at least omega many immediate successors
   of every nonmaximal node. Immediate means strict extension with no
   intermediate node; the node itself is excluded.
4. `HasTreeLevelExtensions`: each node extends to every higher level
   that occurs in the tree. This uses the realized-height spectrum,
   rather than a separate least-missing-level construction.
5. `HasTreeLimitSeparation`: at a nonzero limit height, equality of
   predecessor sets forces equality of nodes.

This is the requested infinitely splitting convention. No Suslin
condition or fixed height is implicitly imposed on a normal tree.

## Lines and their topology

Line relations are strict, unlike the reflexive tree relation.
`orderLowerRay`, `orderUpperRay`, and `orderOpenInterval` provide the
set-coded rays and intervals. `orderRaySubbasis` consists of the rays
plus the whole carrier. Adding the carrier does not change the generated
topology and makes the subbasis cover even empty or singleton carriers.
`orderTopology` and `orderSpace` use the existing subbasis construction;
the resulting set-coded space is proved to be a topological space.

`IsDenselyOrderedOn R X` requires a strict linear order with a point
strictly between any ordered pair. `IsOrderDenseSubset R X D` says that
D is a subset of X meeting every such interval.

`IsSuslinLine R X` requires dense order, countability of every pairwise
disjoint family of nonempty open intervals, and no countable
`IsOrderDenseSubset`. This follows the requested convention and does not
add Dedekind completeness or a no-endpoints condition.

`IsDense.orderDenseSubset` proves that topological density in this order
topology implies between-points density for a dense order. Consequently
`IsSuslinLine.no_countable_topologically_dense_subset` proves that a
Suslin line has no countable dense subset of its order topology. A full
converse density-characterization theorem is not part of this addition.

## Validation

`SetTrees.lean`, `OrderTopology.lean`, and `SuslinLine.lean` passed isolated
Lean compilation without warnings. Definability tests cover all three
main predicates and the height/topology functions. The strict-predecessor,
normality-clause, and nonseparability examples compile. Axiom audits of
the height specifications, clause accessors, topology construction, and
density lemmas report only `propext`, `Classical.choice`, and `Quot.sound`,
with no `sorryAx`. These are Lean metatheory axioms, not an object-level
AC hypothesis. The modules are publicly imported by `Foundation.lean`.

A full-project build was not run.

## Normalization frontier

`TreeRestrictions.lean` proves that restricting the reflexive order to any
subset gives a tree. Chains and antichains in the restriction are chains
and antichains in the original tree. Thus `restriction_of_heightSup`
reduces preservation of the Suslin property to preservation of the
omega_1 height supremum.

`IsDownwardClosedTreeSubset` specifies a subset containing every strict
predecessor of every one of its nodes. Such restrictions preserve the
predecessor sets, predecessor orders, and node heights exactly. Arbitrary
restrictions do not necessarily preserve heights.

`SuslinTreePruning.lean` defines `treeUpperCone` (including its base node)
and `treeUncountableCore`, the nodes whose upper cones do not inject into
omega. The core is downward closed and is a tree under the restricted
order. Its node heights are unchanged, and it inherits the original
Suslin tree's countable-chain and countable-antichain bounds. These facts
are proved in ZF without an object-level choice hypothesis.

Taking the full upper cone of a node also gives a tree with that node as
its unique root. This is the precise rooting operation; simply removing
the other roots is not sufficient.

### Completed first normalization stage

`TreeHeights.lean` proves that predecessors form a chain, strict
predecessors have strictly smaller heights, and each smaller height is
realized by exactly one predecessor. Levels are antichains; consequently
all levels and all node heights of a Suslin tree are countable. These
lemmas are in ZF.

Under an explicit `HasChoice V` hypothesis, `SuslinTreeCore.lean` proves
that the nodes deleted by uncountable-core pruning are countable. More
generally, any collection of nodes whose upper cones are countable is
countable: its minimal elements form an antichain, and their countable
upper cones cover the collection. This uses AC for the countable union
bound. Countable collections of nodes also have countably bounded heights.

`SuslinTreePruned.lean` proves:

- `IsSuslinTree.restriction_of_countable_complement`: a downward-closed
  subtree with countable complement retains height omega_1 and is Suslin.
- `IsSuslinTree.uncountableCore_isSuslinTree`: the uncountable core is
  therefore a Suslin tree under its induced order.
- `IsSuslinTree.uncountableCore_levelExtensions`: each retained node
  extends to every higher occupied level. Its retained upper cone is
  uncountable, hence cannot be confined to countably many levels; the
  unique predecessor at the requested height gives the extension.
- `IsSuslinTree.uncountableCore_incomparableExtensions`: every retained
  node has two incomparable retained extensions. This does not yet
  assert that they are immediate successors.
- `IsSuslinTree.exists_pruned_subtree`: packages the downward-closed
  Suslin subtree, countable complement, countable levels, and level
  extensions.

### Shared-chain construction

The second stage uses a uniform representation of the requested shared
predecessor nodes, rather than explicit tagged insertions. `treeCutCarrier`
consists of bounded downward-closed chains of original nodes;
`treeCutOrder` is inclusion. `TreeCuts.lean` proves every such cut is
either an open predecessor chain or a closed predecessor chain
(`treeClosedPredecessors`, including the original node itself). Thus the
construction adds no other kinds of cuts. Equal open chains are literally
the same new node. Closed chains retain all original nodes injectively,
with the original order exactly recovered by inclusion.

`TreeCutOrder.lean` proves this is a tree. Its predecessors below a cut C
are order-isomorphic to the original nodes of C, via the map taking a
node to its open predecessor chain. For a nonempty original tree the
empty chain is the unique root, automatically joining all original roots.

`TreeCutSeparation.lean` proves each closed chain lies immediately above
its open chain. Consequently, a limit-height cut is the union of its
predecessors and is uniquely determined by them. These structural facts
are in ZF. The reusable `OrderIsoWellOrder` and `TreeImmediateHeights`
modules supply well-order transport and the fact that an immediate
successor cannot have limit height.

Under explicit AC, `TreeCutCountability.lean` proves chains and
antichains of cuts are countable when the original tree is Suslin. A
chain's union is an original chain; its proper cuts are determined by
their first omitted nodes, with at most one additional final cut. For an
antichain, choosing original witnesses for the open/closed chains gives
an injection into an original antichain.

`SuslinTreeCuts.lean` proves open chains retain their original heights,
the cut tree retains height omega_1 and is Suslin, and higher-level
extensions are preserved. The combined theorem
`IsSuslinTree.exists_rooted_separated_substitute` first prunes and then
takes cuts, obtaining a Suslin tree with a unique root, countable levels,
all higher-level extensions, and limit-level separation.

### Final stage: infinite splitting by level thinning

`SuslinInfiniteAntichain.lean` applies the previously proved
Erdos--Dushnik--Miller theorem to comparability. Every uncountable subset
of a Suslin tree contains a countably infinite antichain. A Suslin tree
with higher-level extensions has uncountable upper cones at every node.

`SuslinBranchingLevels.lean` defines `treeLevelAbove` and proves that an
antichain injects into any higher level to which all its nodes extend.
Countable height bounds therefore give, for each node, a threshold above
which every level has infinitely many extensions of that node. Since a
level is countable, one threshold works simultaneously for all its nodes.

`SuslinSplittingSequence.lean` chooses an internal function of these
uniform thresholds. Its ordinal closure points form a club containing
zero. The normal enumeration f of this club starts at zero and has
`HasInfiniteTreeLevelGaps`: between any two selected levels, each node
on the earlier one has infinitely many extensions on the later one.
This reuses the closure-point theorem rather than a separate recursion.

`TreeSelectedLevels.lean` defines the restriction to nodes whose old
heights lie in the range of f. It proves that a node of old height f(i)
has new height i. `SuslinLevelThinning.lean` then preserves Suslinness,
the unique root, and higher-level extensions; the infinitely many
extensions at f(i+1) are immediate successors in the restricted tree.

`TreeThinningSeparation.lean` proves preservation of limit separation.
Continuity of f ensures that retained predecessors are cofinal among
all original predecessors at a limit level. Equality of retained
predecessor sets consequently recovers equality of the original sets.

`NormalSuslinTree.lean` combines all stages:

- `IsSuslinTree.exists_normal`: under explicit `HasChoice V`, every
  Suslin tree has a replacement that is both Suslin and normal, with
  the requested infinitely-many-immediate-successors convention.
- `exists_normal_suslinTree_iff`: under AC, existence of a Suslin tree
  is equivalent to existence of a normal Suslin tree.

The full normalization statement is therefore established,
not just a conditional thinning lemma. The shared-chain
tree itself is still not asserted to split infinitely; that property
comes from the final level restriction.

The original restriction and pruning modules passed isolated compilation (with non-fatal style and
unused-section-variable warnings). The normalization development does
not add axioms or placeholders. The focused pruning audit checks the
restriction, height preservation, core, and rooting lemmas as well as
definability and a height-preservation example; it passed, with only
`propext`, `Classical.choice`, and `Quot.sound` and no `sorryAx` in all ten
audited lemmas. No full-project build was run for this increment.

The subsequent `TreeHeights`, `SuslinTreeCore`, and `SuslinTreePruned`
modules also passed isolated compilation. `SuslinPrunedAudit.lean`
checked fourteen lemmas, the minimal-element function's definability,
and examples of core Suslinness and level extensions. All fourteen
axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`,
with no `sorryAx`. The counting and pruning theorems explicitly require
object-level AC, unlike the height lemmas. No full-project build was run.

The seven shared-chain modules (`OrderIsoWellOrder`, `TreeCuts`,
`TreeCutOrder`, `TreeImmediateHeights`, `TreeCutSeparation`,
`TreeCutCountability`, and `SuslinTreeCuts`) passed isolated compilation.
Some foundational lemmas have non-fatal unused-variable/style warnings.
`SuslinTreeCutsAudit.lean` checked seventeen lemmas, three definability
instances, the ZF limit-separation example, and the combined AC theorem.
All seventeen axiom reports contain only `propext`, `Classical.choice`,
and `Quot.sound`, with no `sorryAx`. No full-project build was run.

The final seven modules (`SuslinInfiniteAntichain`, `SuslinBranchingLevels`,
`SuslinSplittingSequence`, `TreeSelectedLevels`, `SuslinLevelThinning`,
`TreeThinningSeparation`, and `NormalSuslinTree`) passed isolated compilation.
There are non-fatal unused-section-variable warnings in some auxiliary
lemmas. `NormalSuslinTreeAudit.lean` passed sixteen axiom audits, three
definability checks, and examples for the final theorem, its existence
equivalence, and extraction of infinite immediate splitting. All sixteen
reports contain only `propext`, `Classical.choice`, and `Quot.sound`, with
no `sorryAx`. The final theorem explicitly assumes object-level AC.
The modules are publicly imported by `Foundation.lean`; no full-project
build was run.

## Suslin line/tree equivalence: interval-construction groundwork

`SuslinIntervals.lean` defines closed intervals in a strict linear order,
with definability and endpoint membership. It proves that a closed interval
meeting another closed interval while avoiding both of the latter's endpoints
is contained in the latter's open interior. This supplies the nesting
invariant for the proposed reverse-inclusion tree.

`IsSuslinLine.exists_open_gap` and `IsSuslinLine.exists_closed_gap` show that
any countable subset of a Suslin line can be avoided by an open interval and
by a nonsingleton closed interval, respectively. These lemmas do not assume
object-level AC. The choices should be made globally in the line: an
arbitrary starting interval need not itself be nonseparable. The resulting
tree may initially have several roots; the existing normalization theorem
can subsequently supply a normal rooted tree.

The forward and reverse constructions, culminating in the equivalence,
are developed in the sections below.

The interval module passed isolated compilation (with two non-fatal
unused-section-variable warnings). `SuslinIntervalsAudit.lean` passed five
axiom checks and a definability check; the only reported axioms are
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
It is publicly imported by `Foundation.lean`. No full-project build was run.

## From a Suslin line to a Suslin tree

`RelationCardinality.lean` proves, under explicit object-level AC, that the
domain and range of any set-coded relation inject into that relation.
Consequently a countable family of endpoint pairs has countably many
endpoints. `SuslinIntervalSequence.lean` applies the existing fresh ordinal
recursion to choose omega-one distinct increasing endpoint pairs. The closed
interval at each index avoids the domain and range of all earlier pairs.
No initial interval is assumed to be nonseparable.

`SuslinIntervalNesting.lean` proves that meeting intervals are nested, with
the later one strictly inside the earlier one; a later interval cannot
contain an earlier one. `SuslinIntervalTree.lean` orders the ordinal indices
by reverse inclusion of their closed intervals. Its predecessors are
comparable, and every strict comparison advances the ordinal index.
`OrdinalIndexedTrees.lean` supplies the general criterion converting these
facts into well-ordered predecessor sets.

`CountableIntervalFamilies.lean` transfers the interval-ccc condition to
the indices of a disjoint family of nonempty open intervals.
`SuslinIntervalAntichains.lean` applies it to the interiors of incomparable
nodes. `CountableIncreasingFamilies.lean` proves that every ordinal-indexed
strictly increasing family in a dense ccc order is countable: intervals
between each point and its next point are nonempty and disjoint, and a
possible last point is handled by a singleton. `SuslinIntervalChains.lean`
applies this to the left endpoints along a tree chain.

`TreeSuslinCriterion.lean` proves that any uncountable tree with countable
chains and antichains has predecessor-height supremum omega-one. All node
heights are countable; a countable bound for them would make the whole tree
a countable union of countable levels, a contradiction.

`SuslinLineToTree.lean` combines these results:

- `IsSuslinLine.exists_suslinTree` produces a Suslin tree whose carrier is
  omega-one, assuming `HasChoice V`.
- `exists_suslinTree_of_exists_suslinLine` gives the forward existence
  implication.
- `IsSuslinLine.exists_normal_suslinTree` then applies the completed
  normalization theorem.

The reverse implication and final equivalence are established by the
branch-order construction described below.

All eleven new modules passed isolated compilation. The focused
`SuslinLineToTreeAudit.lean` passed twenty axiom checks, four definability
checks, and examples of the Suslin-tree and normal-Suslin-tree conclusions.
All axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`,
with no `sorryAx`. Some auxiliary lemmas have non-fatal unused-section-variable
warnings. All new modules are publicly imported by `Foundation.lean`;
no full-project build was run.

## Reverse direction: maximal branches and first disagreement

`MaximalChains.lean` defines inclusion-maximal chains and proves, under
`HasChoice V`, that every chain extends to a maximal chain. The Zorn upper
bound is the union of the inclusion-chain with the original chain adjoined,
so the construction also covers the empty inclusion-chain.

`TreeBranches.lean` defines the set `treeBranches R T` and the cone
`treeBranchCone R T x` of maximal branches through a node. Maximal branches
are downward closed, and every node lies on a branch under AC. Distinct
branches contain incompatible nodes. Branch cones are nonempty and reverse
the tree order; incomparable nodes have disjoint cones.

`SuslinBranchCones.lean` proves the converse disjointness criterion under AC
and transfers countability of antichains to disjoint branch-cone indices.
Every countable family of branches has countable union. A node at a height
strictly above that union supplies a nonempty branch cone disjoint from the
whole family. This is the nonseparability obstruction. The completed
construction below uses an open interval inside each cone; openness of
the entire cone is not needed for the existence theorem.

`NormalTreeBranches.lean` proves that higher-level extensions in a Suslin
tree give strict extensions of every node, and that maximal branches then
have no last node. A maximal branch is not assumed cofinal in the tree;
its countability is consistent with ending at a countable limit height
without an upper node.

`TreeBranchDivergence.lean` proves that distinct maximal branches have a
first disagreement consisting of distinct nodes with identical predecessor
sets. Maximality ensures that the other branch has a node at the first
missing height, so first disagreement cannot merely be one branch stopping.
`NormalBranchDivergence.lean` rules out height zero by uniqueness of the root
and limit height by limit separation. Its endpoint theorem,
`IsNormalTree.exists_sibling_branch_divergence`, supplies two distinct
immediate successors of one common node, one on each branch. These
divergence lemmas do not assume object-level AC.

The following stage supplies the dense successor orders, the lexicographic
branch order, and the final equivalence.

All six branch modules passed isolated compilation. `TreeBranchesAudit.lean`
passed twenty-two axiom checks, three definability checks, and examples for
branch existence, avoidance of countable branch families, and sibling
divergence. The axiom reports contain only `propext`, `Classical.choice`,
and `Quot.sound`, with no `sorryAx`. Some auxiliary declarations have
non-fatal unused-variable warnings. The modules are publicly imported by
`Foundation.lean`; no full-project build was run.

## Completed Suslin line/tree equivalence

`NormalSuccessorCardinality.lean` proves that immediate successors have
exactly successor height, so the immediate-successor set lies in a single
countable level. In a normal Suslin tree there are no maximal nodes, and
infinite splitting then makes every such set countably infinite.

`RationalOrderCopies.lean` pulls the rational order back along a bijection,
proving density and absence of endpoints. `TreeSuccessorOrders.lean`
uses explicit `HasChoice V` to choose one rational labeling of each
successor set, encoded together as a single internal function.

`TreeSiblingStructure.lean` proves uniqueness of immediate parents and
equality of predecessor sets for siblings. `TreeBranchLexicographic.lean`
defines `BranchLexLT` by comparing sibling nodes on the two branches, and
`treeBranchOrder` as the corresponding set-coded relation. Irreflexivity
uses uniqueness of a branch node at each height. Transitivity compares
the two splitting heights: the earlier split determines the comparison;
at equal heights, transitivity reduces to the chosen successor order.
Normal-tree first divergence supplies trichotomy.

`TreeBranchIntervals.lean` proves density by choosing an intermediate
sibling and extending it to a maximal branch. More strongly, every open
interval with ordered endpoints contains a nonempty branch cone. Branch
cones are order-convex, and every cone contains an open interval with
ordered endpoints (hence nonempty by density). This suffices for
nonseparability without a separate proof that cones are topologically open.

`BranchIntervalCountability.lean` selects a cone inside each interval of
a disjoint family. Their indexing nodes form an antichain, and the
selection is injective because each cone is nonempty. Thus the interval
family is countable. A countable order-dense branch family, meanwhile,
would have to meet an open interval inside the cone previously shown to
avoid it, a contradiction.

`SuslinTreeToLine.lean` now provides:

- `IsSuslinTree.branchOrder_isSuslinLine`, for a normal tree with chosen
  rational successor labels;
- `IsSuslinTree.exists_suslinLine`, applying normalization to an arbitrary
  Suslin tree;
- `exists_suslinLine_iff_exists_suslinTree`, the requested equivalence under
  explicit object-level AC.

The equivalence uses the project's dense-order/interval-ccc/nonseparable
definition of a Suslin line, without adding Dedekind completeness.

All eight final-stage modules passed isolated compilation. The focused
`SuslinEquivalenceAudit.lean` passed twenty-four axiom checks, six
definability checks, and examples for the explicit branch order, the
tree-to-line implication, and the final equivalence. All axiom reports
contain only `propext`, `Classical.choice`, and `Quot.sound`, with no
`sorryAx`. The rational-order helper module has non-fatal
unused-section-variable warnings. All modules are publicly imported by
`Foundation.lean`; no full-project build was run.
