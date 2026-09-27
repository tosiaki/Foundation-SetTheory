# Asymmetric pair partition theorem

Theorem, under AC: for every infinite cardinal kappa,

    kappa -> (kappa, omega)^2.

`IsTwoColorPairPartition X R B` describes two disjoint labeled color
classes covering `[X]^2`; either class is allowed to be empty.
`HasAsymmetricPairPartitionRelation X mu nu` requires a first-color
homogeneous subset of exact size mu or a second-color homogeneous
subset of exact size nu.

The complete theorem is `HasChoice.asymmetric_pair_partition` in
`DushnikMiller.lean`. It takes an infinite-cardinal hypothesis and explicit
object-level AC, with no regularity or GCH assumption.
`HasChoice.asymmetric_pair_partition_of_infinite` gives the formulation
for any infinite set X, with a first-color subset equinumerous with X or
a countably infinite second-color subset.

## Proof structure

`AsymmetricPairPartition.lean` defines forward second-color neighborhoods
and proves the dense/sparse dichotomy:

- If every subset of kappa of size kappa contains a point with kappa many
  forward second-color neighbors in that subset, there is a second-color
  homogeneous subset of exact size omega.
- Otherwise there is a subset A of exact size kappa in which every point
  has fewer than kappa forward second-color neighbors.

The first branch uses an internally defined choice function and omega
iteration of nested reservoirs. The chosen points are strictly increasing,
so the resulting range has exact size omega. Every later point remains
in the forward neighborhood of every earlier point.

The public theorem for this reduction is
`omega_homogeneous_or_small_forward_neighborhoods`.
Reusable helpers transfer ordered-pair homogeneity to a sequence range
and show that a membership-increasing ordinal sequence is injective.

`RegularPairPartition.lean` completes the theorem for every infinite regular
cardinal, with public entry point
`HasChoice.asymmetric_pair_partition_of_regular`. The sparse branch chooses
each new point outside the union of all earlier initial segments and
second-color forward neighborhoods. This union has size below kappa;
the original reservoir has exact size kappa, so a new point always exists.
The resulting injection has length kappa and its range is first-color
homogeneous.

The small-union estimate includes omega (finite unions of finite sets).
The explicit corollaries `HasChoice.asymmetric_pair_partition_omega` and
`HasChoice.asymmetric_pair_partition_successor` discharge regularity for
the countable and infinite successor-cardinal cases, respectively.

`FreshOrdinalSequence.lean` now provides `exists_fresh_cardinal_sequence`
for any cardinal length. Its former successor-length theorem remains
available under its original name and type as a specialization.

`AsymmetricPairTransport.lean` supplies
`HasAsymmetricPairPartitionRelation.of_cardLE`: the relation transfers
along an injection of the ambient set. Its `cardEQ_iff` consequence makes
cardinality invariance explicit. This transport needs no additional AC
assumption and applies in particular to the arbitrary sets used as blocks
in the singular-cardinal construction.

## Singular-cardinal case

`SingularPairPartition.lean` completes the sparse branch at singular kappa.
For each point x of the reservoir A, its forbidden set consists of the
ordinals at most x and its forward second-color neighbors in A. This set
has size below kappa. A later point outside it is greater than x and
forms a first-color pair with x.

The construction uses these reusable results:

1. `HasChoice.sUnion_cardLT_of_lt_cofinality`: fewer than cf(kappa) sets,
   each of size below kappa, have union of size below kappa.
2. `HasChoice.thin_regular_block_small_union`: if a block has regular
   size mu with cf(kappa) < mu < kappa, thin it to the same size so that
   the union of its assigned small sets remains below kappa. A cofinal
   sequence indexes bounds for the assigned sizes, and regular-cardinal
   pigeonhole gives one uniform bound on a full-sized subblock.
3. `exists_large_small_forbidden_pair_block`: outside any prescribed
   small set, find an arbitrarily large first-color homogeneous block
   with a small total forbidden set, provided there is no countable
   second-color homogeneous set. This applies the regular theorem at
   an appropriate successor cardinal below kappa, then thins its block.
4. `exists_bounded_ordinal_recursion`: carry out the block recursion for
   cf(kappa) stages. Each block avoids the forbidden sets of all earlier
   blocks. Their union is still small at each intermediate stage by (1).

Block sizes dominate a cofinal cardinal family below kappa. Thus their
union has size exactly kappa. Pairs within one block are first-color by
construction; pairs from different blocks are first-color by avoidance.
Choosing later blocks outside the accumulated forbidden sets directly
replaces the preliminary spacing-and-deletion step. The regular theorem
supplies all the blocks, so no induction assumption for smaller singular
cardinals is needed.

The public singular entry point is
`HasChoice.asymmetric_pair_partition_of_singular`. `DushnikMiller.lean`
then splits arbitrary infinite cardinals into regular and singular cases.

AC is explicit in the internal selection theorem. No GCH assumption is
used.

## Validation

The asymmetric pair modules and generalized fresh-choice recursion passed
isolated Lean compilation without warnings. Axiom audits of the dense/sparse
reduction, the regular theorem and both corollaries, the union/extension
lemmas, the transport theorems, and both fresh-choice entry points report
only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
Transport examples for arbitrary countable and successor-sized sets also
compile. The public imports are in `Foundation.lean`.

After generalizing the shared recursion, `EndHomogeneousSequence.lean`,
`FinitePartitionTransfer.lean`, and `FiniteBethPartition.lean` were also
recompiled successfully as regression checks.

The six singular-case/completion modules (`CofinalitySmallUnions`,
`SingularBlockThinning`, `BoundedOrdinalRecursion`, `SingularPairBlocks`,
`SingularPairPartition`, and `DushnikMiller`) also passed isolated
compilation without warnings. The final audit covers their key helper
theorems, the singular theorem, the all-infinite-cardinals theorem, and
the arbitrary-infinite-set theorem; each reports only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. Literal labeled
two-color examples and the countable specialization compile as well.

A full-project build was not run.
