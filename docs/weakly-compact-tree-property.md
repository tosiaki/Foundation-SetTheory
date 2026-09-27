# Weak compactness and the tree property

`IsWeaklyCompact.hasTreeProperty` proves the theorem under explicit
`HasChoice V`. `IsWeaklyCompact.exists_large_tree_chain` is the direct
tree-level corollary.

## Conventions

`IsCardinalTree R T kappa` means that kappa is a cardinal, R is a set-tree
order on T, the height spectrum is exactly kappa, and every level indexed
below kappa has cardinality strictly below kappa. In particular there is no
level at kappa itself. No normality, unique root, or limit separation is
assumed. `HasTreeProperty kappa` asks for a chain equipotent with kappa in
every such tree.

## Cardinal bounds and large cones

Under explicit AC, `IsCardinalTree.carrier_cardEQ` proves that an infinite
kappa-tree has carrier size kappa. This bound does not require regularity.
For regular uncountable kappa, `belowHeight_small` proves that the nodes
strictly below any fixed height below kappa form a set of size below kappa.
Weak compactness transfers its pair partition relation to the carrier.

Given any H contained in the carrier with size kappa, `treeConeWithin R H x`
is the set of members of H extending x. `largeTreeCones R T H kappa` consists
of nodes with kappa many such extensions. Regularity proves that this set
meets every level: otherwise the small initial part and fewer than kappa
small cones would cover H. Consequently `largeCones_cardEQ` proves that
there are kappa many large-cone nodes.

`IsWeaklyCompact.tree_chain_of_largeCones_comparable` finishes the chain
construction once comparability of these nodes has been established.

## Cone comparison and coloring

`TreeConeComparison` handles arbitrary trees, including distinct limit-level
nodes with equal strict predecessors. Incomparable nodes have unique first
splitting ancestors u and v with equal predecessor sets. Given any injection
e of the carrier into kappa, `TreeConeLT` compares e(u) and e(v). This relation
is asymmetric and is preserved under extensions in the two cones. It is
only used on incomparable nodes; no full linear-order construction is needed.

`treeConeAgreementPairs` colors a pair by whether its increasing order of
e-codes agrees with `TreeConeLT`. Every large cone has codes unbounded in
kappa, since each bounded initial segment of kappa has smaller cardinality.
For two incomparable large cones, choose three nodes with increasing codes,
alternating between the cones. The first pair has the agreement color and
the second does not. Thus `treeConeAgreementPairs_splits` rules out two
incomparable large cones over a homogeneous H. Weak compactness supplies H,
and the previously established large-cone cardinality yields the chain.

This follows the proposed alternating-three-nodes proof, while avoiding an
unneeded level-compatible well-order and full lexicographic transitivity.

Validation uses isolated module compilation and `WeaklyCompactTreeAudit.lean`,
not a full-project build.
