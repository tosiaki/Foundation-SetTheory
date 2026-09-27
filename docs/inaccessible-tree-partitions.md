# Small-color partitions from the inaccessible tree property

## Theorems

Under explicit AC, `IsInaccessible.partitionRelation_pairs_of_treeProperty`
proves `HasPartitionRelation kappa kappa 2 nu` for every nu of cardinality
below kappa. `homogeneous_pair_block_of_treeProperty` gives the literal
partition statement. `isWeaklyCompact_of_treeProperty` yields weak compactness,
and `isWeaklyCompact_iff_inaccessible_treeProperty` combines this with the
previous direction into the full equivalence.

## Coloring tree

For a coloring c of pairs from kappa into a small set C, level alpha consists
of functions on alpha of the form gamma |-> c({gamma,beta}), where beta is
in kappa and alpha is a subset of beta. Every level is nonempty (take
beta = alpha), and restriction to an earlier ordinal remains in its level.
This replaces the nested fresh-node search with the complete family of
realized initial color profiles.

`IsStrongLimitCardinal.small_power` extends the existing cardinal-base power
bound to arbitrary small sets under AC. Thus each profile level, contained
in C^alpha, has size below kappa.

`IsPrefixClosedFunctionFamily` supplies a reusable tree theorem for
restriction-closed families of functions with ordinal domains. Under
inclusion, a node's strict predecessors are exactly its proper restrictions,
and its height is its domain.

`pairColorNodes_isCardinalTree` establishes that these profiles form a
kappa-tree. `HasTreeProperty.pairColor_chain` then gives a chain of size
kappa. This stage requires strong limit and the tree property; regularity
is used in the extraction.

## Homogeneous-set extraction

`PairColorBranch` proves that the chain's domains are unbounded: a bounded
chain would lie in a small initial part of the tree. Its union is a coherent
profile on all of kappa, with each initial restriction realized by some beta
at or above its length.

`PairProfileHomogeneity` bounds each small set of previous choices using
regularity, realizes the profile beyond that bound, and applies fresh
cardinal recursion. The color of a pair of sequence values depends only on
its earlier sequence index. The regular-cardinal pigeonhole theorem makes
that color constant on kappa many indices; their injective image is the
desired homogeneous set. Both labeled colorings (allowing unused colors)
and literal partitions into nonempty blocks are covered.

Validation is isolated module compilation and `InaccessiblePartitionAudit.lean`,
not a full-project build.
