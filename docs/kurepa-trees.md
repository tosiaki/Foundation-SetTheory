# Kurepa trees and trace families

`IsKurepaTree R T` asserts a set tree with predecessor-height supremum
`hartogs omega`, countable levels, and at least `hartogs (hartogs omega)`
uncountable maximal chains. Short maximal chains are not counted.

`IsKurepaFamily F` asserts a family of subsets of `hartogs omega` of at
least that successor size, with countably many traces at each smaller ordinal.
Both predicates have internal definability instances.

`exists_kurepaTree_iff_exists_kurepaFamily` proves their existence equivalent
under explicit `HasChoice V`. The family-to-tree implication is in ZF alone.
`exists_strict_kurepaTree_iff_exists_kurepaFamily` additionally requires
every node height to be strictly below omega-one, giving the same equivalence
for the usual omega-one-tree convention.

## Verified construction components

The tagged trace nodes are pairs `(alpha, A intersect alpha)`. Tags keep
identical traces at different ordinals distinct. The trace order is a partial
order. For every member A of the family, its canonical trace branch is a
maximal chain, equipotent with the indexing ordinal. At limit height these
branches distinguish all subsets of the indexing ordinal.

Each tagged slice is equipotent with its trace family. Thus a Kurepa family
gives countable tagged slices and at least aleph-two uncountable maximal
chains in this partial order. These components require no object-level AC.

## Family-to-tree direction

`OrdinalTraceHeights` identifies the strict predecessors of `(alpha, a)`
with the nodes `(beta, a intersect beta)` for `beta` in `alpha`, and constructs
the order isomorphism with `alpha`. Thus the order is a set tree, its node
height is its tag, and tagged slices are exactly its tree levels.

`IsKurepaFamily.isKurepaTree` and
`exists_kurepaTree_of_exists_kurepaFamily` complete this direction in ZF.
The height spectrum is omega-one, whose union is omega-one.

## Tree-to-family direction

`IsMaximalChainOn.meets_countable_height` proves under AC that an uncountable
maximal chain in a countable-level tree meets every countable height.
`IsMaximalChainOn.trace_below_node` identifies its trace on any set of nodes
strictly below one of its nodes with the corresponding predecessor trace.

`IsKurepaTree.carrier_cardLE` bounds the carrier by omega-one. The existing
predecessor-height-supremum convention permits a final level at omega-one;
the proof includes this countable level instead of assuming it absent.
Any branch reaching that level is its final node's closed predecessor set.

`IsKurepaTree.branchTraces_countable` proves the stronger intermediate fact
that uncountable maximal chains have countably many traces on any countable
set X of nodes. The countable-height nodes of X have a common countable
strict height bound beta. Branches not reaching the possible final level
have their traces determined by a node at beta; the remaining branches
are determined by a node at the final level. Both sets of candidates are
countable.

`IsKurepaTree.exists_kurepaFamily` chooses any injection e of the carrier
into omega-one and uses the images of its uncountable maximal chains.
Injectivity distinguishes the images. For each countable ordinal alpha,
the preimage of alpha under e is countable, so the trace bound applies;
image commutes with intersection with that preimage. No order-preserving
enumeration is required. AC is explicit in this direction for the countable
union bounds and the carrier injection.

Validation is by isolated module compilation and `KurepaTraceAudit.lean`,
not a full-project build.
