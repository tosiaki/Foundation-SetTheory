# Aronszajn-tree construction

## Completed theorem

`exists_aronszajnTree (hAC : HasChoice V)` in `AronszajnExistence.lean` proves
that there are sets `R, T` with `IsAronszajnTree R T`. This is an internal
ZF proof with an explicit object-level AC assumption. It does not assume
the existence of a Suslin tree.

## Construction

`IsAronszajnTree` describes a set-coded tree whose strict predecessor-height
supremum is `hartogs ω`, whose levels are countable, and whose chains are
countable. No bound on antichains is imposed. Every Suslin tree satisfies this
definition, but that implication does not establish existence.

The intended construction uses bounded strictly increasing rational-valued
functions on countable ordinals, ordered by extension. The basic sequence API
proves injectivity, countability of the domain, preservation under restriction,
and the empty starting node.

The extension invariant is `HasRationalHeadroom f q`: there is a rational
strict upper bound for the range of `f` that is itself strictly below `q`.
Merely requiring every value of `f` to be below `q` is insufficient at a
successor stage, because the values could converge to `q`. This invariant also
avoids a nonexistent rational supremum or a supremum of the empty range.

`rationalSuccessorLevel A α` contains all appends of a rational strict upper
bound to nodes in `A`. Its members are increasing sequences of length `succ α`,
their restrictions belong to `A`, and every requested bound with headroom
admits an extension retaining headroom. If `A` is countable, this entire level
is countable: it is a subset of the image of `A × rationals`. These results
are proved in ZF, without an object-level choice assumption.

`RationalSequenceUnions` proves that a directed family of increasing rational
sequences has an increasing union on the covered ordinal. Each member is the
restriction of that union to its domain. A common rational upper bound survives
the union, yielding headroom below any larger rational. This part is in ZF.

`exists_bounded_rational_limit_extension` constructs a coherent extension under
AC by iterating along an enumeration of the target ordinal. It maintains a
fixed reserved bound and extends the current node to cover each enumerated
index. The union has the full target domain, extends the initial node, and
has every earlier restriction in the old family.

`exists_countable_rational_limit_level_of_countable` packages this into a
countable limit level for any countable nonzero limit ordinal. Its hypotheses
require the old family to be countable, closed under restrictions, and to
admit arbitrarily long extensions preserving any bound with headroom. Choose
one output for each pair of an old node and a rational bound; the countability
of this request set bounds the resulting level. The target enumeration is
obtained from countability of the limit ordinal, rather than supplied by the
caller.

`IsRationalLevelSystem F θ` is the shared invariant for a partial sequence of
levels. Each level is nonempty and countable and consists of bounded increasing
rational sequences of the prescribed length. Restrictions lie in the exact
earlier level, and every earlier node extends to every later level while
preserving any bound with headroom. The union of a countable initial segment
is countable under AC, is closed under restrictions, and, at a limit, has the
extension property needed by the limit-level theorem.

`exists_omegaOne_rationalLevelSystem` now constructs such a system all the way
through `hartogs ω`, under explicit AC. The zero, successor, and limit cases
share `IsNextRationalLevel`. Next levels are selected from a fixed set of
partial systems and a fixed ambient set of possible levels, so this does not
require global choice. A separate definable ordinal-recursion theorem verifies
the invariant for the entire earlier graph at each stage.

`RationalTreePredecessors` identifies strict predecessors of each node with
its restrictions to smaller ordinals. This enumeration is an order isomorphism,
so inclusion is a tree order and node height equals domain. The tree levels
are exactly the original levels, and the height spectrum is `hartogs ω`.
Its supremum is therefore also `hartogs ω`.

`RationalTreeChains` treats an arbitrary chain, including an empty one. The
union is an increasing rational sequence on the union of the node domains.
That domain is countable. Mapping nodes to their domains injects the chain
into the successor of that countable ordinal: comparable functions with the
same domain are equal. Thus every chain is countable.

## Validation

The construction modules have isolated Lean compilation checks. The final
`AronszajnExistenceAudit.lean` checks the axiom dependencies of 17 key results,
the definability of the tree predicate, and both the packaged and expanded
existence statements. These checks are distinct from a full-project build.
