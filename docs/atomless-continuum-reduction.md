# Atoms and the continuum reduction

## Scope corrections

An arbitrary singleton-null atomless probability space need not have carrier
cardinality at most the continuum: extend a measure to a larger carrier by
assigning measure zero outside the original space. The cardinal bound needs
kappa-additivity on a carrier of cardinality kappa (or the corresponding
kappa-completeness for an ideal).

In the splitting-tree argument, only levels of **positive** nodes are bounded
by the countable disjoint-positive-set hypothesis. A limit level can have
uncountably many terminal null intersections. These must be kept separate
from the positive tree and coded by their countable predecessor paths.

## Implemented

`IdealAtoms` defines ideal restriction, prime set ideals, ideal atoms, and
atomless ideals. Restriction to a positive set preserves properness,
sigma-completeness, cardinal completeness, and the countable disjoint-positive
condition. An ideal atom is equivalent to a prime restriction; any ideal
either has such a restriction or is atomless. Every non-atomic positive set
splits into two positive complementary pieces.

`MeasureAtoms` defines atomless measures and proves that measure atoms are
exactly atoms of the null ideal. Atomless finite measures with nonzero total
mass give atomless proper null ideals. Under AC, finite measures have the
countable disjoint-positive-set property: well-order the family and apply the
previous ZF positive-support theorem. The positive splitting lemma uses the
existing finite-additivity proof.

`IdealAtomMeasurable` constructs the conull filter relative to a positive set.
An atom makes this an ultrafilter. Cardinal completeness transfers from the
ideal to the filter without AC, using the well-orderability of a small family.
For uncountable kappa, a kappa-complete singleton-containing ideal with an atom
makes kappa measurable. Thus the atomic branch of the ideal dichotomy is done.

`MeasureAtomMeasurable` proves the analogous atomic branch for kappa-additive
singleton-null measures. In particular a real-valued measurable cardinal is
measurable or has an atomless witness with the same cardinal additivity.

`NullFiberObstruction` proves in ZF that a positive set cannot map into fewer
than kappa values with all fibers in a kappa-complete ideal. The analogous
measure assertion follows from completeness of the null ideal. Under AC,
these results give kappa less than or equal to the target cardinality. A
null-fiber map into a subset of binary omega sequences will therefore give
the desired continuum bound.

## Splitting stages

`IdealSplittingLevels` constructs, under AC, one internal selector splitting
every positive set into two positive pieces. The successor-level operation
preserves positivity and disjointness, and its union equals the old level's
union. The countable disjoint-positive condition therefore makes the new
level countable.

`IdealLimitLevels` defines all intersections of selections from earlier
levels, retaining null and empty intersections. It proves these cells are
pairwise disjoint and that their union contains exactly the points which
belong to a cell at every earlier level. A point's unique cells define its
selection without AC. Removing the ideal members gives a positive disjoint
family, and hence a countable positive limit level.

`IdealDescendingChains` proves that a decreasing sequence of nonzero limit
ordinal length which loses an ideal-positive difference at every successor
has countable length. The differences form an indexed disjoint positive
family. This is the branch-length bound to apply to the global construction;
the theorem itself needs no AC.

## Global level recursion

`ExactOrdinalRecursion` exposes the actual restriction of the recursive
function to earlier indices, rather than only its range. `IdealLevelRecursion`
uses it to assemble levels over any set ordinal: the root is the singleton
family containing the carrier, successors split positive cells, and limits
retain precisely the positive intersections of earlier selections.

`IdealLevelInvariants` proves by transfinite induction that all levels are
positive disjoint families, hence countable under the disjoint-positive
countability hypothesis. Every later cell is contained in a cell at each
earlier level. These results need no additional object-level choice once
the splitting selector is supplied.

## Termination and terminal null cells

`IdealPathTermination` proves that if a point survives every level of a
limit-length system, the length is at most countable. Its unique containing
cells form a decreasing sequence; each successor difference is the positive
sibling discarded along that path. The disjoint-positive countability bound
then applies. Thus an uncountable limit-length system has a missing level
for every point of the carrier.

`IdealTerminalCells` takes the least missing level. It cannot be zero, and
successor splitting preserves the union, so it must be a limit. The point
survives all earlier levels and therefore belongs to an intersection cell;
that cell is in the ideal, since otherwise it would have been retained.
These results are in ZF with a supplied splitting selector, with no new
object-level choice hypothesis.

## Terminal partition and cell map

`IdealTerminalPartition` collects all nonempty null limit cells in one
definable family. A terminal cell misses every positive cell at its own
level. A later limit cell lies within some positive cell at that earlier
level, so terminal cells at different stages are disjoint as well. Together
with the pointwise termination theorem, this proves that the family is a
disjoint covering of the carrier.

`IdealTerminalMap` constructs the internal map sending each point to its
unique cell, using separation rather than choice. Its general
`exists_partition_cell_map` lemma applies to any disjoint covering. Each
singleton fiber of the terminal map is exactly the corresponding cell and
therefore belongs to the ideal. The target is currently the terminal family,
not yet a subset of binary omega sequences.

## Canonical countable path codes

`IdealTerminalCodes` defines a cell's code as the set of all positive nodes
containing it. Intersecting this code inside the carrier recovers the cell,
so distinct terminal cells have distinct codes. The code equals the range
of any branch witnessing that terminal cell: earlier containing nodes are
unique, and positive nodes at or after termination cannot contain the cell.

`IdealCountableCodes` proves that these codes are countable when every
ordinal below the system's length is countable (the condition needed for
length omega-one). It constructs an internal injection from the terminal
family into the countable subsets of the union of the positive levels.
Neither the canonical coding nor its countability uses object-level choice.

## Continuum bound and final reductions

`CountableSubsetBounds` transports countable subsets along injections and
bounds them by omega powers for ambient sets of size at least omega-one.
`IdealNodeBounds` uses AC to bound the union of the positive levels by the
index cardinal. For omega-one levels, terminal codes thus inject into the
countable subsets of omega-one.

`IdealContinuumCodes` derives omega-one less than or equal to the continuum
from Cantor's theorem under AC, then uses the existing exponentiation rules
to bound its countable subsets by the continuum. No CH is assumed. It
composes the terminal-cell map with a coding injection and proves that all
singleton fibers belong to the ideal.

`AtomlessContinuumReduction` obtains the corresponding map for any atomless
finite measure of nonzero total mass and transports it to a singleton-null
probability measure on the full binary-sequence space. Taking the full space
is sufficient for the requested subset-of-continuum conclusion; points
outside the image simply have null fibers. It proves both measurable-or-
at-most-continuum dichotomies, for real-valued measurable cardinals and for
cardinal-complete singleton-containing ideals with the countable
disjoint-positive-set condition.

`IdealContinuumReduction` gives the prime-restriction-or-continuum-ideal
dichotomy for sigma-complete ideals, preserving the countable disjoint-
positive-set condition and obtaining all singletons in the transported
ideal. It also bounds the additivity cardinal of a positive atomless measure
by the continuum, ruling out successor-of-continuum additivity. All these
final reductions have an explicit object-level `HasChoice V` hypothesis.

## Validation

Use isolated Lean compilation and `AtomlessReductionAudit.lean`, not a
full-project build. All five new modules compile, and all 29 axiom checks
report only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
No object-level AC is used in the atomic branches;
`HasChoice V` is explicit in the arbitrary-family countability theorem and
the cardinal comparisons for a null-fiber target.

The splitting stages and decreasing-sequence bound have a separate audit,
`IdealSplittingAudit.lean`; they extend rather than replace the atomic-branch
and null-fiber audits above. All three stage modules compile; all 16 checks
report only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.

The three global-recursion modules compile in isolation. `IdealLevelAudit.lean`
checks 12 declarations, all reporting only `propext`, `Classical.choice`, and
`Quot.sound`, without `sorryAx`. This is not a full-project build; ambient
Lean `Classical.choice` is distinct from an object-level `HasChoice V`
hypothesis.

The two path-termination and terminal-cell modules compile in isolation.
`IdealPathAudit.lean` checks four declarations; all report only `propext`,
`Classical.choice`, and `Quot.sound`, without `sorryAx`. No full-project
build was run for this increment.

The two terminal-partition and cell-map modules compile in isolation.
`IdealTerminalAudit.lean` checks eight declarations, all reporting only
`propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.
The internal cell-map construction adds no object-level choice assumption.
This validation does not include a full-project build.

The two canonical-code modules compile in isolation. `IdealCodeAudit.lean`
checks nine declarations, all reporting only `propext`, `Classical.choice`,
and `Quot.sound`, without `sorryAx`. No full-project build was run.

The five final bound and reduction modules compile in isolation.
`ContinuumReductionAudit.lean` checks all 16 new theorem declarations,
including the continuum-valued maps, both cardinal dichotomies, the ideal
transport dichotomy, and the additivity obstruction. Every check reports
only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.
The final reductions require explicit object-level AC; no CH or GCH is
assumed. This is isolated validation, not a full-project build.
