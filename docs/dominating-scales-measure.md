# Dominating scales and singleton-null measures

## Definitions and combinatorial obstruction

`DominatingScale` defines eventual non-strict and strict comparison of
natural-valued functions by a natural-number cutoff. `IsNatDominatingScale`
is an internally indexed family in omega-to-omega, nondecreasing modulo
finite error, which strictly eventually dominates every omega-to-omega
function. Strict domination avoids equality as an apparent contradiction;
the usual non-strict cofinal definition can be converted using pointwise
successors, but that equivalence is not yet added.

For any proposed pointwise bound g, the set of indices whose functions are
everywhere at most g lies in an initial segment: choose a scale element
strictly eventually above g. Any later element is eventually at least that
scale element and cannot be everywhere bounded by g. Consequently this set
of indices is null for any proper cardinal-complete singleton-containing
ideal on the index cardinal.

`DominatingScaleMeasure` applies this result to the null ideal of a
singleton-null cardinal-additive probability measure.

## Completed continuum corollary

`ContinuumMeasureNotCH` proves under AC that a singleton-null probability
measure on the full power set of binary omega sequences implies that the
continuum is strictly larger than omega-one. This does not assume the scale
obstruction. Any measure on omega-one would make omega-one the least
cardinal supporting such a measure, since its smaller cardinals are
countable. It would therefore be real-valued measurable, contrary to the
successor obstruction already proved. Transport along an injection into
omega-one rules out continuum less than or equal to omega-one, while AC and
Cantor's theorem give the other inequality.

## Measure estimates

`RealSeriesComparison` proves termwise comparison for internal partial sums
and their nonnegative series sums. `MeasureCountableBounds` uses
disjointization to bound a countable union by any summable sequence of upper
bounds on its members' measures. It also proves finite-prefix approximation:
any strict lower bound on the measure of a countable union is exceeded by
the measure of some finite initial union.

`MeasureSummableExceptions` proves that when the exceptional-event bounds
sum to less than the total mass, the complement of their union has nonzero
measure. These estimates work in ZF; no object-level choice assumption is
needed for them.

## Positive bounded subfamilies and the scale obstruction

`PositiveSummableBudget` constructs strictly positive errors whose sum is
below any given positive real. Instead of introducing geometric powers, it
chooses an increasing sequence of partial sums below a fixed smaller real
and uses their positive successive differences. Completeness of the reals
gives a sum bounded by that smaller real. This construction uses AC.

`MeasureFiniteCutoff` converts finite-prefix approximation into arbitrarily
small complementary measure. `MeasureCoordinateCutoffs` applies it to the
fibers of each natural-valued coordinate and simultaneously chooses cutoffs
using AC. The exceptional events have a summable error bound strictly below
the total mass.

`DominatingScaleObstruction` obtains a positive-measure pointwise-bounded
subfamily for every internally indexed family of omega-to-omega functions
on a positive finite full-power-set measure space. A dominating scale would
make every such bounded subfamily null by the earlier combinatorial lemma.
Thus, under explicit object-level AC, a cardinal indexing such a scale is
not real-valued measurable.

## CH scale construction

`NatEventualBounds.lean` supplies the diagonal step: under explicit AC, every
at-most-countable family of functions from omega to omega has a strict
eventual upper bound. It uses an injection of the family into omega and
bounds the finitely many earlier-indexed values at each coordinate. Finite
and empty families are included in the same construction.

`CHDominatingScale.lean` uses an omega-one enumeration of Baire space to
recursively choose a strict eventual bound for the earlier range together
with the function at the current enumeration index. Every earlier range is
at most countable, so the same rule works at zero, successor, and limit
stages. The resulting sequence is eventually nondecreasing and strictly
eventually dominates every function in Baire space.

The CH specialization uses `omega^omega` bijective with `2^omega` and states
CH as `2^omega` bijective with `hartogs omega`. AC is explicit. This completes
the requested scale construction; the continuum measure corollary also
retains its independent shorter proof above.

## Validation

All three modules compile in isolation. `DominatingScaleAudit.lean` checks
nine declarations, each reporting only `propext`, `Classical.choice`, and
`Quot.sound`, without `sorryAx`. That initial audit covered the combinatorial
lemmas and independent continuum corollary, not the analytic construction.
No full-project build was run.

The three measure-estimate modules also compile in isolation.
`MeasureBoundsAudit.lean` checks six declarations, each with only `propext`,
`Classical.choice`, and `Quot.sound`, without `sorryAx`.

The four budget, cutoff, and final-obstruction modules compile in isolation.
`ScaleObstructionAudit.lean` checks nine declarations, including the positive
bounded-subfamily theorem and the full scale obstruction. All report only
`propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.
No full-project build was run. Object-level AC is explicit in the budget,
simultaneous cutoffs, and final obstruction.

`NatEventualBounds.lean` compiles in isolation. `NatEventualBoundsAudit.lean`
checks `exists_nat_eventual_strict_bound`, reporting only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. Its object-level
choice hypothesis is explicit. No full-project build was run.

`CHDominatingScale.lean` compiles in isolation. `CHDominatingScaleAudit.lean`
checks both the enumeration theorem and its CH specialization. Both report
only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.
The module is exported from `Foundation.lean`; no full-project build was run.
