# Ulam matrix and the successor obstruction

All successor obstructions here assume an infinite cardinal kappa and
explicit object-level AC. The measure conclusion concerns singleton-null
probability measures, not arbitrary measures (principal measures are
counterexamples to the unrestricted statement).

`UlamMatrix` chooses injections of every ordinal beta below kappa-plus into
kappa. These are injections, not necessarily bijections: beta may have
cardinality strictly below kappa. The cell at (alpha, xi) consists of beta
above alpha whose injection takes alpha to xi. It is a subset of kappa-plus,
not an individual ordinal. The module also realizes the cells as an internal
function on the product of the row and column index sets.

For fixed xi, cells at distinct alpha are disjoint by injectivity. For each
alpha, the union of the cells over xi contains every beta above alpha.
`UlamRows` bounds the row complement by the initial segment alpha-plus-one,
which has cardinality at most kappa.

`IdealSmallSets` proves that cardinal completeness and singleton membership
put every small subset in the ideal. `UlamIdealObstruction` applies this to
the exceptional initial segment of each row. If every cell in that row were
null, completeness would make the entire carrier null. Hence each row has a
positive cell.

The positive row indices in any one column are countable, since their cells
are pairwise disjoint. The union of these index sets over kappa columns must
cover kappa-plus. AC bounds that union by kappa, contradicting Hartogs'
theorem. This avoids choosing one column with kappa-plus many positive cells
and does not require a separate invocation of successor regularity.

`SuccessorMeasureObstruction` applies the ideal theorem to the null ideal of
a singleton-null kappa-plus-additive probability measure. In particular, no
successor of an infinite cardinal is real-valued measurable.

## Validation

All five modules compile in isolation. `UlamAudit.lean` checks 15 declarations;
each reports only `propext`, `Classical.choice`, and `Quot.sound`, without
`sorryAx`. The construction and obstruction have explicit object-level
`HasChoice V` hypotheses; ambient Lean `Classical.choice` is separate.
No full-project build was run.
