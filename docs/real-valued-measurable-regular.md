# Regularity of real-valued measurable cardinals

The results use explicit object-level `HasChoice V` and the standard
definition of real-valued measurable cardinal, which requires kappa > omega.

`CompleteIdealRegular` proves a reusable fact: if an infinite cardinal kappa
has a proper kappa-complete ideal containing every singleton, then kappa is
regular. Every smaller subset belongs to the ideal by completeness. If the
cofinality were smaller than kappa, a cofinal function would have fewer than
kappa initial segments in its range. All those initial segments belong to
the ideal, while their union is the whole carrier, contradicting properness.
No countable chain condition is needed for this regularity argument.

`RealValuedMeasurableRegular` applies this to the null ideal of the witnessing
kappa-additive probability measure. It then uses the Ulam successor
obstruction to prove the limit-cardinal property. The library's definition
excludes Hartogs numbers of arbitrary sets; AC reduces such a set to its
cardinal representative, and a finite representative is ruled out separately
by kappa's uncountability. Together these prove weak inaccessibility.

This is weak inaccessibility, not strong inaccessibility: no strong-limit
property is asserted for real-valued measurable cardinals.

## Validation

Both modules compile in isolation. `RealValuedMeasurableRegularAudit.lean`
checks all four theorem declarations; each reports only `propext`,
`Classical.choice`, and `Quot.sound`, without `sorryAx`. Ambient Lean choice
is distinct from the explicit object-level AC hypothesis. No full-project
build was run.
