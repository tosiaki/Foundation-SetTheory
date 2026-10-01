# Completeness at the least measure or ideal cardinal

All constructions are internal to ZF and use no object-level AC hypothesis.
Least-cardinal statements are conditional on such a cardinal existing.

## Null ideals and probability measures

`measureNullIdeal mu X` is the family of null subsets of X. For a full-power-set
measure with nonzero total mass it is a proper sigma-complete ideal. For a
singleton-null measure it contains every singleton. Probability normalization
ensures nonzero total mass.

`HasNontrivialProbabilityMeasure X` means a singleton-null probability measure
on the full power set, without a two-valued restriction.
`IsLeastProbabilityMeasureCardinal` selects the least cardinal supporting one.

`IsLeastProbabilityMeasureCardinal.nullIdeal_cardinalComplete` proves that the
null ideal of every full-power-set probability measure on that least cardinal
is kappa-complete. In particular it applies to the singleton-null witnesses.

The continuation in `NullIdealCardinalAdditivity` converts this completeness
to cardinal additivity and proves that the least such cardinal is real-valued
measurable, still in ZF. See [cardinal-additive measures](cardinal-additive-measures.md).

If a smaller family of null sets has a positive union A, enumerate it by a
cardinal nu below kappa. The least-index map f from A to nu has null fibers.
The measure transported to nu is

    m(C) = mu(f inverse image C) / mu(A).

`IsMeasureOn.exists_scaled_pushforward` constructs the scaled internal function
and proves countable additivity. `HasNonnegativeRealSum.scale` supplies the
series scaling theorem, including the least-upper-bound argument.
`IsMeasureOn.nontrivial_probability_pushforward` normalizes with the inverse
of the positive mass of A. Each singleton has a null inverse image, so the
new probability measure is singleton-null, contradicting minimality.

## Ideals with countably many disjoint positive sets

`HasCountableDisjointPositiveSets I X` says every family of literally pairwise
disjoint subsets of X outside I is at most countable. This states exactly the
requested condition; it does not substitute disjointness modulo I.

`HasSingletonCountableChainSigmaIdeal X` requires a proper sigma-complete ideal,
all singletons, and this disjoint-positive-set bound.
`IsLeastCountableChainIdealCardinal` expresses least-cardinal existence.

`IsLeastCountableChainIdealCardinal.cardinalComplete` proves kappa-completeness
for every sigma-complete ideal on that cardinal with the stated disjoint-set
bound. A positive union of a small family in the ideal supplies the same
least-index map. `idealPushforward I f A nu` contains exactly those subsets
whose inverse image belongs to I. It is proper because A is positive, is
sigma-complete, and contains singletons because the fibers lie in members of I.

The disjoint-positive-set bound is preserved: inverse images of distinct
disjoint positive sets are disjoint and positive, and cannot coincide. This
gives an injection of the new positive family into an at most countable family
on the original space, without choosing representatives.

## Shared construction and validation

`exists_first_cover_index` supplies least-index disjointization for any
ordinal-indexed cover. `exists_smaller_cardinal_enumeration` uses the given
injection into kappa to well-order a small family; no AC is needed.

Validation uses isolated module compilation and `LeastMeasureIdealAudit.lean`,
not a full-project build. All seven new modules compile. All 25 axiom checks
report only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
These ambient Lean axioms are distinct from object-level AC.
