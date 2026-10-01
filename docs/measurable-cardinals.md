# Measurable cardinals and minimal sigma-complete ultrafilters

## Definitions and conventions

`IsMeasurableCardinal kappa` requires an uncountable cardinal and a
nonprincipal kappa-complete ultrafilter on it. Completeness is closure under
intersections of families of cardinality strictly below kappa. The explicit
uncountability condition is intentional: omega-completeness alone is just
finite-intersection closure.

`HasNonprincipalSigmaUltrafilter X` expresses existence of a nonprincipal
sigma-complete ultrafilter on X. `IsLeastSigmaUltrafilterCardinal kappa`
asserts that kappa is the least cardinal with this property.

`HasNonzeroNontrivialTwoValuedMeasure X` requires a full-power-set two-valued
measure which is singleton-null and nonzero. This is equivalent to existence
of a singleton-null two-valued probability measure, and to
`HasNonprincipalSigmaUltrafilter X`. The nonzero condition must be explicit
because the existing `IsNontrivialMeasureOn` means singleton-null and does
not exclude the zero measure. `IsLeastTwoValuedMeasureCardinal` uses this
nonzero convention.

All predicates are internally definable. All results here are proved in ZF
without an object-level AC hypothesis.

## Pushforward and the small witness

`filterPushforward U f X Y` consists of subsets of Y whose inverse images
under f belong to U. The pushforward preserves ultrafilterhood and
sigma-completeness. If no singleton fiber belongs to U, it is nonprincipal.

Suppose H is a family in U whose intersection I does not belong to U.
For a well-ordered enumeration e of H, map each point outside I to its least
index i for which the point is not in e(i). Map points of I to a fixed index.
Every fiber, intersected with X minus I, is disjoint from its corresponding
e(i). Both X minus I and e(i) belong to U, so no fiber can belong to U.
This handles an intersection outside U, not just an empty intersection;
there is no need to enlarge the index set by another element.

`IsUltrafilterOn.smaller_sigmaComplete_of_failure` applies this construction
to a family of size below kappa. Its injection into the cardinal kappa
already makes it well-orderable, so choosing a cardinal-sized enumeration
does not require AC.

## Main conclusions

`IsLeastSigmaUltrafilterCardinal.cardinalComplete` proves that every
sigma-complete ultrafilter on the least such cardinal is kappa-complete.
A failure would produce a nonprincipal sigma-complete ultrafilter on a
strictly smaller cardinal, contradicting minimality.

`IsUltrafilterOn.isPrincipal_of_countable` excludes all at most countable
spaces. Consequently `IsLeastSigmaUltrafilterCardinal.isMeasurable` proves
measurability with the standard uncountability condition.

`IsLeastTwoValuedMeasureCardinal.isMeasurable` gives the requested measure
corollary using the equivalence with nonprincipal sigma-complete ultrafilters.
This is a conditional theorem about the least cardinal, if one exists; no
existence of measurable cardinals is asserted.

## Inaccessibility under AC

`IsUltrafilterOn.small_complement_mem` intersects the complements of all
singletons in a small set. Nonprincipality puts each complement in the
ultrafilter, and kappa-completeness puts their intersection there too.
`IsUltrafilterOn.member_cardEQ_of_cardinalComplete` consequently proves
that every ultrafilter member has cardinality kappa.

`IsMeasurableCardinal.isRegular` takes a hypothetical short cofinal sequence.
The complement of each term belongs to the ultrafilter. Completeness puts
their intersection in the ultrafilter, but cofinality makes it empty.

`IsMeasurableCardinal.not_cardLE_binary_power` rules out an injection from
kappa to 2^mu for any mu of cardinality below kappa. For every coordinate,
choose its zero fiber if that belongs to the ultrafilter, otherwise its
complement. Their intersection belongs to the ultrafilter and is nonempty.
All its elements have identical images at every coordinate, so injectivity
makes the intersection a singleton, contradicting nonprincipality.

`IsMeasurableCardinal.isStrongLimitCardinal` turns the absence of an injection
in the reverse direction into 2^mu < kappa using AC. Combining the bounds,
`IsMeasurableCardinal.isInaccessible` proves strong inaccessibility.
These four continuation modules explicitly assume `HasChoice V`; in addition
to comparing the binary power with kappa, their proofs use the existing AC
bound on cardinality of the range of a function. The earlier minimality and
measure-correspondence results remain in ZF.

## Validation

Validation uses isolated module compilation, not a full-project build.
The four minimality modules compile, and `MeasurableCardinalAudit.lean` passes
all 24 checks. The four inaccessibility modules also compile, and
`MeasurableInaccessibleAudit.lean` passes all seven checks. Both audits report
only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
These ambient Lean axioms are distinct from an object-level AC hypothesis.
