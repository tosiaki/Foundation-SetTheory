# Indexed sums and cardinal-additive measures

`IsFiniteIndexedRealSubsum a I s` expresses a finite subsum through an
enumeration of a finite subset of I and the existing partial-sum recursion.
`finiteRealSubsums a I` collects these real values, including zero from the
empty subfamily. `HasIndexedRealSum a I s` says that s is their least upper
bound. It is single-valued, nonnegative, and equals zero for an all-zero
family. All definitions have internal set-language definability instances.

For signed families this is the requested supremum-of-finite-subsums
convention, not the usual signed sum. An unbounded family has no real-valued
sum under this definition. Measure values are nonnegative.

`IsCardinalAdditiveMeasureOn mu B X kappa` requires additivity for pairwise
disjoint indexed families whose index set has cardinality strictly below
kappa. It also requires the union to belong to B; this matters when B is a
proper sigma-algebra rather than the full power set.

`IsCardinalAdditiveMeasureOn.nullIdeal_cardinalComplete` proves that a
kappa-additive full-power-set measure with nonzero total mass has a
kappa-complete null ideal. Small families can be well-ordered from their
given cardinal bound, and least-index disjointization reduces the claim to
an all-zero indexed sum. No object-level AC is assumed.

`IsRealValuedMeasurableCardinal` requires a cardinal strictly greater than
omega and a singleton-null, kappa-additive probability measure on its full
power set.

## Supporting results

`MeasureIndexedSubsum` supplies the finite-subsum estimate for disjoint
families: every finite subsum is bounded by the measure of any set containing
the family. Consequently an arbitrary disjoint family in a finite measure
space has a real-valued indexed sum. For an omega-indexed disjoint family,
`IsMeasureOn.indexedSum_sequence_union` identifies that sum with the measure
of its union, bridging the new convention and the existing sequential
sigma-additivity definition. These results currently concern measures on
full power sets and do not assume object-level AC.

`ProbabilityMeasureUncountable` proves that singleton-null probability spaces
are not at most countable, and hence any cardinal supporting such a measure
is strictly greater than omega, including the least such cardinal.

## Positive support and the converse

`measurePositiveSupport mu f I` is the internal set of indices with nonzero
mass. `IsMeasureOn.positiveSupport_countable` proves that it is at most
countable for a disjoint family with well-orderable index set. This is a ZF
theorem: for each positive index, form the difference between the real cuts
for the measure of its predecessors' union and the measure after adding the
current term. These are nonempty disjoint subsets of the rationals. The
general lemma `countable_index_of_disjoint_nonempty` assigns least natural
number codes to witnesses, without choosing from arbitrary finite sets.

`IsMeasureOn.partialSum_eq_finite_union` identifies an enumerated finite sum
with the mass of its finite union; `finite_union_mem_subsums` gives the
reverse realization. `countable_subfamily_le_sum` enumerates a countable
subfamily, disjointizes the enumeration to remove repeats, and bounds each
partial sum by a finite subsum of the original family. Thus the countable
subfamily's union has mass at most the original indexed sum.

`IsMeasureOn.cardinalAdditive_of_nullIdeal_complete` proves the converse on
the full power set, in fact for any finite measure whose null ideal is
kappa-complete. A family with index set of size less than kappa is already
well-orderable. Its positive support is countable, and completeness makes
the union of the remaining null terms null. No object-level AC is needed.

For probability measures the exact equivalence is
`IsProbabilityMeasureOn.cardinalAdditive_iff_nullIdeal_complete`.

`IsLeastProbabilityMeasureCardinal.cardinalAdditive` combines this with the
previously proved null-ideal completeness at the least probability-measure
cardinal. Finally,
`IsLeastProbabilityMeasureCardinal.isRealValuedMeasurable` establishes the
requested least-cardinal conclusion, including strict uncountability.
As before, the least-cardinal assertion is conditional on existence.

The converse is stated for full-power-set measures: on a proper sigma-algebra,
null-ideal completeness alone would not guarantee measurability of all the
larger unions required by the cardinal-additivity definition.

## Validation

Validation is isolated compilation plus `CardinalAdditiveMeasureAudit.lean`,
not a full-project build. The updated finite-sum module and four new modules
compile. All thirty axiom checks pass with only `propext`, `Classical.choice`,
and `Quot.sound`, and no `sorryAx`. The audit covers the definitions,
supporting results, equivalence, and least-cardinal conclusion.
Ambient Lean `Classical.choice` is distinct
from object-level AC; none of these theorems assumes `HasChoice V`.
