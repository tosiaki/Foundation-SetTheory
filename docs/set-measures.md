# Internal real-valued measures

## Definitions

All objects are internal sets in a model of ZF. No object-level choice
hypothesis is used in these modules.

`IsSigmaAlgebraOfSubsetsOn B X` is an algebra of subsets closed under actual
unions of at most countable subfamilies. This deliberately differs from
abstract sigma-completeness with suprema computed only inside a Boolean
subalgebra. The full power set satisfies this definition.

`IsRealPartialSumSequence a p` specifies p(0)=0 and
p(n+1)=p(n)+a(n). Such a sequence exists and is unique. For nonnegative terms,
`HasNonnegativeRealSum a s` says s is the least upper bound of the partial
sums. This sum is unique, nonnegative, and exists when the partial sums are
bounded. No value is assigned to a divergent series, and signed series are
not yet part of this API.

`IsMeasureOn mu B X` requires a function from B to the internal reals,
zero mass of the empty set, monotonicity under inclusion, and countable
additivity for pairwise disjoint omega-indexed sequences. These are finite
measures: infinite real values are not allowed. Nonnegativity follows from
monotonicity and the empty-set axiom.

The additional predicates are:

- `IsProbabilityMeasureOn`: total mass one.
- `IsNontrivialMeasureOn`: every singleton is measurable and has mass zero,
  using the requested terminology. This does not itself exclude the zero measure.
- `IsTwoValuedMeasureOn`: every measurable value is zero or one.
- `IsMeasureAtom`: a positive measurable set whose measurable subsets have
  either zero mass or its full mass.

The order condition is monotonicity, not order reflection: distinct nested
sets can have equal measure. A nonzero two-valued measure is a probability
measure. The nonzero hypothesis is essential for the ultrafilter
correspondence, since the identically zero measure has no measure-one sets.

## Proved consequences

`IsMeasureOn.add_disjoint` derives finite additivity from the series axiom
using a sequence with two possibly nonzero terms. It is not an additional
axiom in the measure definition.

`IsMeasureOn.split_of_not_atom` proves that every positive measurable set
which is not a measure atom is the disjoint union of two positive measurable
sets. Thus absence of atoms gives the requested splitting alternative.

## Sigma-complete ultrafilters

`IsSigmaAlgebraOfSubsetsOn.disjointize` replaces any measurable sequence by
pairwise disjoint measurable subsets with the same union. Together with
the zero-series lemma this proves `IsMeasureOn.null_sequence_union` and
`IsMeasureOn.null_countable_union`. The latter uses a choice-free enumeration
of a nonempty set injecting into omega and handles the empty family separately.

`measureConullFilter mu X A` consists of subsets C of X for which A minus C
is null. For every positive A, `IsMeasureOn.conullFilter_sigmaComplete` proves
this is a sigma-complete filter. `IsMeasureOn.conull_iff_full_inter` identifies
this condition with the measure of C intersect A equalling the measure of A.
When A is an atom, `IsMeasureOn.atom_conull_ultrafilter` proves the filter is
an ultrafilter. These theorems use a measure on the full power set of X.

`IsTwoValuedMeasureOn.measureOneSets_ultrafilter` specializes this construction
to a nonzero two-valued measure: the whole space is an atom, and its
measure-one sets form a sigma-complete ultrafilter.

Conversely, `ultrafilterMeasure U X` is the internal function assigning real
one to members of U and real zero to other subsets of X.
`IsUltrafilterOn.indicator_isMeasure` proves that for a sigma-complete
ultrafilter it is a two-valued probability measure. The key filter lemma is
`IsUltrafilterOn.mem_sequence_union_iff`: a countable union belongs to U
exactly when one term does. For disjoint sequences there is at most one such
term; `RealSparseSeries` proves the corresponding zero and single-one sums.

All these implications are in ZF without object-level AC. For a proper
measurable sigma-algebra the analogous ultrafilter would be on that algebra;
the present ultrafilter theorems concern full-power-set measures.

## Validation

The modules are checked by isolated Lean compilation and `SetMeasureAudit.lean`.
The six continuation modules compile. All 46 audit checks, covering both the
measure foundations and the ultrafilter constructions, report only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. Ambient Lean axioms
are distinct from object-level AC. This is not a full-project build.
