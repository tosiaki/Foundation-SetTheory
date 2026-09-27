# Weakly compact cardinals

`IsWeaklyCompact kappa` means that kappa is an uncountable cardinal and
every two-color partition of its pairs has a homogeneous subset of size
kappa. It uses the existing relation
`HasAsymmetricPairPartitionRelation kappa kappa kappa`.

Uncountability is necessary: omega has the symmetric two-color pair
property but is not inaccessible under the project's definition.
The definition does not assume AC or inaccessibility. Its predicate is
definable in the language of set theory.

## Public results

- `IsWeaklyCompact.homogeneous_block` gives the literal formulation for
  partitions having exactly two nonempty blocks.
- `IsWeaklyCompact.isRegular` proves regularity with explicit `HasChoice V`.
- `IsWeaklyCompact.isStrongLimitCardinal` proves the strong-limit property
  with explicit `HasChoice V`.
- `IsWeaklyCompact.isInaccessible` combines these conclusions.

These are in `WeaklyCompact.lean`; no GCH assumption is used.

## Proof

For regularity, suppose cf(kappa) < kappa. A cofinal sequence permits
assigning each point to an index whose sequence value exceeds it. Each
fiber is bounded below kappa and therefore has size below kappa. Color
pairs by whether their indices agree. A homogeneous set of size kappa
cannot lie in a single small fiber; nor can it inject into the set of
indices, which has size cf(kappa) < kappa.

For the strong-limit property, finite exponents give finite binary
powers. For infinite mu < kappa, suppose kappa injects into 2^mu. Transfer
the partition property to 2^mu, then shrink the homogeneous-set targets
from kappa to mu^+. The existing Sierpinski coloring has no homogeneous
subset of size mu^+, a contradiction. AC supplies cardinal comparability,
so the absence of this injection gives 2^mu < kappa.

`PairPartitionObstructions.lean` exposes the reusable same-fiber coloring,
target-shrinking lemma, complementary-color construction, and the
Sierpinski obstruction in the symmetric pair-relation language.

## Validation

Both modules passed isolated Lean compilation without warnings. Axiom
audits of the obstruction lemmas, literal-partition bridge, regularity,
strong-limit, and inaccessibility theorems report only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`. Definability,
exclusion of omega, and the public theorem/partition examples also compile.
The modules are publicly imported in `Foundation.lean`.

A full-project build was not run.
