# Ramsey cardinals

`HasRamseyProperty X` says that every two-color partition of `finiteSubsets X`
has an equinumerous subset H homogeneous separately at every finite size.
The color may depend on the size, and size zero is included. Empty color
classes are permitted.

`IsRamseyCardinal kappa` requires kappa to be an infinite cardinal with this
property. Both predicates are internally definable. The theorem
`HasRamseyProperty.pair_partition` specializes the property to pairs in ZF.

`finiteSizeMemberSets` is the collection of finite subsets of omega containing
their own size. Every equinumerous copy H of omega inside omega has a nonzero
n in H. There is an n-element subset of H containing n, and another excluding
n. Thus this coloring witnesses `not_hasRamseyProperty_omega`.

`IsRamseyCardinal.isWeaklyCompact` combines the pair specialization with the
exclusion of omega. The latter currently uses explicit `HasChoice V` through
the existing finite-deletion cardinality lemma; this is an implementation
dependency, not a claim that the mathematical obstruction requires AC.

Validation uses isolated module compilation and `RamseyCardinalAudit.lean`,
not a full-project build. Both modules compile, and all eight audit checks
report only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
These ambient Lean axioms are distinct from the explicit object-level
`HasChoice V` hypothesis.
