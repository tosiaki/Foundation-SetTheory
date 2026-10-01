# Measurable cardinals are weakly compact

All cardinal arguments here use explicit object-level AC. Measurability
retains the standard requirement that the cardinal is strictly above omega.

`UltrafilterCardinalPushforward` proves that pushforward preserves
cardinal-completeness, and that an injective pushforward preserves a lower
cardinal bound on the size of each ultrafilter member.

`UltrafilterTreeBranch` treats a regular uncountable kappa-tree equipped
with a kappa-complete ultrafilter on its carrier whose members all have
size at least kappa. At every level, some upper cone belongs to the
ultrafilter: otherwise the intersection of all cone complements belongs
to the ultrafilter by completeness, but lies below that level and has
size less than kappa. Two selected cone roots are comparable because their
cones have nonempty intersection and the predecessors of a common upper
node form a chain. The set of selected roots meets every level, so its
height map is onto kappa and its cardinality is kappa.

`MeasurableWeaklyCompact` transfers a measurable cardinal's ultrafilter
along a bijection with the tree carrier and applies that result. This
proves `IsMeasurableCardinal.hasTreeProperty`. Combining it with the existing
inaccessibility theorem and the inaccessible-tree-property characterization
proves `IsMeasurableCardinal.isWeaklyCompact`.

The argument uses reflexive upper cones, including their roots, and does
not require the tree to be normal or pruned.

## Validation

All three modules compile in isolation and are exported from `Foundation.lean`.
`MeasurableWeaklyCompactAudit.lean` checks all six new theorems; each reports
only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.
Object-level AC is explicit in the main results; the ambient Lean axiom
report is separate from that hypothesis. No full-project build was run.
