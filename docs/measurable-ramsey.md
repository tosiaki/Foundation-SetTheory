# Normal measures and simultaneous finite homogeneity

The theorem `IsNormalFilterOn.simultaneous_finite_homogeneous_member`
handles any set-coded coloring of all finite subsets of kappa whose color
set has cardinality strictly less than kappa. It returns a member of the
normal kappa-complete ultrafilter homogeneous at every finite size. The
color can depend on the size. AC and kappa greater than omega are explicit.

`NormalMeasureHomogeneousHelpers` supplies the small-color fiber principle
for complete ultrafilters and the decomposition of a finite successor-sized
ordinal subset into its least element and its remaining elements.

`NormalMeasureFiniteHomogeneity` first proves homogeneity for each finite
arity by natural-number induction. The zero case uses the unique empty
subset. At a successor step, for each x, shift the coloring by inserting x.
These are total colorings of all finite subsets, so the induction hypothesis
applies without special treatment of subsets already containing x. Choose
a homogeneous member for each shifted coloring, take their diagonal
intersection, and intersect with a fiber of the chosen-color map. Removing
the least element of a finite subset leaves all its other elements in the
appropriate diagonal entry, proving homogeneity at the next arity.
Finally, kappa-completeness permits the intersection of the omega many
homogeneous members.

`MeasurableRamsey` gives the explicit partition-block formulation and the
two-color `HasRamseyProperty` formulation. For a nonprincipal measure,
members have cardinality kappa. Applying the existing normalization theorem
therefore proves `IsMeasurableCardinal.isRamsey`.

## Validation

All three new modules compile in isolation and are exported from
`Foundation.lean`. `MeasurableRamseyAudit.lean` checks seven declarations,
including simultaneous homogeneity, the partition formulation, and the
measurable-cardinal corollary. Each reports only `propext`,
`Classical.choice`, and `Quot.sound`, without `sorryAx`. Object-level AC is
explicit in the main results. No full-project build was run.
