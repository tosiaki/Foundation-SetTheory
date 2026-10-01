# Measurable cardinals are Mahlo

The main theorem is `IsMeasurableCardinal.isMahlo`, with explicit
object-level AC. Measurability retains the convention that kappa is
strictly above omega.

`NormalMeasureCofinality` proves the key contradiction for a normal,
nonprincipal, kappa-complete ultrafilter. If a member consists of ordinals
equipped with cofinal sequences of a fixed length mu below kappa, pressing
down each coordinate gives an ultrafilter member on which that coordinate
is constant. Completeness gives their simultaneous intersection. On this
intersection the cofinal sequences agree, hence their suprema agree.
Intersecting with the original domain makes this a singleton member,
contradicting nonprincipality. This formulation also handles an empty
index set without introducing a separate case.

`NormalMeasureRegulars` shows that such an ultrafilter contains all final
segments and the set of regular cardinals below kappa. For the latter,
restrict to limit ordinals, which belong to the normal filter. At any
nonregular point the cofinality is strictly lower: equality would itself
imply that the point is a cardinal and is regular. Pressing down cofinality
gives a fixed length and invokes the preceding contradiction.

A normal filter containing the final segments contains every club.
Consequently every filter member is stationary at a regular uncountable
cardinal. `MeasurableMahlo` applies the normalized measure from the previous
construction, obtains stationarily many regular cardinals, and combines
this with the existing regularity and strong-limit theorems.

## Validation

All three new modules compile in isolation and are exported from
`Foundation.lean`. `MeasurableMahloAudit.lean` checks six main declarations,
including `IsMeasurableCardinal.isMahlo`. All report only `propext`,
`Classical.choice`, and `Quot.sound`, without `sorryAx`. Object-level AC is
explicit in the main theorem. No full-project build was run.
