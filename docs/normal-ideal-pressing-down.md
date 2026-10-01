# Normal ideals and pressing down

`NormalIdealPressingDown` proves in ZF, for a proper ideal on any ordinal,
that closure under diagonal unions is equivalent to every regressive
function on an ideal-positive subset having an ideal-positive fiber.
It also states the equivalence in terms of a positive subset on which the
function is constant.

The forward implication assembles the fibers into a sequence and covers
the regressive domain by their diagonal union. The converse chooses the
least witnessing index for each member of a positive diagonal union.
This is a definable ordinal selection and does not use object-level AC.

`NormalUltrafilterPressingDown` gives the corresponding criterion for an
ultrafilter: every regressive function on a member has a fiber that is
itself a member, if and only if the ultrafilter is normal. The forward
direction uses the dual ideal; the converse applies pressing down to the
least failed diagonal-intersection index.

The existing conventions are unchanged: diagonal unions exclude zero,
diagonal intersections contain zero when it is in the ambient ordinal,
and a strictly regressive domain cannot contain zero.

## Normalization construction

`UltrafilterFunctionMinimum` rules out descending omega-sequences of
ordinal-valued functions modulo a cardinal-complete filter on an
uncountable cardinal. AC turns a nonempty family without a minimal member
into such a sequence, so every nonempty family has a strict-comparison
minimal member. No linear ordering of the raw functions is asserted:
distinct functions can agree on an ultrafilter member.

`UltrafilterUnboundedFunctions` defines unboundedness modulo an ultrafilter.
The identity function is unbounded for a nonprincipal cardinal-complete
ultrafilter. Any self-map which is not unbounded has a fiber in the
ultrafilter: on a member it takes at most a bounded set of values, and
completeness prevents all those fibers from being absent.

`NormalUltrafilterNormalization` chooses a minimal unbounded self-map and
pushes the original ultrafilter forward along it. For a regressive function
on a pushforward member, composition with the chosen map is smaller modulo
the original ultrafilter. Minimality makes this composition bounded modulo
the ultrafilter, and the preceding lemma gives a fiber in it. Its image
fiber belongs to the pushforward by the inverse-image definition, giving
the pressing-down criterion and hence normality. Outside the regressive
domain the composition is clamped to zero, keeping it an internal self-map.

The resulting pushforward is nonprincipal, cardinal-complete, and normal.
The original ultrafilter need not be normal. AC and the uncountability of
the cardinal are explicit assumptions. In particular, every measurable
cardinal admits a normal nonprincipal cardinal-complete ultrafilter.

## Validation

Both modules compile in isolation and are exported from `Foundation.lean`.
`NormalPressingDownAudit.lean` checks eight declarations, all reporting only
`propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`. The ambient
Lean choice axiom is distinct from object-level AC, which these results do
not assume. Compilation has only unused-section-assumption linter warnings.
No full-project build was run.

The three normalization modules also compile in isolation and are exported
from `Foundation.lean`. `NormalUltrafilterNormalizationAudit.lean` checks
six main declarations, including the normal-pushforward theorem and the
measurable-cardinal corollary. All report only `propext`, `Classical.choice`,
and `Quot.sound`, without `sorryAx`. There is one unused-section-assumption
warning for the tail membership lemma. No full-project build was run.
