# Successor-sized families with small agreement sets

For every infinite cardinal `κ`, `exists_successor_eventuallyDifferentFamily`
constructs under explicit `HasChoice V` a subfamily of `κ ^ κ` of cardinality
`hartogs κ` whose distinct members are eventually different. It uses the
existing `AreAlmostDisjointOn` and `IsAlmostDisjointFamilyOn` predicates for
functions, not the almost-disjoint-subset-family predicate.

`functionAgreementSet f g κ` is the set of coordinates where `f` and `g` agree.
`exists_successor_smallAgreementFamily` gives the requested conclusion that
every such agreement set for distinct members has cardinality strictly below
`κ`. No regularity assumption is imposed, so singular infinite cardinals are
included. The unrestricted statement fails at the finite cardinal one.

Given a history `H` of size at most `κ`, choose an injection `e : H -> κ`.
At coordinate `ξ`, consider only functions whose index under `e` is below `ξ`.
Their values at `ξ` form a set of size at most `|ξ|`, strictly smaller than
`κ`. Choose a value outside this set. The resulting function differs from
each `f` everywhere strictly above `e(f)`.

Apply this extension operation to every history of size below `hartogs κ`,
and use fresh ordinal recursion through `hartogs κ`. Eventual difference on
an infinite cardinal forces the selected function to be new. The resulting
range has the asserted successor cardinality. Agreement with any earlier
function is contained in the successor of its bounding index, hence has
cardinality below `κ`.

Validation uses isolated module compilation and
`EventuallyDifferentFamilyAudit.lean`: five axiom checks, the agreement-set
definability check, and examples for the expanded conclusion and for omega.
No full-project build is claimed.
