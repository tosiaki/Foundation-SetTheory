# A continuum-sized almost disjoint family on omega

`exists_continuum_almostDisjointFamily` proves in internal ZF that there is
a family `A` of subsets of omega with `A ≋ 2 ^ omega`, each member of size
omega, and finite intersections between distinct members. There is no
object-level AC assumption.

`prefixBranch f` is the set of length-tagged restrictions of `f` to finite
ordinals, including length zero. The carrier is the already available set of
all finite natural-number sequences, which has an explicit countable coding
in ZF. This lets the construction reuse the existing coding theorem rather
than make countably many choices of finite-level enumerations. The family
itself uses only binary sequences.

Mapping each natural number to its tagged restriction is a bijection onto a
branch. Distinct infinite sequences have distinct branches. If the sequences
disagree at index `i`, a common prefix has length at most `i`; projection to
the length injects the intersection into `succ i`, proving it finite.

The family of branches therefore has cardinality `2 ^ omega`. A bijection
between omega and the countable prefix carrier transports the family to omega,
preserving cardinality, the size of each member, and finite intersections.

`IsCountableAlmostDisjointFamilyOn A X` packages the property of being a
family of countably infinite subsets of `X` with pairwise finite intersections.
The transport lemma applies to any bijection of carriers.

Validation: isolated compilation and `AlmostDisjointFamilyAudit.lean`, with
nine axiom checks, two definability checks, and the expanded existence theorem
checked without any choice hypothesis. This is not a full-project build.
