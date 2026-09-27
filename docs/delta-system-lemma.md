# The uncountable delta-system lemma

`IsDeltaSystem H r` means that any two **distinct** members of `H` have
intersection `r`. The definition allows empty and singleton families; the
existence theorem requires its output family to be uncountable.

`exists_uncountable_deltaSystem` proves, under explicit `HasChoice V`, that
every uncountable set of internally finite sets has an uncountable delta
subsystem. Uncountability means failure to inject into the internal omega.

The proof follows induction on finite size:

1. Slice the family by its finite cardinality. At least one slice is
   uncountable, since a countable union of countable sets is countable under AC.
2. If every point occurs in only countably many members, each countable history
   excludes only countably many candidates. Fresh recursion through `hartogs ω`
   selects pairwise disjoint members, giving root empty. The history itself is
   also excluded, so an empty member cannot be repeatedly selected.
3. Otherwise restrict to an uncountable family containing a common point.
   Deleting that point is injective and reduces every finite size by one.
   Apply induction, then put the point back into each member and the root.

The implementation is split into `DeltaSystems`, `DeltaSystemDisjoint`,
`DeltaSystemDeletion`, and `DeltaSystemLemma`. Cardinality preservation under
deletion and lifting of delta systems are proved without object-level AC;
countable union bounds and the uncountable selection explicitly use it.

Validation uses isolated compilation and `DeltaSystemAudit.lean`, covering
11 axiom checks, four definability checks, and the expanded theorem statement.
This is not a full-project build.
