# Finite beth partition theorem

Target (in ZFC), for each natural number n:

\[
  \beth_n^+ \longrightarrow (\aleph_1)^{n+1}_{\aleph_0}.
\]

Here beth starts with beth_0 = omega. Colorings with at most countably
many colors give the stronger, more convenient formulation; the requested
statement about countably many nonempty partition blocks follows from it.

## Formalization status

`FinitePartitionRelation.lean` introduces the internal coloring relation,
the regular-cardinal pigeonhole lemma, the arity-one/base case, and the
conversion from colorings to literal partitions.

`FinitePatternRealization.lean` proves the cardinal bounds on small domains
and on coded triples (A,B,t), and constructs a one-stage enlargement of
exactly the same size as the seed. `FinitePatternChain.lean` proves capture
of small subsets in increasing regular-length chains, preservation of the
cardinal bound, and pattern closure of their union.

`ExtensiveOrdinalIteration.lean` constructs increasing chains by applying
an extensive operation after collecting the seed and all preceding stages.
`FinitePatternHull.lean` combines these results to construct an actual
pattern-closed superset of a seed of size 2^kappa, with exactly the same
cardinality. This completes the closure construction below. The internal
iteration may also enlarge at limit stages; continuity is unnecessary for
capture, and the cardinal bound is preserved.

`FreshOrdinalSequence.lean` constructs an injective sequence by repeatedly
choosing outside its preceding range. `EndHomogeneousSequence.lean` applies
this to a pattern-closed set and a fixed external point.

`FiniteSubsetTransport.lean` supplies exact-cardinality preimages and the
decomposition of a finite ordinal subset into its largest point and its
remaining points. `FinitePartitionTransfer.lean` proves the trace-coloring
transfer and the step from kappa^+ to (2^kappa)^+.

`FiniteBethPartition.lean` completes the induction for every internal
natural number, including zero, and gives both the coloring and literal
partition formulations. All choice assumptions are explicit; no admitted
lemma or new axiom is introduced.

## Successor step and size accounting

Suppose kappa is infinite, r is a positive finite integer, and
kappa^+ -> (aleph_1)^r_omega. Put lambda = 2^kappa, theta = kappa^+,
and Omega = lambda^+. Given c : [Omega]^(r+1) -> omega, construct M
contained in Omega, of size lambda, with the following property:

For A,B contained in M, each of size at most kappa, and any pattern
t : [A]^r -> omega realized by some z outside A union B, there is an
x in M outside A union B realizing that same pattern. Realization means
c(s union {x}) = t(s) for every s in [A]^r.

Build M as the union of an increasing theta-long sequence of sets of
size lambda. At each successor stage add one witness for every realized
triple (A,B,t) over the current set. The number of triples is at most
lambda: lambda^kappa = (2^kappa)^kappa = lambda, and there are at most
omega^kappa <= lambda patterns over any A. Choose the least witness in
the ordinal Omega, so no additional unbounded choice of representatives
is involved. Limit stages are unions; theta <= lambda keeps their size
at most lambda. Starting with a lambda-sized set ensures exact size.

Every A union B of size at most kappa contained in the final union is
captured by a stage, because theta is regular and greater than kappa.
Thus the union has the asserted property. The avoidance set B matters:
merely adding one witness for each pattern does not ensure the distinct
points needed in the next recursion.

Choose z in Omega outside M. Recursively construct distinct points
x_i in M for i < theta. At stage i use A = B = {x_j : j < i} and the
pattern s |-> c(s union {z}). The closure property supplies x_i outside
the previously chosen points such that

    c(s union {x_i}) = c(s union {z})    for all s in [A]^r.

Define d on [theta]^r by

    d(u) = c({x_i : i in u} union {z}).

By the induction hypothesis d has a homogeneous subset I of size
aleph_1. Its image H = {x_i : i in I} has exactly that size. For any
(r+1)-element subset of H, remove the point with greatest index i.
The remaining r points precede i; the recursive equality identifies
the original c-color with the d-color of their indices. Hence H is
c-homogeneous.

Apply this step with kappa = beth_n and r = n+1. The new ambient
cardinal is (2^beth_n)^+ = beth_(n+1)^+. The base n=0 is the regularity
of aleph_1: a countable coloring of its singletons has a fiber of size
aleph_1.

## Public results

- `HasChoice.finite_beth_partition`: the coloring relation displayed above.
- `HasChoice.finite_beth_partition_blocks`: every partition with at most
  countably many blocks has a homogeneous subset of exactly aleph_1 size.
  For exactly omega many blocks, pass the forward inequality of the given
  equinumerosity witness.
- `HasPartitionRelation.power_successor`: the reusable finite-arity
  successor transfer, allowing any color bound at most kappa.

The construction never assumes GCH. AC is explicit in the cardinal
arithmetic, regular successor cardinals, and small-union estimates.

## Validation

The new modules passed isolated Lean compilation. Axiom audits of the
sequence construction, transfer, and both final theorems report only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The pair case and the exactly-omega-block specialization also compile.
The public imports are in `Foundation.lean`; a full-project build was not run.
