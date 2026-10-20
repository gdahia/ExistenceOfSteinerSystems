# Existence of Steiner systems

Lean 4 formalization of the existence of Steiner systems at every sufficiently large
admissible order, for arbitrary positive uniformity. The proof uses refined absorption,
following [Delcourt–Postle](https://arxiv.org/abs/2402.17855), with finite absorbers
constructed using [Delcourt–Kelly–Postle](https://arxiv.org/abs/2412.09710).

## Results

For every $0<r\le k$, every sufficiently large $n$ satisfying
$$
\binom{k-i}{r-i}\mid\binom{n-i}{r-i}\qquad(0\le i<r)
$$
admits a Steiner system $S(r,k,n)$: a family of $k$-subsets in which every
$r$-subset lies in exactly one block. The main theorem is
`Hypergraph.eventually_exists_isSteinerSystemOf_of_admissible` in
[`UniformExistence.lean`](ExistenceOfSteinerSystems/UniformExistence.lean).
It includes the cases $r=1$ and $r=k$.

For every $k$ and every sufficiently large admissible $n$, meaning
$k - 1 \mid n - 1$ and $\binom{k}{2} \mid \binom{n}{2}$, the edges of the complete graph
$K_n$ can be partitioned into cliques of size $k$. Equivalently, there is a Steiner system
$S(2, k, n)$: a family of $k$-subsets of an $n$-set such that every pair of distinct elements lies
in exactly one of them. This is `Hypergraph.eventually_exists_isSteinerSystem_of_admissible`,
and its form for clique decompositions is
`SimpleGraph.eventually_exists_isCliqueDecomposition_of_admissible`.

The original declarations `Hypergraph.eventually_exists_isSteinerSystem` and
`SimpleGraph.eventually_exists_isCliqueDecomposition` retain the hypothesis
$k(k - 1) \mid n - 1$ as corollaries.

`Hypergraph.IsSteinerSystem H k` says that the edges of `H` have `k` vertices each and that every
pair of distinct vertices of `H` lies in exactly one edge. Hypergraphs are Mathlib's `Hypergraph`.
A Steiner system is linear in the sense of Mathlib's `Hypergraph.IsLinear`
(`Hypergraph.IsSteinerSystem.isLinear`).

`SimpleGraph.IsCliqueDecomposition G k 𝒞` says that `𝒞` is a family of cliques of size `k` of `G`,
in the sense of Mathlib's `SimpleGraph.IsNClique`, and that every edge of `G` lies in exactly one
member of `𝒞`. The edges of a Steiner system on all of `α` decompose the complete graph
`(⊤ : SimpleGraph α)` into cliques of size `k`
(`Hypergraph.IsSteinerSystem.isCliqueDecomposition`), so the second form of the theorem follows
from the first.

For $k \le 1$ the admissibility conditions fail for $n \ge 2$, so the theorem has no hypothesis on
$k$. The theorem is proved for every $k$. For $k \ge 3$, the proof combines finite
refiners, sparse universal absorbers, and robust approximate clique packings.

`Hypergraph.IsSteinerSystemOf H r k` expresses unique coverage of every `r`-set.
In the namespace `SteinerSystems.Uniform`, `IsDecomposition r k`, `IsDivisible r k`,
and `IsAdmissible r k n` describe uniform clique decompositions, subset-degree divisibility,
and the conditions $\binom{k-i}{r-i}\mid\binom{n-i}{r-i}$ for every $i<r$.
Their strength-two specializations agree with the existing definitions.

`SteinerSystems.Uniform.exists_finite_absorber` proves that every divisible finite
`r`-uniform hypergraph has a finite rooted absorber whenever $0<r\le k$.
Every absorber edge contains a new vertex, and both the absorber alone and its union
with the prescribed hypergraph have decompositions into complete `r`-uniform hypergraphs
on `k` vertices. The theorem has no lower bound on the input order.
`Uniform.HasFiniteAbsorbers.exists_uniform_size` gives a common finite size bound
for all inputs on a fixed number of vertices.

`Uniform.exists_finite_labeled_absorber` also allows parallel edges with distinct
labels. Its absorber preserves the original labels, uses new labels for its own
edges, and has decompositions both with and without the input.
`Uniform.exists_bounded_finite_labeled_absorber` bounds both the additional vertices
and additional labels in terms of the input vertex and label counts, for fixed `r` and `k`.

## Files

| Files in `ExistenceOfSteinerSystems/` | Contents |
| --- | --- |
| `SteinerSystem.lean` | The predicate `IsSteinerSystem` |
| `CliqueDecomposition.lean` | The predicate `IsCliqueDecomposition`, and Steiner systems as clique decompositions |
| `Matching.lean` | Weighted matchings with simultaneous bounds on local leftovers |
| `ReserveMatching.lean` | A counting criterion for disjoint reserve completions, from Haxell's theorem |
| `PairDecomposition.lean` | Finite pair decompositions, their union, and conversion to Steiner systems |
| `Divisibility.lean` | Divisibility of decompositions and preservation under removing a packing |
| `Absorption.lean` | Completion of a packing using an absorber |
| `AbsorptionReduction.lean` | Exact reduction to an absorber and a sparse-leftover packing outside it and the reserve |
| `AffineTransversal.lean` | Transversal decompositions from affine and quadratic functions over finite fields |
| `OrthogonalBooster.lean` | Finite orthogonal clique boosters for every block size at least three |
| `CliqueHinge.lean` | Hinges extracted from boosters and composition through an intermediate clique |
| `Relabeling.lean` | Injective vertex relabeling of decompositions, boosters, and hinges |
| `RootedBooster.lean` | Boosters attached to prescribed cliques, with fresh vertices outside the root |
| `IndependentHinge*.lean`, `PrivateBoosters.lean`, `PrivateHinges.lean` | Independent hinges and simultaneous private gadgets with controlled port intersections |
| `IntegralDecomposition*.lean` | Integral clique decompositions of every divisible graph on at least `k + 2` vertices |
| `SignedClique*.lean`, `FiniteAbsorber*.lean` | Finite absorbers from signed clique decompositions, including padding for small orders |
| `UniformSteinerSystem.lean`, `UniformDecomposition.lean`, `UniformDivisibility.lean`, `UniformAdmissibility.lean` | Arbitrary-uniformity definitions, necessary divisibility, and compatibility with the pair definitions |
| `UniformTransversal*.lean`, `UniformBooster*.lean`, `UniformHinge*.lean`, `UniformPrivate*.lean` | Polynomial transversal decompositions and finite gadgets for every `0 < r ≤ k` |
| `UniformIntegral*.lean`, `UniformIncidence.lean` | General integral clique decompositions, using inclusion–exclusion and induction on links |
| `UniformSigned*.lean`, `UniformFiniteAbsorber*.lean` | Signed switching and finite absorber existence for arbitrary positive uniformity |
| `UniformFiniteLabeled*.lean` | Finite absorbers for labeled hypergraphs with parallel edges, relabeling, and uniform size bounds |
| `UniformAbsorber*.lean`, `UniformAbsorption.lean` | Rooted absorbers, uniform finite size bounds, and completion of packings |
| `UniformRefiner*.lean`, `UniformOmniAbsorberExistence.lean` | Edge-pushing, lower-uniformity refinement, multiplicity bounds, and sparse labeled refiners |
| `UniformGrouped*.lean`, `UniformColored*.lean` | Grouped and colored placement with bounded codegrees, used to replace parallel labels |
| `UniformReserve*.lean`, `UniformRobustCliquePacking.lean` | Sparse reserves and robust approximate decompositions for arbitrary uniformity |
| `UniformExistence.lean` | Sparse simple refiners, universal absorbers, and the general existence theorem |
| `CliqueHypergraph.lean` | Auxiliary clique hypergraph, exact degree counts, codegree bound, and decoding matchings |
| `CliquePacking.lean` | Locally sparse clique packings under explicit numerical hypotheses |
| `CliqueAsymptotics.lean` | Discharge of those hypotheses for sufficiently large complete graphs |
| `CliqueOverlap.lean` | Clique overlap counts controlled by a graph's maximum degree |
| `CliqueDeletion.lean` | Bounds on clique counts after deleting a graph of bounded maximum degree |
| `CliqueReserve.lean` | Covering a sparse leftover using disjoint clique completions in a reserve |
| `RandomSubset.lean` | Simultaneous concentration of uniform-hypergraph counts in a random subset |
| `RandomCliqueReserve.lean` | Reserve construction under an explicit probability bound |
| `ReserveAsymptotics.lean` | Existence of sparse clique reserves for all sufficiently large orders |
| `ReserveCovering.lean` | A reserve covers every disjoint leftover below a fixed maximum-degree tolerance |
| `FractionalClique*.lean`, `RegularityBoost*.lean`, `RobustCliquePacking.lean` | Fractional regularity boosting, integer rounding, and robust clique packings after sparse deletion |
| `RefinerAssembly.lean`, `AbsorberEmbedding*.lean`, `SparseAbsorber*.lean` | Assembly and bounded-load placement of finite absorbers from bounded-piece sparse refiners |
| `ProofObligations.lean`, `ExistenceReduction.lean`, `RefinerExistenceReduction.lean` | Exact prerequisite interfaces and the reduction of existence to sparse pair refiners |
| `RefinerEdgePush*.lean`, `RefinerLocalStar*.lean`, `RefinerMultiplicity*.lean` | Finite edge, star, and parallel-class refinement gadgets |
| `RefinerParticipation*.lean`, `RefinerFiniteIteration.lean`, `RefinerIterationPotential.lean` | Composition with bounded label participation and the degree budget for iteration |
| `RefinerSparseIteration.lean`, `RefinerSparseConversion.lean` | Sparse labeled refiners from a finite refinement step, followed by private fake-edge replacement |
| `Wilson.lean` | Wilson's theorem, for Steiner systems and for clique decompositions |

## Matching prerequisites

The proof development now reuses two pinned formalizations, with this project's Mathlib
version taking precedence over the matching library's release-candidate version:

* [Pseudorandom hypergraph matchings](https://github.com/jtraverso/pseudorandom-hypergraph-matchings),
  commit `3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f`,
  [PALOMAR-2026-10-17-000004 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-17-000004&version=1).
  We import `PseudorandomLib.Theorem12`, not its `Challenge` or `Solution` modules.
  `Pseudorandom.exists_matching_with_local_leave_bound` applies its weighted matching theorem
  to intersection weights. If auxiliary degrees lie between `(1 - η)Δ` and `Δ`, the matching
  leaves at most `(η + Δ^(-δ/(50r²))) |S|` vertices uncovered in each prescribed set `S`,
  subject to the theorem's codegree, size, and weight-mass conditions.
* [lovasz-opus](https://github.com/ShengtongZhang-alt/lovasz-opus),
  commit `ee0085ddec79996279c7b52044659032e5cf8431`,
  [PALOMAR-2026-09-26-000003 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-09-26-000003&version=1).
  Its Haxell proof is adapted in `Prerequisites/Haxell.lean`, with attribution and source
  commit recorded there. Only its module header and imports have been changed; upstream's
  legacy module cannot be imported directly by this project's module-system files.
  The reserve-matching corollary turns
  sufficiently many candidates per demand and a bound on total resource usage into
  pairwise disjoint representatives.

These matching results supply the packing and reserve steps of the absorption proof.
The application to complete graphs is proved: `SteinerSystems.eventually_exists_cliquePacking`
gives, for every fixed `k ≥ 3` and `η > 0`, a clique packing of every sufficiently large `K_n`
whose uncovered graph has degree at most `η(n - 1)` at every vertex.
The numerical matching hypotheses are discharged using asymptotic binomial-coefficient estimates.

`SteinerSystems.IsAbsorber.decompose_of_packing` proves the final assembly step:
a packing outside an absorber completes to a decomposition when its leftover lies in the
absorber's prescribed edge set. The proof checks the leftover's divisibility from the original
graph and the removed packing.

`SteinerSystems.eventually_exists_cliqueReserve` constructs a reserve for every fixed
reciprocal density `1/m` and all sufficiently large orders. Its vertex degrees are at most
`2(n - 1)/m`, and every pair has at least half the expected number of reserve completions.
The proof reuses the matching library's cylinder concentration estimates and discharges
the union bound using exponential decay. `exists_cliquePacking_covering_sparse_leftover`
verifies Haxell's resource-usage hypothesis by separating intersecting and disjoint pairs.
`eventually_exists_reserve_covering_all_sparse_leftovers` discharges the candidate-count
inequality uniformly: the same reserve works for every disjoint leftover whose maximum
degree is below a fixed positive multiple of the order.

The finite orthogonal booster ingredient is also proved in `exists_orthogonal_booster`.
The construction uses two transversal clique decompositions over a finite field:
affine functions and affine functions plus a quadratic term. Their blocks intersect
in at most two vertices. This specializes the booster ingredient from
[Delcourt–Kelly–Postle's short absorber proof](https://arxiv.org/abs/2412.09710).
`exists_rooted_orthogonal_booster` attaches such a booster to any prescribed clique;
every booster edge contains a fresh vertex. `IsOrthogonalBooster.exists_hinge` extracts
a hinge at any root pair. `IsCliqueHinge.join` composes two hinges through an intermediate
clique, retaining its pairs except the shared pair. Vertex relabeling preserves all these
decompositions. Independent hinges and simultaneous private booster ports are also proved.

`has_integral_decompositions` proves integral clique decompositions of divisible graphs on
at least `k + 2` vertices. `has_finite_absorbers` then completes the finite absorber theorem:
every divisible graph has a finite absorber with no edge entirely among the original vertices.
The construction pairs positive and negative clique occurrences and connects their booster
ports by independent hinges. Isolated-vertex padding removes the lower bound on the input order.

The `Uniform` construction uses polynomials of degree less than `r`, together with a
shift of degree `r`, to produce two transversal decompositions whose blocks intersect
in at most `r` vertices. Its integral theorem starts with an explicit inclusion–exclusion
inverse on `k + r` vertices, then extends to larger vertex sets by decomposing vertex links.
The signed switching and padding arguments produce the general finite absorber theorem.

For arbitrary uniformity, `Uniform.has_dense_sparse_omni` is proved by induction on `r`.
Edge-pushing supplies the first refinement phase; lower-uniformity omni-absorbers supply
the remaining phases. Multiplicity reduction and geometric iteration keep label
participation bounded. `Uniform.has_sparse_labeled_refiners` then gives sparse refiners.
Grouped placement shares each label's new vertices across its incident pieces, and a
bounded coloring controls the accumulated codegrees. Private fake-edge replacement
produces simple refiners, and finite absorbers produce sparse universal absorbers.
The proved reserve and robust packing theorems complete the existence proof.

`eventually_exists_absorption_reserve` connects the reserve, covering, and absorber assembly
steps to the exact Steiner-system conclusion. `has_robust_clique_packings` proves that deleting
a graph of sufficiently small relative maximum degree still permits packings with arbitrarily
small relative leftover maximum degree. Its deletion tolerance is fixed independently of the
requested leftover tolerance. The proof corrects fractional weights on clique templates,
rounds them to repeated edges, and applies the weighted matching theorem.

`HasSparsePairRefiners.hasSparseAbsorbers` converts bounded-piece sparse refiners into sparse
universal absorbers, with the embedding and asymptotic budgets proved.
`eventually_exists_of_sparse_pair_refiners_of_admissible` combines this conversion with the proved finite
absorbers, robust packings, and reserves to obtain the main existence conclusion.
`eventually_exists_of_weak_pair_refine_down_of_admissible` reduces this further to the finite
`HasWeakPairRefineDown` interface. Iteration halves the vertex set carrying the remainder,
while preserving a constant bound on label participation. A geometric degree budget makes
the accumulated reserve arbitrarily sparse. Private fake-edge replacement then removes
parallel labels. `has_weak_pair_refine_down` supplies the finite step by composing
edge-pushing, star refinement, and multiplicity reduction. This closes the main theorem.
The matching route uses the weighted matching theorem for sparse leftovers and Haxell's theorem
for reserve completions, without requiring the full nibble-with-reserves theorem.

A search of Palomar's registry on 2026-10-20 also found
[near-regular hypergraph matchings](https://palomar-registry.org/entry?id=PALOMAR-2026-10-15-000011&version=1)
and [Dross's fractional triangle decompositions](https://palomar-registry.org/entry?id=PALOMAR-2026-10-15-000008&version=1).
The former gives global approximate coverage; the latter concerns triangles and fractional
weights. Neither is used for the finite absorber construction. Registry searches for
`absorber`, `absorption`, `Keevash`, `Steiner`, `Wilson`, `nibble`, `Haxell`, `transversal`,
`decomposition`, and MSC `05B` did not locate a registered proof of general design existence
or the required absorber theorem.

## Verification

`Challenge.lean` states the two forms of Wilson's theorem for all admissible orders as
`Hypergraph.eventually_exists_isSteinerSystem_of_admissible'` and
`SimpleGraph.eventually_exists_isCliqueDecomposition_of_admissible'`. It also retains
`Hypergraph.eventually_exists_isSteinerSystem'` and
`SimpleGraph.eventually_exists_isCliqueDecomposition'` for the congruence-class corollaries.
These four statements use `sorry` placeholders. The module imports Mathlib alone and repeats
the definitions of `Hypergraph.IsSteinerSystem` and `SimpleGraph.IsCliqueDecomposition`.
`Solution.lean` proves the same four statements using their unprimed library declarations.

`comparator.json` sets up the comparison of the two modules: it names all four theorems and permits
only the axioms `propext`, `Quot.sound` and `Classical.choice`. A comparator checks that each
declaration in `Solution` has the same statement as in `Challenge` and that its proof uses no other
axioms. The library and solution proofs contain no `sorry`; their axiom audits report only
the three permitted standard axioms. The full comparator runs in Linux CI.
The general theorem `Hypergraph.eventually_exists_isSteinerSystemOf_of_admissible`
and its sparse refiner and absorber prerequisites also pass transitive axiom audits
with only these three standard axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library, challenge, and solution. Only the statement
placeholders in `Challenge.lean` produce `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
