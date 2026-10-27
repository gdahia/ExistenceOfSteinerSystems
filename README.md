# Wilson's clique decomposition theorem

This Lean 4 project formalizes Wilson's theorem for clique decompositions, in the form of
Theorem 1.1 of the note [`wilson_clique_decompositions.tex`](wilson_clique_decompositions.tex):
for each fixed $q\ge 2$, every sufficiently large complete graph $K_n$ has a partition of its
edges into copies of $K_q$ exactly when $q-1$ divides $n-1$ and $\binom q2$ divides $\binom n2$.

The necessity is a counting argument. A clique decomposition of $K_n$ is a Steiner system
$S(2,q,n)$, so the pairs of the blocks partition the pairs of the vertices. Each block
contributes $\binom q2$ pairs, which gives $\binom q2\mid\binom n2$, and each block through a
vertex contributes $q-1$ pairs at that vertex, which gives $q-1\mid n-1$.

The sufficiency follows the absorption approach that the source note describes. An integral
lattice argument gives, for every $q$-divisible graph $L$, a signed presentation of $L$ as a
sum of $q$-cliques with integer coefficients. Orthogonal boosters, that is the two
decompositions of a complete $q$-partite graph by affine and by quadratic blocks, together
with private hinges, turn the presentation into a finite graph $A$ with no edges inside the
original vertices such that both $A$ and $A\cup L$ decompose into $q$-cliques. Efficient
refiners place such absorbers inside the same complete graph with relative maximum degree
as small as desired, and therefore absorb every sparse graph of small relative degree. A
robust approximate packing of the complete graph outside the absorber leaves a graph of
small maximum degree, a random reserve covers every such leftover with reserve edges, and
the absorber absorbs the reserve. The case $q=2$ is the decomposition into single edges.

The source note replaces the absorber of Lemma 2.3 by an explicit construction from two
finite switches. The library proves the ingredients of that construction as well: the
integer-span characterization of Lemma 2.1, the splitting switch of Lemma 2.2(i) with both
of its decompositions and both intersection bounds, and the cancellation switch of
Lemma 2.2(ii) on prescribed roots, with fresh vertices outside the roots. These results are
not used in the sufficiency argument above, which uses the absorbers of Delcourt, Kelly and
Postle.

## Results

**Theorem 1** (`SimpleGraph.exists_isCliqueDecomposition_iff_dvd'`). Let $q\ge2$ be an
integer. Then there is $n_0$ such that, for every $n\ge n_0$,

$$
K_n\text{ has a }K_q\text{-decomposition}
\quad\Longleftrightarrow\quad
q-1\mid n-1\ \text{ and }\ \binom q2\mid\binom n2,
$$

where a $K_q$-decomposition of a graph $G$ is a family of $q$-cliques of $G$ such that every
edge of $G$ lies in exactly one of them (`SimpleGraph.IsCliqueDecomposition`), and $K_n$ is
the complete graph on `Fin n`.

This is Theorem 1.1 of the source note. The threshold $n_0$ is not evaluated: the approximate
packing that the sufficiency proof uses comes from a matching theorem stated with an
existential degree scale, and the source note does not attempt a numerical threshold either.

[Challenge.lean](ExistenceOfSteinerSystemsPalomar/Challenge.lean) contains this statement, under
the library name with a prime and with a `sorry` placeholder, together with the definition of
`SimpleGraph.IsCliqueDecomposition`.
[Solution.lean](ExistenceOfSteinerSystemsPalomar/Solution.lean) proves it by the library theorem
`SimpleGraph.exists_isCliqueDecomposition_iff_dvd`. The library and the solution contain no
`sorry`, and the theorem depends on no axioms other than `propext`, `Classical.choice` and
`Quot.sound`.

| Other library declarations | Meaning |
| --- | --- |
| `SimpleGraph.IsCliqueDecompositionThreshold` | The threshold of the theorem: the equivalence holds at every order above it |
| `SimpleGraph.cliqueDecompositionThreshold` | The least threshold of the theorem for a given clique size |
| `SimpleGraph.exists_isCliqueDecomposition_iff_dvd_of_ge` | The equivalence at every order above the least threshold |
| `ExistenceOfSteinerSystems.IsPairDecomposition` | The same notion written with finite sets of pairs |
| `ExistenceOfSteinerSystems.isPairDecomposition_of_isCliqueDecomposition` | A clique decomposition of a complete graph is a pair decomposition |
| `ExistenceOfSteinerSystems.isCliqueDecomposition_top_dvd` | A clique decomposition of $K_n$ forces the two divisibility conditions |
| `SimpleGraph.mem_cliqueSpan_iff_isCliqueDivisibleVector` | Lemma 2.1: the integer-span characterization for at least $q+2$ vertices |
| `SimpleGraph.four_cycle_mem_cliqueSpan` | Alternating four-cycles are integer combinations of clique vectors |
| `SimpleGraph.SplittingSwitch.isCliqueDecomposition_Q₀` | The first decomposition of the splitting switch |
| `SimpleGraph.SplittingSwitch.isCliqueDecomposition_Q₁` | The second decomposition of the splitting switch |
| `SimpleGraph.SplittingSwitch.card_inter_Q₀_le_one` | Other affine blocks meet the root block in at most one vertex |
| `SimpleGraph.SplittingSwitch.card_inter_Q₁_Q₀_le_two` | Quadratic blocks meet the root block in at most two vertices |
| `SimpleGraph.SplittingSwitch.card_vertices_le` | The switch has at most $q(q!+1)$ vertices |
| `SimpleGraph.CancellationSwitch.isCliqueDecomposition_Dplus` | The decomposition containing the positive root |
| `SimpleGraph.CancellationSwitch.isCliqueDecomposition_Dminus` | The decomposition containing the negative root |
| `SimpleGraph.CancellationSwitch.card_Qplus_inter_Qminus` | The root cliques share exactly two vertices when $q\ge2$ |
| `SimpleGraph.CancellationSwitch.exists_isCliqueDecomposition_pair_of_card_inter_eq_two` | A cancellation switch on any prescribed pair of roots |
| `SimpleGraph.SplittingFamily.disjoint_sdiff_cliqueGraph_oldVertices` | Distinct attachments have disjoint edges outside the old vertices |
| `ExistenceOfSteinerSystems.exists_finite_pair_absorber` | Every divisible graph has a finite absorber on additional vertices |
| `ExistenceOfSteinerSystems.has_sparse_absorbers` | Sparse universal absorbers exist for every $q\ge3$ |
| `ExistenceOfSteinerSystems.has_robust_clique_packings` | Sparse forbidden sets admit packings with a sparse leftover |
| `ExistenceOfSteinerSystems.eventually_exists_reserve_covering_all_sparse_leftovers` | A reserve covers every sufficiently sparse leftover |
| `ExistenceOfSteinerSystems.eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible` | The existence theorem for Steiner systems of strength two |
| `SimpleGraph.IsCliqueDivisible` | Degree and edge-count divisibility |
| `SimpleGraph.isCliqueDivisible_top_iff` | Complete-graph divisibility equals the arithmetic conditions |

## Files

The library directories hold the general theory first, then the stages of the proof. The
headline result is in a top-level file.

| File | Contents |
| --- | --- |
| `wilson_clique_decompositions.tex` | Source note |
| `ExistenceOfSteinerSystems/Hypergraph/` | Steiner systems, clique hypergraphs and their overlaps, Haxell's hypergraph matching theorem, and the matching theorem used by the approximate packing |
| `ExistenceOfSteinerSystems/SimpleGraph/` | Clique graphs on specified vertex sets, their transport by graph maps, and degree and edge-count divisibility |
| `ExistenceOfSteinerSystems/PairDecomposition/` | Pair decompositions, their Steiner-system reading, their divisibility and relabeling, and absorbers with the assembly step that uses them |
| `ExistenceOfSteinerSystems/CliqueDecomposition/` | The decomposition predicate, its transport and gluing, degree and edge counts, incidence vectors and sums, and the necessity of the divisibility conditions |
| `ExistenceOfSteinerSystems/Gluing/` | Attachment of graphs on fresh vertices, singly and in families, and the edge-disjointness of the attachments |
| `ExistenceOfSteinerSystems/Embedding/` | Embeddings with fresh vertices, extension of root bijections, flattening of finite extensions, and private fresh vertices for families of gadgets |
| `ExistenceOfSteinerSystems/IntegerSpan/` | Clique and graph incidence vectors, weighted degrees, four-cycles, and the integer-span characterization of Lemma 2.1 |
| `ExistenceOfSteinerSystems/Switch/` | The splitting switch of Lemma 2.2(i) with its prime and affine blocks, the cancellation switch of Lemma 2.2(ii) on prescribed roots, and both switches on fresh vertices |
| `ExistenceOfSteinerSystems/SplittingFamily/` | Splitting switches on an indexed family of roots, their intersections, and the signed identity of the attached copies |
| `ExistenceOfSteinerSystems/IntegralDecomposition/` | The integral clique-design lattice, nonnegative integer decompositions, and signed clique presentations |
| `ExistenceOfSteinerSystems/Booster/` | Transversal designs, orthogonal clique boosters, their ports, and rooted and private boosters |
| `ExistenceOfSteinerSystems/Hinge/` | Clique hinges, independent and rooted hinges, private hinges, and relabeling of root sets |
| `ExistenceOfSteinerSystems/FiniteAbsorber/` | Signed clique switching, a finite absorber for every divisible graph, and uniform bounds on its size |
| `ExistenceOfSteinerSystems/SparseAbsorber/` | Placement of finite absorbers with bounded load, sparse universal absorbers, and in `Refiner/` the efficient refiners: matchings, local stars, the star phase, edge pushes, multiplicity reduction, fake edges, and the iteration that yields sparse refiners |
| `ExistenceOfSteinerSystems/ApproximatePacking/` | Clique packings with a local leave bound, fractional corrections, regularity boosting, and robust approximate packings |
| `ExistenceOfSteinerSystems/Reserve/` | Random clique reserves with controlled degrees, and the covering of every sparse leftover |
| `ExistenceOfSteinerSystems/Absorption/` | The reduction to an absorber and a packing outside it, the iteration threshold, and the final assembly of the existence argument, also from sparse refiners |
| `ExistenceOfSteinerSystems/CompleteGraph.lean` | Wilson's theorem for clique decompositions of complete graphs |
| `ExistenceOfSteinerSystems.lean` | Library entry point |
| `ExistenceOfSteinerSystemsPalomar/Challenge.lean` | Wilson's theorem with a proof placeholder |
| `ExistenceOfSteinerSystemsPalomar/Solution.lean` | The proof of the statement of `Challenge.lean` |
| `comparator.json` | Target theorem and permitted axioms |

[formalization.yaml](formalization.yaml) records the sources, the scope, the use of
automation and the review status.

## Build

The Lean and Mathlib versions and the commit of `egj_pseudorandom` are pinned in
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake lint
```

The default build includes the library and the solution. `lake build Challenge` builds the
challenge, and its `sorry` warning is expected.

## Verification

`Challenge.lean` imports only the Mathlib module `Mathlib.Combinatorics.SimpleGraph.Clique`. It
defines `SimpleGraph.IsCliqueDecomposition` as the library does and states Theorem 1 with
`sorry`. [comparator.json](comparator.json) names this theorem,
`ExistenceOfSteinerSystemsPalomar.Challenge` and `ExistenceOfSteinerSystemsPalomar.Solution` as
the modules to compare, and `propext`, `Quot.sound` and `Classical.choice` as the permitted
axioms. The two modules sit in `ExistenceOfSteinerSystemsPalomar/` rather than at the root, so
that they do not clash with the `Challenge` and `Solution` modules of `egj_pseudorandom`, which
this project requires.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
