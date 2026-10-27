# Wilson's clique decomposition theorem

This Lean 4 project formalizes Wilson's theorem for clique decompositions. The statement is
the one of [`wilson_clique_decompositions.tex`](wilson_clique_decompositions.tex): for each
fixed $q\ge 2$, all sufficiently large complete graphs $K_n$ admit a partition of their edges
into copies of $K_q$ exactly when $q-1$ divides $n-1$ and $\binom q2$ divides $\binom n2$.

## Results

**Theorem 1.1** (`SimpleGraph.exists_isCliqueDecomposition_iff_dvd'`).
For each integer $q\ge2$, there exists $n_0$ such that, for every $n\ge n_0$,

$$
K_n\text{ has a }K_q\text{-decomposition}
\quad\Longleftrightarrow\quad
q-1\mid n-1\ \text{ and }\ \binom q2\mid\binom n2.
$$

`Challenge.lean` contains this statement with a placeholder. `Solution.lean` imports the
library and proves it by a reference to `SimpleGraph.exists_isCliqueDecomposition_iff_dvd`.
The library also names the least such threshold as
`SimpleGraph.cliqueDecompositionThreshold` and proves the equivalence at every order above it
in `SimpleGraph.exists_isCliqueDecomposition_iff_dvd_of_ge`. The threshold is not evaluated:
the approximate packing that the sufficiency proof uses comes from a matching theorem stated
with an existential degree scale, and the source note does not attempt a numerical threshold
either.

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

| Other library declarations | Meaning |
| --- | --- |
| `SimpleGraph.IsCliqueDecomposition` | A family of cliques covering every edge exactly once |
| `SimpleGraph.IsCliqueDecompositionThreshold` | The threshold of the theorem: the equivalence holds at every order above it |
| `SimpleGraph.cliqueDecompositionThreshold` | The least threshold of the theorem for a given clique size |
| `SimpleGraph.exists_isCliqueDecomposition_iff_dvd_of_ge` | The equivalence at every order above the threshold |
| `ExistenceOfDesigns.IsPairDecomposition` | The same notion written with finite sets of pairs |
| `ExistenceOfDesigns.isPairDecomposition_of_isCliqueDecomposition` | A clique decomposition of a complete graph is a pair decomposition |
| `ExistenceOfDesigns.isCliqueDecomposition_top_dvd` | A clique decomposition of $K_n$ forces the two divisibility conditions |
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
| `ExistenceOfDesigns.exists_finite_pair_absorber` | Every divisible graph has a finite absorber on additional vertices |
| `ExistenceOfDesigns.has_sparse_absorbers` | Sparse universal absorbers exist for every $q\ge3$ |
| `ExistenceOfDesigns.has_robust_clique_packings` | Sparse forbidden sets admit packings with a sparse leftover |
| `ExistenceOfDesigns.eventually_exists_reserve_covering_all_sparse_leftovers` | A reserve covers every sufficiently sparse leftover |
| `ExistenceOfDesigns.eventually_exists_of_sparse_absorbers_of_robust_packings_of_admissible` | The existence theorem for Steiner systems of strength two |
| `SimpleGraph.IsCliqueDivisible` | Degree and edge-count divisibility |
| `SimpleGraph.isCliqueDivisible_top_iff` | Complete-graph divisibility equals the arithmetic conditions |

## Files

| File | Contents |
| --- | --- |
| `wilson_clique_decompositions.tex` | Source note |
| `ExistenceOfDesigns/CliqueDecomposition.lean` | Graph decomposition predicate and elementary cases |
| `ExistenceOfDesigns/GraphDivisibility.lean` | Divisibility and subtraction of subgraphs |
| `ExistenceOfDesigns/Divisibility.lean` | Divisibility of pair decompositions |
| `ExistenceOfDesigns/CliqueDecompositionDivisibility.lean` | The bridge to pair decompositions and the necessity argument |
| `ExistenceOfDesigns/WilsonExistence.lean` | Wilson's theorem for clique decompositions |
| `ExistenceOfDesigns/DecompositionCounts.lean` | Degree counts, edge counts, and necessity |
| `ExistenceOfDesigns/IntegerSpan.lean` | Clique vectors and the four-cycle identity from Lemma 2.1 |
| `ExistenceOfDesigns/IntegerDegrees.lean` | Weighted degrees, total weight, and clique differences |
| `ExistenceOfDesigns/IntegerDivisibility.lean` | Divisibility of integer clique combinations |
| `ExistenceOfDesigns/IntegerDegreeReduction.lean` | Reduction to loop-free zero-degree vectors |
| `ExistenceOfDesigns/FourCycles.lean` | Alternating four-cycles and differences of weighted stars |
| `ExistenceOfDesigns/ZeroDegreeSpan.lean` | Elimination of edges away from two fixed vertices |
| `ExistenceOfDesigns/IntegerSpanCharacterization.lean` | The full integer-span characterization |
| `ExistenceOfDesigns/IterationThreshold.lean` | Threshold arithmetic for the final iteration |
| `ExistenceOfDesigns/SwitchParameters.lean` | The explicit prime used in finite switches |
| `ExistenceOfDesigns/AffineBlocks.lean` | Affine interpolation and multipartite decompositions |
| `ExistenceOfDesigns/SplittingSwitch.lean` | The two decompositions and vertex bound |
| `ExistenceOfDesigns/SwitchIntersections.lean` | Quadratic root counts and the intersection bound |
| `ExistenceOfDesigns/CliqueGraph.lean` | Clique graphs on specified vertex sets |
| `ExistenceOfDesigns/CliqueDecompositionMap.lean` | Transport of decompositions by vertex embeddings |
| `ExistenceOfDesigns/CliqueDecompositionGluing.lean` | Removing blocks and combining decompositions |
| `ExistenceOfDesigns/VertexGluing.lean` | Finite vertex gluing and its exact size |
| `ExistenceOfDesigns/GraphGluing.lean` | Intersection and decomposition of the embedded graphs |
| `ExistenceOfDesigns/CancellationSwitch.lean` | The canonical cancellation switch and its explicit size |
| `ExistenceOfDesigns/CancellationDecompositions.lean` | The two decompositions and their designated roots |
| `ExistenceOfDesigns/CancellationRoots.lean` | The common edge and the absence of extra edges between roots |
| `ExistenceOfDesigns/CancellationSwitchBlocks.lean` | Blocks of the cancellation switch and their intersections |
| `ExistenceOfDesigns/FinsetPairEquiv.lean` | Bijections preserving a pair of finite sets |
| `ExistenceOfDesigns/RootRelabeling.lean` | Extension of root bijections to fresh vertices |
| `ExistenceOfDesigns/CliqueGraphMap.lean` | Transport of the induced-root condition by graph maps |
| `ExistenceOfDesigns/RootedCancellationSwitch.lean` | Cancellation switches on prescribed roots |
| `ExistenceOfDesigns/RootedCancellationSwitchBlocks.lean` | Blocks of a rooted cancellation switch |
| `ExistenceOfDesigns/FreshEmbedding.lean` | Embeddings with fresh vertices |
| `ExistenceOfDesigns/FreshSwitches.lean` | Both switches on fresh vertices |
| `ExistenceOfDesigns/GraphVectors.lean` | Graph incidence vectors, counts, and divisibility |
| `ExistenceOfDesigns/SignedCliqueSums.lean` | Signed clique sums and positive and negative multiplicities |
| `ExistenceOfDesigns/CliqueSums.lean` | Incidence sums of clique multisets |
| `ExistenceOfDesigns/DecompositionVectors.lean` | Incidence sums and the two switch identities |
| `ExistenceOfDesigns/DecompositionFromVectors.lean` | Conversion of graph-valued clique sums into decompositions |
| `ExistenceOfDesigns/CliqueCopies.lean` | Indexed occurrences of cliques with natural multiplicities |
| `ExistenceOfDesigns/EdgeCopyPairing.lean` | Pairing copies through each edge and uniqueness of a near clique's old edge |
| `ExistenceOfDesigns/IncidenceVectorMap.lean` | Linear transport of clique and graph incidence vectors |
| `ExistenceOfDesigns/SplittingVectors.lean` | Finite switch block families, size bounds, and the attached signed identity |
| `ExistenceOfDesigns/SplittingOldVertices.lean` | Old vertices of an attached block |
| `ExistenceOfDesigns/SignedSplitting.lean` | Positive and negative copies after splitting |
| `ExistenceOfDesigns/SignedSplittingIntersections.lean` | Intersections of the split copies |
| `ExistenceOfDesigns/VertexFamilyGluing.lean` | Simultaneous attachment with fresh vertices for every copy |
| `ExistenceOfDesigns/GraphFamilyGluing.lean` | Intersections and edge-disjointness of distinct attachments |
| `ExistenceOfDesigns/SplittingFamily.lean` | Splitting switches on an indexed family of prescribed roots |
| `ExistenceOfDesigns/SplittingFamilyIntersections.lean` | Old-vertex intersection bounds for the attached switches |
| `ExistenceOfDesigns/PairDecomposition.lean` | Pair decompositions and their Steiner-system reading |
| `ExistenceOfDesigns/SteinerSystem.lean` | Steiner systems on a hypergraph |
| `ExistenceOfDesigns/IntegralDecomposition.lean` | The integral clique-design lattice |
| `ExistenceOfDesigns/IntegralDecompositionAlgebra.lean` | Algebra of the integral clique-design lattice |
| `ExistenceOfDesigns/SignedCliqueAlgebra.lean` | Nonnegative integer clique decompositions |
| `ExistenceOfDesigns/SignedCliquePresentation.lean` | Positive and negative clique occurrences with their matching |
| `ExistenceOfDesigns/AffineTransversal.lean` | Transversal designs and their orthogonal decompositions |
| `ExistenceOfDesigns/OrthogonalBooster.lean` | Orthogonal clique boosters |
| `ExistenceOfDesigns/CliqueHinge.lean` | Clique hinges and their joins |
| `ExistenceOfDesigns/IndependentHinge.lean` | Independent hinges |
| `ExistenceOfDesigns/IndependentHingeConstruction.lean` | Construction of independent hinges |
| `ExistenceOfDesigns/IndependentHingeExistence.lean` | Existence of independent hinges |
| `ExistenceOfDesigns/RootedHinge.lean` | Rooted hinges |
| `ExistenceOfDesigns/PrivateGadgets.lean` | Private gadgets for boosters and hinges |
| `ExistenceOfDesigns/PrivateBoosters.lean` | Private boosters for each occurrence |
| `ExistenceOfDesigns/PrivateHinges.lean` | Private hinges for each matched pair |
| `ExistenceOfDesigns/BoosterPorts.lean` | Ports of a booster |
| `ExistenceOfDesigns/RootedBooster.lean` | Rooted boosters |
| `ExistenceOfDesigns/TwoRootEmbedding.lean` | Embeddings of two roots with fresh other vertices |
| `ExistenceOfDesigns/Relabeling.lean` | Relabeling of root sets |
| `ExistenceOfDesigns/FiniteExtension.lean` | Flattening of extensions |
| `ExistenceOfDesigns/SignedCliqueSwitching.lean` | The global switching step of the absorber construction |
| `ExistenceOfDesigns/FiniteAbsorberAssembly.lean` | Assembly of finite signed absorbers |
| `ExistenceOfDesigns/FiniteAbsorber.lean` | Finite absorbers from signed clique presentations |
| `ExistenceOfDesigns/FiniteAbsorberExistence.lean` | Existence of a finite absorber for every divisible graph |
| `ExistenceOfDesigns/AbsorberEmbedding.lean` | Embedding of finite absorbers |
| `ExistenceOfDesigns/AbsorberEmbeddingGreedy.lean` | Greedy embedding of finite absorbers |
| `ExistenceOfDesigns/AbsorberEmbeddingLoad.lean` | Bounded load in the embedding of finite absorbers |
| `ExistenceOfDesigns/SparseAbsorberReduction.lean` | Reduction to efficient refiners |
| `ExistenceOfDesigns/SparseAbsorberAsymptotics.lean` | Asymptotics of the refiner iteration |
| `ExistenceOfDesigns/SparseAbsorberExistence.lean` | Sparse universal absorbers |
| `ExistenceOfDesigns/Absorption.lean` | Absorbers and the assembly of a decomposition |
| `ExistenceOfDesigns/ProofObligations.lean` | The interfaces of the existence argument |
| `ExistenceOfDesigns/CliqueHypergraph.lean` | The hypergraph of cliques on a vertex set |
| `ExistenceOfDesigns/CliqueOverlap.lean` | Overlap coefficients of clique families |
| `ExistenceOfDesigns/CliquePacking.lean` | Packing cliques with a local leave bound |
| `ExistenceOfDesigns/CliqueDeletion.lean` | Deleting vertices from a clique family |
| `ExistenceOfDesigns/CliqueReserve.lean` | Covering uncovered pairs inside a reserve |
| `ExistenceOfDesigns/ReserveMatching.lean` | Matchings that cover prescribed demands |
| `ExistenceOfDesigns/ReserveAsymptotics.lean` | Asymptotics of the reserve construction |
| `ExistenceOfDesigns/ReserveCovering.lean` | Reserves cover every sufficiently sparse leftover |
| `ExistenceOfDesigns/RandomSubset.lean` | Random subsets with controlled degrees and codegrees |
| `ExistenceOfDesigns/RandomCliqueReserve.lean` | Choosing a clique reserve |
| `ExistenceOfDesigns/RegularityBoost.lean` | Positive fractional template weights |
| `ExistenceOfDesigns/RegularityBoostWeighted.lean` | Weighted template weights |
| `ExistenceOfDesigns/RegularityBoostCopies.lean` | Copies of the fractional template |
| `ExistenceOfDesigns/RegularityBoostAsymptotics.lean` | Asymptotics of the fractional correction |
| `ExistenceOfDesigns/FractionalCliqueTemplates.lean` | Templates of local clique corrections |
| `ExistenceOfDesigns/FractionalCliqueCorrection.lean` | The local correction of a deficit |
| `ExistenceOfDesigns/RobustCliquePacking.lean` | Robust approximate clique packings |
| `ExistenceOfDesigns/AbsorptionReduction.lean` | Reduction to an absorber and a packing outside it |
| `ExistenceOfDesigns/ExistenceReduction.lean` | The final assembly of the existence argument |
| `ExistenceOfDesigns/Matching.lean` | The matching theorem used by the reserve covering |
| `ExistenceOfDesigns/Refiner*.lean` | The refiner machinery that turns finite absorbers into sparse universal absorbers |
| `ExistenceOfDesigns.lean` | Library entry point |
| `Challenge.lean` | Wilson's theorem with a proof placeholder |
| `Solution.lean` | Submission proof entry point |
| `comparator.json` | Target theorem and permitted axioms |

Source attribution, scope, automation, and review status are in
[`formalization.yaml`](formalization.yaml).

## Verification

`Challenge.lean` contains the complete target theorem using Mathlib and a graph decomposition
predicate. `comparator.json` specifies that theorem and permits `propext`, `Quot.sound`, and
`Classical.choice`. `Solution.lean` proves the same statement from the library.

## Build

Use the Lean version in `lean-toolchain`.

```sh
lake exe cache get
lake build
lake lint
lake shake ExistenceOfDesigns
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```
