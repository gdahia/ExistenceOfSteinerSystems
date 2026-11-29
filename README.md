# Wilson's theorem for clique decompositions

Lean 4 formalization of Wilson's theorem for clique decompositions, in the form of Theorem 1.1 of
the note [`wilson_clique_decompositions.tex`](wilson_clique_decompositions.tex): for each fixed
$q \ge 2$, every complete graph $K_n$ with $n \ge 2^{2^{2^{10} q^3}}$ has a partition of its edges
into copies of $K_q$ exactly when $q - 1$ divides $n - 1$ and $\binom q2$ divides $\binom n2$.

## Results

**Theorem 1** (`SimpleGraph.exists_isCliqueDecomposition_iff_dvd`, Theorem 1.1 of the note). Let
$q \ge 2$ be an integer. Then, for every $n \ge 2^{2^{2^{10} q^3}}$,

$$
K_n\text{ has a }K_q\text{-decomposition}
\quad\Longleftrightarrow\quad
q-1\mid n-1\ \text{ and }\ \binom q2\mid\binom n2,
$$

where a $K_q$-decomposition of a graph $G$ is a family of $q$-cliques of $G$ such that every edge
of $G$ lies in exactly one of them (`SimpleGraph.IsCliqueDecomposition`), and $K_n$ is the
complete graph on `Fin n`.

The note proves the equivalence for every $n$ beyond a threshold $n_0(q)$ that it does not
evaluate. The library makes every constant of the sufficiency proof explicit: the degree threshold
of the pseudorandom matching theorem, the tolerance and threshold of the approximate packing, the
density and threshold of the random reserve, the size of the finite absorbers and the density of
the sparse absorbers. Together they give the threshold $2^{2^{2^{10} q^3}}$.

## Files

| Directory in `ExistenceOfSteinerSystems/` | Contents |
| --- | --- |
| `Hypergraph/` | Steiner systems, clique hypergraphs, Haxell's matching theorem, and the pseudorandom hypergraph matchings of Ehard, Glock and Joos with the nibble behind them |
| `FiniteProductSpace/` | Product distributions on finite sets, a Bernstein-type inequality, and concentration for random colorings |
| `Real/` | Eventual inequalities between real powers and logarithms |
| `SimpleGraph/` | Clique graphs on prescribed vertex sets, their transport, and degree and edge-count divisibility |
| `PairDecomposition/` | Pair decompositions, their divisibility and relabeling, and absorbers |
| `CliqueDecomposition/` | Clique decompositions, their transport and gluing, incidence vectors, and the necessity of the divisibility conditions |
| `Gluing/` | Attachment of graphs on fresh vertices |
| `Embedding/` | Embeddings with fresh vertices and extensions of root bijections |
| `IntegerSpan/` | The integer span of clique incidence vectors |
| `Switch/` | The splitting and cancellation switches |
| `SplittingFamily/` | Splitting switches on a family of roots |
| `IntegralDecomposition/` | Integral clique-design lattices and signed clique presentations |
| `Booster/` | Transversal designs and orthogonal clique boosters |
| `Hinge/` | Clique hinges and private hinges |
| `FiniteAbsorber/` | A finite absorber for every divisible graph |
| `SparseAbsorber/` | Sparse universal absorbers and efficient refiners |
| `ApproximatePacking/` | Robust approximate clique packings |
| `Reserve/` | Random clique reserves that cover every sparse leftover |
| `Absorption/` | The final assembly of the existence argument |
| `CompleteGraph.lean` | Theorem 1 |

[formalization.yaml](formalization.yaml) records the sources, the scope, the use of AI coding
agents and the review status.

## Verification

`Challenge.lean` imports only the Mathlib module `Mathlib.Combinatorics.SimpleGraph.Clique`. It
defines `SimpleGraph.IsCliqueDecomposition` as in the library and states Theorem 1 as
`SimpleGraph.exists_isCliqueDecomposition_iff_dvd'` with `sorry`.
`comparator.json` names this theorem, `ExistenceOfSteinerSystemsPalomar.Challenge` and
`ExistenceOfSteinerSystemsPalomar.Solution` as the modules to compare, no definitions, and
`propext`, `Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit in
`ExistenceOfSteinerSystemsPalomar/` rather than at the root, so that they do not clash with the
`Challenge` and `Solution` modules of other Palomar submissions.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statement, with the expected `sorry` warning.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
