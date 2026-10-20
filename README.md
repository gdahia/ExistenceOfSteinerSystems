# Existence of combinatorial designs

Lean 4 formalization of the full existence conjecture for combinatorial designs,
following [Delcourt–Postle's refined absorption proof](https://arxiv.org/abs/2402.17855),
with finite absorbers constructed using
[Delcourt–Kelly–Postle](https://arxiv.org/abs/2412.09710).

## Main result

For every fixed $2\le r<k$ and positive index $\lambda$, every sufficiently large $n$
satisfying

$$
\binom{k-i}{r-i}\mid\lambda\binom{n-i}{r-i}\qquad(0\le i<r)
$$

admits a family of **distinct** $k$-subsets of an $n$-element set such that each
$r$-subset belongs to exactly $\lambda$ blocks.

The library theorem is `Hypergraph.eventually_exists_isDesign_of_admissible` in
[`DesignExistence.lean`](ExistenceOfSteinerSystems/DesignExistence.lean).
Its statement in [`Challenge.lean`](Challenge.lean) and proof in
[`Solution.lean`](Solution.lean) are named
`Hypergraph.eventually_exists_isDesign_of_admissible'`.

`Hypergraph.IsDesign H r k λ` specifies the block sizes and exact incidence counts.
`SteinerSystems.Uniform.IsMultiplicityAdmissible r k λ n` expresses the binomial
conditions above. The conclusion uses a hypergraph on `Fin n` whose vertex set is
all of `Fin n`. The sufficiently-large threshold is existential, with no explicit
numerical bound.

## Clique-decomposition corollary

For every fixed $k$, every sufficiently large $n$ satisfying

$$
k-1\mid n-1,\qquad \binom{k}{2}\mid\binom{n}{2}
$$

admits a decomposition of the complete graph $K_n$ into cliques of size $k$.
[`DesignCorollaries.lean`](ExistenceOfSteinerSystems/DesignCorollaries.lean)
derives this from the main theorem with $r=2$ and $\lambda=1$, handling $k\le2$
directly. Its library name is
`SimpleGraph.eventually_exists_isCliqueDecomposition_of_designs`; the challenge
and solution retain the name
`SimpleGraph.eventually_exists_isCliqueDecomposition_of_admissible'`.

The library also retains the general Steiner-system theorem for $0<r\le k$,
including the boundary cases $r=1$ and $r=k$, in
[`UniformExistence.lean`](ExistenceOfSteinerSystems/UniformExistence.lean).
The earlier pairwise Steiner-system and clique-decomposition declarations,
including the corollaries for $n\equiv1\pmod{k(k-1)}$, remain available in
[`Wilson.lean`](ExistenceOfSteinerSystems/Wilson.lean).

## Proof structure

1. **Finite absorbers.** Polynomial transversal decompositions give orthogonal
   boosters. Integral decompositions and signed switching construct finite
   absorbers for divisible uniform hypergraphs, including labeled parallel edges.
2. **Sparse refined absorbers.** Induction on uniformity and geometric refinement
   produce sparse labeled refiners. Grouped placement and private edge replacement
   remove parallel labels while controlling participation. The resulting absorber
   has a fixed family of possible blocks, with bounded incidence through each
   $r$-set.
3. **Robust multiplicity packing.** Weighted pseudorandom matching gives approximate
   packings after locally sparse deletions. Threshold layers extend this to bounded
   edge multiplicities, using distinct blocks and avoiding prescribed block
   families of bounded incidence. The deletion tolerance is independent of the
   requested leftover accuracy.
4. **Reserve completion.** A sparse simple reserve completes the remaining
   multiplicity demands, avoiding the absorber's block family and previously
   chosen blocks. The unused reserve is simple and divisible.
5. **Exact assembly.** The absorber covers the unused reserve. The packing, reserve
   completion, and absorber use disjoint block families; their incidence counts
   sum to exactly $\lambda$ through each $r$-set.

Key modules in `ExistenceOfSteinerSystems/`:

| Modules | Contents |
| --- | --- |
| `UniformDesign.lean`, `UniformMultiplicityDivisibility.lean` | Design and admissibility definitions, necessary divisibility |
| `UniformIntegral*.lean`, `UniformFiniteAbsorber*.lean`, `UniformFiniteLabeled*.lean` | Integral decompositions and finite absorbers |
| `UniformRefiner*.lean`, `UniformGrouped*.lean`, `UniformColored*.lean` | Refinement, bounded participation, and simple conversion |
| `UniformRefined*.lean` | Sparse absorbers with a fixed bounded-incidence block family |
| `Matching.lean`, `FractionalMatchingSlack.lean`, `UniformForbidden*.lean` | Weighted matching and forbidden-block avoidance |
| `UniformMultiplicityPacking*.lean`, `UniformMultiplicityLayers.lean` | Robust approximate packing for bounded multiplicities |
| `ReserveMatching.lean`, `UniformReserve*.lean`, `UniformMultiplicityReserve*.lean` | Sparse reserves and multiplicity completion |
| `UniformDesign*.lean`, `DesignExistence.lean` | Exact assembly and the full existence theorem |
| `DesignCorollaries.lean`, `CliqueDecomposition.lean` | Clique decomposition as a corollary of design existence |
| `UniformExistence.lean`, `Wilson.lean` | Additional Steiner-system and congruence-class results |

## Reused formalizations

The proof uses two pinned matching formalizations:

- [Pseudorandom hypergraph matchings](https://github.com/jtraverso/pseudorandom-hypergraph-matchings),
  commit `3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f`
  ([Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-10-17-000004&version=1)).
  `PseudorandomLib.Theorem12` supplies the weighted matching theorem used for
  simultaneous local leftover bounds. Its cylinder concentration estimates also
  support random reserve construction.
- [lovasz-opus](https://github.com/ShengtongZhang-alt/lovasz-opus),
  commit `ee0085ddec79996279c7b52044659032e5cf8431`
  ([Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-09-26-000003&version=1)).
  The attributed Haxell proof is adapted in
  [`Prerequisites/Haxell.lean`](ExistenceOfSteinerSystems/Prerequisites/Haxell.lean)
  under Apache-2.0, with only its module header and imports changed. It supplies
  disjoint representatives for reserve completions.

## Verification and build

[`Challenge.lean`](Challenge.lean) imports Mathlib alone and contains two statement
placeholders: the full design theorem and its clique-decomposition corollary.
It repeats the definitions of `Hypergraph.IsDesign`,
`SteinerSystems.Uniform.IsMultiplicityAdmissible`, and
`SimpleGraph.IsCliqueDecomposition`. [`Solution.lean`](Solution.lean) proves both
statements using the library.

[`comparator.json`](comparator.json) selects these two theorems for comparison.
Their three shared definitions are checked transitively; there are no definition holes. It permits only `propext`, `Quot.sound`, and `Classical.choice`.
The library and solution contain no `sorry`; transitive axiom audits of the main
result and corollary report only those standard axioms. The full comparator,
including independent kernel checks, runs in Linux CI.

Lean and Mathlib are pinned to v4.35.0 in `lean-toolchain`, `lakefile.toml`, and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

The default build includes the library, challenge, and solution. The two challenge
placeholders produce `sorry` warnings. On Linux with `bwrap`, run
`scripts/verify-comparator.sh` for the full comparison used by CI.
Project metadata and statement mappings are recorded in
[`formalization.yaml`](formalization.yaml).
