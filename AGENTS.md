# Agent instructions

This repository is a Lean 4 formalization submitted to the Palomar registry. The first part
covers how Lean code is written; the second covers the Palomar submission layout and metadata.

# Lean 4

Proofs should read like Mathlib. Write new code this way from the start, and
apply these rules to existing files when asked for a restyle, including code inherited from
another agent. When I flag a style issue in one file, fix it in every result of that file.

## Proofs

- Prefer `grind` to `omega`, and to `decide` for closed numeric side goals (`decide` stays for
  goals like `Nat.Prime 37`). Inline `(by grind : T)` when it shortens a proof. With casts of
  sums, `push_cast at *` first.
- Avoid `calc` when `rw` steps, `refine (…).trans ?_` or `apply le_trans` do the job. `calc`
  is fine, even preferred, for a real-analysis chain of (in)equalities or of reciprocal bounds
  that would otherwise hide in rewrites `at h` plus a heavily hinted `linarith`. Don't convert
  existing proofs to `calc` unless asked.
- No `show … by` or `show … from`. Write `(by tac : T)` in terms and `rw` lists. For `rw`, an
  ascription does not change the type `rw` sees, so restate the goal instead.
- Use tactic steps instead of lambdas with holes: `refine ⟨s, ?_⟩; intro v; apply …`, not
  `refine ⟨s, fun v ↦ … ?_⟩`; `apply sum_le_sum; grind`, not
  `exact sum_le_sum fun v _ ↦ hs v`. Closed lambdas inside `refine` are fine.
- Pointwise sum goals: `congr` or `congr with x`, not `sum_congr rfl fun x _ ↦ …`.
- Pointwise `ite`/case goals: plain `grind`, not `split_ifs <;> simp_all`.
- Few `have`s. Inline a single-use fact as `(by tac : T)` or as a hint to `linarith`/`grind`.
  Keep a `have` only when it is used several times, when the closer needs it in context, or
  when it names a meaningful mathematical step. A long run of `have`s means the proof should be
  split (see below).
- Inline evidence is at most one short tactic (`by simp`, `by grind`, `by positivity`). Never
  inline an `rw` chain or a multi-step proof inside another tactic step. If an auxiliary
  equation needs a rewrite chain, first try to remove the need for it (a better definition, or
  library lemmas that rewrite the goal directly), then make it a named lemma if it is general,
  and only then use a named `have`.
- Closing `simp`/`simpa` without `only` wherever the full simp set works. Non-closing
  `simp only` is fine.
- Destructure instead of numbered access: `fun (a, d) ↦ …`, `rintro ⟨a, d⟩`,
  `obtain ⟨h₁, h₂⟩`, not `p.1`/`p.2` or `h.2.2`. `Function.uncurry` is not a substitute.
  `.1`/`.2` on an `iff` is fine.
- Keep `induction … with | zero | succ`, and `left`/`right` followed by `exact`/`use`.
  `induction … using` needs the full name (`Finset.induction_on`) even under `open Finset`.
- No `--` comments inside proofs; docstrings only.
- Never raise `maxHeartbeats`; no `set_option` in proofs. No axioms, and no `sorry` outside
  the placeholders of `Challenge.lean`.

Before reporting a rewritten proof, grep it for `↦ ?_`, count the `have`s per goal, and
compare it with a file I have already accepted.

## Long proofs

Break long proofs into shorter, meaningful results. Split along the mathematical argument,
not by line or `have` count.

- Each extracted lemma states one natural intermediate result, ideally a fact the source
  paper's proof uses, and is named after its hypotheses and conclusion.
- Objects a proof builds with local `set`/`let` and then passes to helpers as equation
  hypotheses should become definitions, each with short lemmas about it. Helpers that need
  such equations are the sign of a missing definition.
- The main proof is then the skeleton of the argument, combining the extracted lemmas with
  three or four `have`s at most. Move `∀` after the colon into arguments with
  `induction … generalizing`.
- Don't cut bookkeeping that is inherent to the argument into small pieces just to shorten
  it; that is the unnatural kind of split. If no natural split exists, say so instead of
  forcing one.
- Prefer short, structural proofs from Mathlib lemmas over unfolding definitions or reproving
  facts, and search for the right lemma before introducing auxiliary machinery. `exact lemma …`
  when the goal matches a library result, `rw [lemma]` when the rewrite is the conceptual step,
  `simpa using h` over chains of trivial rewrites, `refine ⟨…, …⟩`/`constructor` when it
  exposes the structure, and focused `·` bullets for several subgoals.
- Avoid brittle proofs that rely on incidental simp lemmas, heavy unfolding, implementation
  details or large tactic searches. Prefer general lemmas to ones specialized to the current
  representation, and follow the proof idioms of analogous Mathlib code.
- Keep proofs concise, but not at the expense of clarity or robustness.
- A refactor does not change public statements. Check that, and that build, lint and
  `lake shake` pass, before reporting.

## Statements and names

- `theorem` only for headline results; auxiliary and API results are `lemma`.
- Quantifiers and hypotheses go before the colon: `{d} (hd : d < Q)`, not `: ∀ d < Q, …`.
- An argument is implicit when a later explicit argument determines it (`{A B}
  (hB : B.Nonempty) (hBA : #B ≤ #A)`). Keep it explicit when nothing later fixes it, in
  definitions, and for the main object of a theorem-level statement (e.g. the dense set).
- Omit casts that Lean inserts anyway; check with `rfl` that the shorter form is the same term.
  Keep a cast where dropping it changes the meaning (natural-number division).
- Prefer to specify properties of a plain family with `Prop` predicates joined by `∧` in the
  statement, instead of creating a structure. Relate it to the Mathlib notion with a lemma when
  one exists. Structures are allowed when more idiomatic and confirmed with me.
- Headline statements: explicit constants as helper definitions rather than `∃`. Name the
  constants after the paper's symbol or term (`beta`, `C`, `lambda₀`, namespaced when a symbol
  is reused), and inline expressions the paper does not name. Don't invent names.
- Mathlib-style descriptive snake_case names (`le_card_foo`, `exists_foo_eq`), not eponymous
  names, nouns, or `_upper_bound`/`_lower_bound`. The name of a main theorem mentions every
  salient part of its conclusion.
- Standard terminology, and the source paper's terms where it has one. Invented words like
  "fuel" are out.

## Mathlib

- Reuse Mathlib. Before adding a helper lemma, grep `.lake/packages/mathlib` for it.
- Before choosing a representation for a standard object, find Mathlib's structure and its
  conventions: e.g. hypergraphs are `Hypergraph α` (`V(H)`, `E(H)`, `∑ᶠ e ∈ E(H)`, `ncard`),
  not `Finset (Finset α)`. `Finset` may still be used internally for finite computations.

## Project structure

- Library files use the module system: `module`, `public import`, the module docstring, then
  `public section` (`@[expose]` where definitions must unfold).
- No grab-bag `Defs.lean`; split code into semantically meaningful modules.
- Small files that import only what they need, with minimal `public import`s; plain `import`
  when only proofs use a module. Minimize imports with `lake shake`.
- Named definitions for the central concepts, used throughout the library.

## Workflow

- Change files with the agent's file-editing tool, so every change shows as a reviewable diff:
  one edit per proof or hunk, a whole-file write for a rewrite, then a separate shell call only
  to compile. Never patch files with python, sed or heredoc scripts. Copying an unchanged file
  from a sibling repo with `cp`, `git mv` and `git rm` are fine.

## Documentation

Docstrings, READMEs and metadata are plain mathematical prose: short declarative sentences, no
em-dashes, no hedging or sales words, no bold slogans, and no mention of the instructions that
produced the text. Mathematics in LaTeX, Lean names in code spans.

# Palomar submission

This repo is a submission to the Palomar registry.

## Layout

- Check if it conforms to the recommended Palomar template.
- `Challenge.lean`: plain `import Mathlib`, statements with `sorry`, only Mathlib notions,
  definitions free of proof terms. Its docstring is terse: no "statements"/"proofs"
  subtitles, no list of declaration names, and it ends with "The proofs are in
  `Solution.lean`."
- `Solution.lean`: imports the library and redeclares the same names, each proved by a
  one-line reference to a differently named library theorem. Challenge names are the library
  names plus `'`.
- Both use the module system, as Palomar requires of every submitted `.lean` file. Also
  `comparator.json`, `formalization.yaml` (schema v0.4), an Apache-2.0 `LICENSE`, and
  toolchain v4.35.0-rc2 or later.
- Exactly three workflows: `lean_action_ci.yml` (plain `lean-action` build, plus `metadata` and
  `comparator` jobs that call `scripts/`; the comparator job builds, because
  `lake comparator` needs the built modules), `update.yml` (`mathlib-update-action`,
  `intermediate_releases: stable`, schedule commented out) and `create-release.yml`. No
  `docbuild/`, dependabot, Gemfile or validator tests.

## formalization.yaml

The rules are in section 3 of
<https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md>.
`scripts/validate-formalization.rb` checks only the version, licence, description and
leftover template values. The policy also requires:

- `sources[].type` is one of `paper`, `book`, `web discussion`, `folklore`, `original-proof`,
  `other` (`article` fails).
- `project.authors` and `project.responsible_maintainers` are lists of name strings, not
  mappings.
- `classification.arxiv` has 1 to 8 codes and `classification.msc2020` up to 8, from
  `PalomarRegistry/PalomarSubmission/taxonomies/`.
- `status.axioms` lists every axiom used, standard ones included.

Check against the upstream schema with
`uvx check-jsonschema --schemafile https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json formalization.yaml`.

Divergences list only differences in the statements. `related_formalizations` lists only
Mathlib and real dependencies, each saying how it is used. Review status is "unchecked" with
the note "Unreviewed" until I have read the statements. Disclose AI use truthfully under
`automation`, in the same plain style.

## README

An intro; `## Results` with **Theorem N** (`lean_name`) and a LaTeX statement; a paragraph on
`Solution.lean`/`Challenge.lean`; a table of other library declarations; a `## Files` table;
a pointer to `formalization.yaml`; `## Build`. A `## Verification` section says what
`Challenge.lean` and `comparator.json` contain, not what was run. Don't mention copying code
from other repos, and never claim that I reviewed something.
