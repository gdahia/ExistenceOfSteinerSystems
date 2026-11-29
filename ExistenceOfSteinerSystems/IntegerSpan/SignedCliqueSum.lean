/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.GraphVector
import ExistenceOfSteinerSystems.IntegerSpan.Characterization
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Signed clique representations of divisible graphs

The integer-span characterization gives an integer coefficient for every clique of size `q`. The
resulting finite signed sum is the starting point for the finite absorber construction.

## Main statements

* `IsCliqueDivisible.exists_sum_cliqueVector`: every divisible graph on at least `q + 2` vertices
  has a signed clique representation.
* `IsCliqueDivisible.exists_nat_sum_cliqueVector_eq_add`: the positive clique copies cover the
  graph and the negative copies together.
-/

public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private lemma cliqueSpan_eq_span_range (q : ℕ) :
    cliqueSpan α q = Submodule.span ℤ
      (Set.range (fun s : {s : Finset α // s.card = q} ↦ cliqueVector s.val)) := by
  unfold cliqueSpan
  apply congrArg (Submodule.span ℤ)
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  · rintro ⟨⟨s, hs⟩, rfl⟩
    exact ⟨s, hs, rfl⟩

private lemma mem_cliqueSpan_iff_exists_sum (q : ℕ) (w : Sym2 α → ℤ) :
    w ∈ cliqueSpan α q ↔
      ∃ c : {s : Finset α // s.card = q} → ℤ,
        ∑ s, c s • cliqueVector s.val = w := by
  rw [cliqueSpan_eq_span_range, Submodule.mem_span_range_iff_exists_fun]

/-- Every divisible graph on at least `q + 2` vertices has a signed clique representation. -/
lemma IsCliqueDivisible.exists_sum_cliqueVector {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.IsCliqueDivisible q) :
    ∃ c : {s : Finset α // s.card = q} → ℤ,
      ∑ s, c s • cliqueVector s.val = graphVector G := by
  apply (mem_cliqueSpan_iff_exists_sum q (graphVector G)).mp
  exact (mem_cliqueSpan_iff_isCliqueDivisibleVector q hq hcard (graphVector G)).mpr
    ((isCliqueDivisibleVector_graphVector_iff G q).mpr hG)

/-- Separate an integer clique combination into positive and negative multiplicities. -/
private lemma sum_toNat_sub_sum_neg_toNat_cliqueVector {q : ℕ}
    (c : {s : Finset α // s.card = q} → ℤ) :
    (∑ s, (c s).toNat • cliqueVector s.val) -
      (∑ s, (-c s).toNat • cliqueVector s.val) = ∑ s, c s • cliqueVector s.val := by
  rw [← Finset.sum_sub_distrib]
  congr with s
  rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]

/-- The positive clique copies cover the graph and the negative clique copies together. -/
lemma IsCliqueDivisible.exists_nat_sum_cliqueVector_eq_add {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.IsCliqueDivisible q) :
    ∃ m n : {s : Finset α // s.card = q} → ℕ,
      (∀ s, m s = 0 ∨ n s = 0) ∧
      (∑ s, m s • cliqueVector s.val) = graphVector G + ∑ s, n s • cliqueVector s.val := by
  obtain ⟨c, hc⟩ := hG.exists_sum_cliqueVector hq hcard G
  refine ⟨fun s ↦ (c s).toNat, fun s ↦ (-c s).toNat, ?_, ?_⟩
  · intro s
    grind
  · exact sub_eq_iff_eq_add.mp ((sum_toNat_sub_sum_neg_toNat_cliqueVector c).trans hc)

end SimpleGraph
