/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformIntegralInduction
public import ExistenceOfSteinerSystems.UniformDivisibility

/-! # Integral clique decompositions in arbitrary uniformity

The Graver–Jurkat/Wilson integral-design theorem follows by induction on
uniformity and vertex count. The boundary case on `k + r` vertices uses an
explicit inclusion–exclusion inverse of the clique-incidence matrix.
-/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma integralDegree_indicator (V : Finset α) (r : ℕ)
    {L : Finset (Finset α)} (hL : L ⊆ V.powersetCard r) (s : Finset α) :
    integralDegree V r (fun e => if e ∈ L then 1 else 0) s =
      (subsetDegree L s : ℤ) := by
  unfold integralDegree
  have hsum :
      (∑ e ∈ V.powersetCard r, if s ⊆ e then (if e ∈ L then (1:ℤ) else 0) else 0) =
        ∑ e ∈ L, if s ⊆ e then 1 else 0 := by
    calc
      _ = ∑ e ∈ L, if s ⊆ e then (if e ∈ L then (1:ℤ) else 0) else 0 := by
        symm
        apply sum_subset hL
        intro e he hn
        simp [hn]
      _ = _ := by
        apply sum_congr rfl
        intro e he
        simp [he]
  rw [hsum, ← sum_filter, sum_const]
  simp [subsetDegree]

/-- Every divisible uniform hypergraph on at least `k + r` vertices has an
integer decomposition into complete `r`-graphs on `k` vertices. -/
theorem exists_integral_clique_decomposition [Fintype α] (r k : ℕ)
    (_hr : 0 < r) (hrk : r < k) (hn : k + r ≤ Fintype.card α)
    {L : Finset (Finset α)} (hL : L ⊆ univ.powersetCard r)
    (hdiv : IsDivisible r k L) :
    ∃ w : Finset α → ℤ, ∀ e ∈ univ.powersetCard r,
      (∑ b ∈ univ.powersetCard k, if e ⊆ b then w b else 0) =
        if e ∈ L then 1 else 0 := by
  have hd : IsIntegrallyDivisible univ r k (fun e => if e ∈ L then 1 else 0) := by
    intro s hs
    rw [integralDegree_indicator univ r hL s]
    by_cases hsr : s.card < r
    · exact_mod_cast hdiv s hsr
    · have heq : s.card = r := by omega
      simp [heq]
  simpa only [integralDegree] using exists_integral_decomposition_weighted r k univ
    hrk.le (by simpa using hn) _ hd

end SteinerSystems.Uniform
