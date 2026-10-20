/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformPartialCliquePoolEmbedding
public import ExistenceOfSteinerSystems.UniformPartialCliquePoolAsymptotics

/-! # Sparse simultaneous rooted partial clique embeddings -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter
universe u v

/-- Bounded roots of small codegree admit edge-disjoint partial cliques with
linearly bounded codegree, avoiding any graph of sufficiently small codegree. -/
theorem exists_partialClique_pool_embedding_constants (r h N : ℕ) (hr : 0 < r) (hN : 0 < N) :
    ∃ C : ℕ, 0 < C ∧ ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (ι : Type u) [DecidableEq ι] (I : Finset ι) (root : ι → Finset (Fin n))
        (D F : ℕ) (Fset : Finset (Finset (Fin n))) (Y : Finset (Fin n)),
        n ≤ 3*Y.card →
        0 < D → (D : ℝ) ≤ γ * n → (F : ℝ) ≤ ε * n →
        Fset ⊆ univ.powersetCard r →
        (∀ s, s.card = r - 1 → subsetDegree Fset s ≤ F) →
        (∀ i ∈ I, r - 1 ≤ (root i).card ∧ (root i).card ≤ h) →
        (∀ s, s.card = r - 1 → (I.filter (fun i => s ⊆ root i)).card ≤ D) →
        ∃ fresh : ι → Finset (Fin n),
          (∀ i ∈ I, fresh i ⊆ Y ∧ Disjoint (root i) (fresh i) ∧ (fresh i).card = N ∧
            Disjoint (partialClique r (root i) (fresh i)) Fset) ∧
          (I : Set ι).Pairwise (fun i j => Disjoint (partialClique r (root i) (fresh i))
            (partialClique r (root j) (fresh j))) ∧
          ∀ s, s.card = r - 1 →
            subsetDegree (I.biUnion (fun i => partialClique r (root i) (fresh i))) s ≤ C * D := by
  obtain ⟨T, hT, ε, γ, hε, hγ, hbudget⟩ := exists_partialClique_pool_budget_constants r h N hr hN
  let C := (2^(r-1) * T) * (h+N)
  refine ⟨C, by dsimp [C]; positivity, ε, γ, hε, hγ, ?_⟩
  filter_upwards [hbudget] with n hn
  intro ι _ I root D F Fset Y hY hD hDsmall hFsmall hFset hF hrootsize hdegree
  obtain ⟨hDT, hnum⟩ := hn Y.card hY D F hD hDsmall hFsmall
  obtain ⟨fresh, hfresh, hdisj, hmix⟩ := exists_partialClique_pool_embeddings_of_budget
    (univ : Finset (Fin n)) Y root Fset r N h D F (T*D) hr hDT (subset_univ _) hFset
    (fun s _ hs => hF s hs) (by simpa using hnum) I (fun _ _ => subset_univ _)
    hrootsize hdegree
  refine ⟨fresh, ?_, hdisj, ?_⟩
  · intro i hi
    refine ⟨(hfresh i hi).1.trans sdiff_subset, ?_, (hfresh i hi).2⟩
    apply disjoint_left.mpr
    intro x hxroot hxfresh
    exact (mem_sdiff.mp ((hfresh i hi).1 hxfresh)).2 hxroot
  · intro s hs
    have hwhole : ∀ i ∈ I, (root i ∪ fresh i).card ≤ h+N := by
      intro i hi
      exact (card_union_le _ _).trans (Nat.add_le_add (hrootsize i hi).2 (hfresh i hi).2.1.le)
    have hb := hmix.partialClique_degree_le hr hwhole s hs
    convert hb using 1 <;> dsimp [C] <;> ring

/-- Bounded roots of small codegree admit edge-disjoint partial cliques with
linearly bounded codegree, avoiding any graph of sufficiently small codegree. -/
theorem exists_partialClique_pool_embedding_constants_on (r h N : ℕ) (hr : 0 < r) (hN : 0 < N) :
    ∃ C : ℕ, 0 < C ∧ ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type v) [DecidableEq α] (ι : Type u) [DecidableEq ι]
        (V : Finset α) (hV : V.card = n) (I : Finset ι) (root : ι → Finset α)
        (D F : ℕ) (Fset : Finset (Finset α)) (Y : Finset α),
        Y ⊆ V → (∀ i ∈ I, root i ⊆ V) →
        n ≤ 3*Y.card →
        0 < D → (D : ℝ) ≤ γ * n → (F : ℝ) ≤ ε * n →
        Fset ⊆ V.powersetCard r →
        (∀ s, s.card = r - 1 → subsetDegree Fset s ≤ F) →
        (∀ i ∈ I, r - 1 ≤ (root i).card ∧ (root i).card ≤ h) →
        (∀ s, s.card = r - 1 → (I.filter (fun i => s ⊆ root i)).card ≤ D) →
        ∃ fresh : ι → Finset α,
          (∀ i ∈ I, fresh i ⊆ Y ∧ Disjoint (root i) (fresh i) ∧ (fresh i).card = N ∧
            Disjoint (partialClique r (root i) (fresh i)) Fset) ∧
          (I : Set ι).Pairwise (fun i j => Disjoint (partialClique r (root i) (fresh i))
            (partialClique r (root j) (fresh j))) ∧
          ∀ s, s.card = r - 1 →
            subsetDegree (I.biUnion (fun i => partialClique r (root i) (fresh i))) s ≤ C * D := by
  obtain ⟨T, hT, ε, γ, hε, hγ, hbudget⟩ := exists_partialClique_pool_budget_constants r h N hr hN
  let C := (2^(r-1) * T) * (h+N)
  refine ⟨C, by dsimp [C]; positivity, ε, γ, hε, hγ, ?_⟩
  filter_upwards [hbudget] with n hn
  intro α _ ι _ V hV I root D F Fset Y hYV hrootV hY hD hDsmall hFsmall hFset hF hrootsize hdegree
  obtain ⟨hDT, hnum⟩ := hn Y.card hY D F hD hDsmall hFsmall
  obtain ⟨fresh, hfresh, hdisj, hmix⟩ := exists_partialClique_pool_embeddings_of_budget
    V Y root Fset r N h D F (T*D) hr hDT hYV hFset
    (fun s _ hs => hF s hs) (by simpa only [hV] using hnum) I hrootV
    hrootsize hdegree
  refine ⟨fresh, ?_, hdisj, ?_⟩
  · intro i hi
    refine ⟨(hfresh i hi).1.trans sdiff_subset, ?_, (hfresh i hi).2⟩
    apply disjoint_left.mpr
    intro x hxroot hxfresh
    exact (mem_sdiff.mp ((hfresh i hi).1 hxfresh)).2 hxroot
  · intro s hs
    have hwhole : ∀ i ∈ I, (root i ∪ fresh i).card ≤ h+N := by
      intro i hi
      exact (card_union_le _ _).trans (Nat.add_le_add (hrootsize i hi).2 (hfresh i hi).2.1.le)
    have hb := hmix.partialClique_degree_le hr hwhole s hs
    convert hb using 1 <;> dsimp [C] <;> ring

end SteinerSystems.Uniform
