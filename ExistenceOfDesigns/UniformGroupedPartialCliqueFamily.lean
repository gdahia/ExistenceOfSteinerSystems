/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialClique

/-! # Partial clique families indexed by groups of refinement pieces -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

lemma partialClique_mono_root {r : ℕ} {e root S : Finset α}
    (he : e ⊆ root) (hS : Disjoint root S) : partialClique r e S ⊆ partialClique r root S := by
  intro t ht
  obtain ⟨x, hxt, hxS, _⟩ := partialClique_fresh ht
  obtain ⟨htsub, htcard⟩ := mem_powersetCard.mp (mem_sdiff.mp ht).1
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨htsub.trans (union_subset_union_left he), htcard⟩, ?_⟩
  intro hpure
  exact disjoint_left.mp hS ((mem_powersetCard.mp hpure).1 hxt) hxS

omit [DecidableEq ι] in
lemma card_group_roots_le (A : Finset ι) (roots : ι → Finset α) (C h : ℕ)
    (hA : A.card ≤ C) (hroots : ∀ i ∈ A, (roots i).card ≤ h) :
    (A.biUnion roots).card ≤ C * h := by
  calc
    _ ≤ ∑ i ∈ A, (roots i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A, h := sum_le_sum hroots
    _ = A.card * h := by rw [sum_const, smul_eq_mul]
    _ ≤ C * h := Nat.mul_le_mul_right _ hA

omit [DecidableEq τ] in
/-- Every request is attached to a nonempty group of pieces, so its partial
clique is covered by the partial cliques of its individual incident roots. -/
lemma grouped_partialCliques_subset (r : ℕ) (I : Finset τ) (group : τ → Finset ι)
    (root : τ → Finset α) (roots : ι → Finset α) (fresh : τ → Finset α)
    (pieceFresh : ι → Finset α) (hne : ∀ j ∈ I, (group j).Nonempty)
    (hroot : ∀ j ∈ I, ∀ i ∈ group j, root j ⊆ roots i)
    (hshared : ∀ j ∈ I, ∀ i ∈ group j, pieceFresh i = fresh j)
    (hdisj : ∀ j ∈ I, ∀ i ∈ group j, Disjoint (roots i) (fresh j)) :
    I.biUnion (fun j => partialClique r (root j) (fresh j)) ⊆ (I.biUnion group).biUnion (fun i
        => partialClique r (roots i) (pieceFresh i)) := by
  intro e he
  obtain ⟨j, hj, he⟩ := mem_biUnion.mp he
  obtain ⟨i, hi⟩ := hne j hj
  refine mem_biUnion.mpr ⟨i, mem_biUnion.mpr ⟨j, hj, hi⟩, ?_⟩
  rw [hshared j hj i hi]
  exact partialClique_mono_root (hroot j hj i hi) (hdisj j hj i hi) he

/-- Shared fresh sets for grouped roots, with disjoint partial cliques and bounded mixed degree. -/
structure GroupedPartialCliqueEmbedding (r N T : ℕ) (I : Finset τ) (group : τ → Finset ι)
    (root : τ → Finset α) (roots : ι → Finset α) (Y : Finset α)
    (F : Finset (Finset α)) where
  /-- The fresh vertex set assigned to each component. -/
  fresh : τ → Finset α
  /-- The fresh vertex set assigned to each piece, shared within each group. -/
  pieceFresh : ι → Finset α
  fresh_subset : ∀ j ∈ I, fresh j ⊆ Y \ (group j).biUnion roots
  fresh_card : ∀ j ∈ I, (fresh j).card = N
  shared : ∀ j ∈ I, ∀ i ∈ group j, pieceFresh i = fresh j
  avoids : ∀ j ∈ I, Disjoint (partialClique r (root j) (fresh j)) F
  disjoint : (I : Set τ).Pairwise (fun j l =>
    Disjoint (partialClique r (root j) (fresh j)) (partialClique r (root l) (fresh l)))
  mixed : HasMixedDegreeBound r (I.biUnion group) roots pieceFresh T

namespace GroupedPartialCliqueEmbedding
variable {r N T : ℕ} {I : Finset τ} {group : τ → Finset ι}
  {root : τ → Finset α} {roots : ι → Finset α} {Y : Finset α} {F : Finset (Finset α)}
  (E : GroupedPartialCliqueEmbedding r N T I group root roots Y F)

omit [DecidableEq τ] in
lemma pieceFresh_subset (V : Finset α) (hY : Y ⊆ V) :
    ∀ i ∈ I.biUnion group, E.pieceFresh i ⊆ V := by
  intro i hi
  obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hi
  rw [E.shared j hj i hi]
  exact (E.fresh_subset j hj).trans (sdiff_subset.trans hY)

omit [DecidableEq τ] in
lemma pieceFresh_card : ∀ i ∈ I.biUnion group, (E.pieceFresh i).card = N := by
  intro i hi
  obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hi
  rw [E.shared j hj i hi, E.fresh_card j hj]

omit [DecidableEq τ] in
lemma root_disjoint_fresh : ∀ j ∈ I, ∀ i ∈ group j, Disjoint (roots i) (E.fresh j) := by
  intro j hj i hi
  apply disjoint_left.mpr
  intro v hvR hvS
  exact (mem_sdiff.mp (E.fresh_subset j hj hvS)).2 (mem_biUnion.mpr ⟨i, hi, hvR⟩)

omit [DecidableEq τ] in
lemma partial_degree_le (hr : 0 < r) (h : ℕ)
    (hne : ∀ j ∈ I, (group j).Nonempty)
    (hroot : ∀ j ∈ I, ∀ i ∈ group j, root j ⊆ roots i)
    (hsize : ∀ i ∈ I.biUnion group, (roots i).card ≤ h)
    (s : Finset α) (hs : s.card = r - 1) :
    subsetDegree (I.biUnion (fun j => partialClique r (root j) (E.fresh j))) s ≤ (2 ^ (r - 1) *
        T) * (h + N) := by
  apply (subsetDegree_mono (grouped_partialCliques_subset r I group root roots E.fresh E.pieceFresh
    hne hroot E.shared E.root_disjoint_fresh) s).trans
  apply E.mixed.partialClique_degree_le hr _ s hs
  intro i hi
  exact (card_union_le _ _).trans (by
    rw [E.pieceFresh_card i hi]
    exact Nat.add_le_add_right (hsize i hi) N)

end GroupedPartialCliqueEmbedding
end ExistenceOfDesigns.Uniform
