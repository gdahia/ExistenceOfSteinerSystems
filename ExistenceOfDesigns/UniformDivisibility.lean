/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDecomposition
public import ExistenceOfDesigns.Divisibility

/-! # Divisibility for uniform clique decompositions

For each set of fewer than `r` vertices, its degree must be a multiple of
the number of `r`-edges of a `k`-clique containing that set.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- The number of edges containing a specified set of vertices. -/
def subsetDegree (E : Finset (Finset α)) (s : Finset α) : ℕ :=
  (E.filter (s ⊆ ·)).card

/-- The divisibility conditions at every subset size below the uniformity. -/
def IsDivisible (r k : ℕ) (E : Finset (Finset α)) : Prop :=
  ∀ s : Finset α, s.card < r →
    (k-s.card).choose (r-s.card) ∣ subsetDegree E s

@[simp] lemma subsetDegree_empty_set (E : Finset (Finset α)) :
    subsetDegree E ∅ = E.card := by simp [subsetDegree]

@[simp] lemma subsetDegree_singleton (E : Finset (Finset α)) (v : α) :
    subsetDegree E {v} = Pseudorandom.degree E v := by
  simp [subsetDegree, Pseudorandom.degree]

lemma subsetDegree_powersetCard (r : ℕ) (b s : Finset α) (hs : s ⊆ b)
    (hsr : s.card ≤ r) :
    subsetDegree (b.powersetCard r) s = (b.card-s.card).choose (r-s.card) :=
  card_filter_powersetCard_subset s b r hs hsr

lemma subsetDegree_sdiff {E F : Finset (Finset α)} (hFE : F ⊆ E) (s : Finset α) :
    subsetDegree (E \ F) s = subsetDegree E s - subsetDegree F s := by
  unfold subsetDegree
  have heq : (E \ F).filter (s ⊆ ·) =
      E.filter (s ⊆ ·) \ F.filter (s ⊆ ·) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [heq, card_sdiff_of_subset (filter_subset_filter _ hFE)]

lemma IsDivisible.sdiff {r k : ℕ} {E F : Finset (Finset α)}
    (hE : IsDivisible r k E) (hF : IsDivisible r k F) (hFE : F ⊆ E) :
    IsDivisible r k (E \ F) := by
  intro s hs
  rw [subsetDegree_sdiff hFE]
  exact Nat.dvd_sub (hE s hs) (hF s hs)

lemma isDivisible_two_iff {k : ℕ} {E : Finset (Finset α)} :
    IsDivisible 2 k E ↔ ExistenceOfDesigns.IsPairDivisible k E := by
  constructor
  · intro h
    exact ⟨by simpa using h ∅ (by simp), fun v => by simpa using h {v} (by simp)⟩
  · intro h s hs
    have hcard : s.card = 0 ∨ s.card = 1 := by omega
    rcases hcard with hcard | hcard
    · have he : s = ∅ := card_eq_zero.mp hcard
      subst s
      simpa using h.1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp hcard
      simpa using h.2 v

lemma IsDecomposition.disjoint_edges {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) (hr : 0 < r) (hrk : r ≤ k) :
    ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint (b.powersetCard r) (c.powersetCard r) := by
  intro b hb c hc hbc
  apply h.2.1 _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hc)
  intro heq
  exact hbc (Finset.eq_of_powersetCard_eq ((h.1 b hb).trans (h.1 c hc).symm)
    (Nat.ne_of_gt hr) (by rw [h.1 b hb]; exact hrk) heq)

/-- Every actual clique decomposition satisfies all subset divisibility conditions. -/
theorem IsDecomposition.isDivisible {r k : ℕ} {E B : Finset (Finset α)}
    (h : IsDecomposition r k E B) (hr : 0 < r) (hrk : r ≤ k) :
    IsDivisible r k E := by
  intro s hs
  unfold subsetDegree
  rw [← h.2.2, filter_biUnion]
  rw [card_biUnion (fun b hb c hc hbc =>
    (h.disjoint_edges hr hrk b hb c hc hbc).mono (filter_subset _ _) (filter_subset _ _))]
  apply Finset.dvd_sum
  intro b hb
  by_cases hsb : s ⊆ b
  · change (k-s.card).choose (r-s.card) ∣ subsetDegree (b.powersetCard r) s
    rw [subsetDegree_powersetCard r b s hsb hs.le, h.1 b hb]
  · have hz : (b.powersetCard r).filter (s ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hse
      exact hsb (hse.trans (mem_powersetCard.mp he).1)
    simp [hz]

variable {β : Type*} [DecidableEq β]

lemma subsetDegree_map (f : α ↪ β) (E : Finset (Finset α)) (s : Finset α) :
    subsetDegree (E.map (mapEmbedding f).toEmbedding) (s.map f) = subsetDegree E s := by
  unfold subsetDegree
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro e _
  exact map_subset_map

/-- Injective relabeling, including isolated-vertex padding, preserves divisibility. -/
lemma IsDivisible.map [Finite α] {r k : ℕ} {E : Finset (Finset α)}
    (h : IsDivisible r k E) (f : α ↪ β) :
    IsDivisible r k (E.map (mapEmbedding f).toEmbedding) := by
  let := Fintype.ofFinite α
  classical
  intro s hs
  by_cases hsub : s ⊆ univ.map f
  · obtain ⟨t,_,ht⟩ := subset_map_iff.mp hsub
    rw [ht, card_map, subsetDegree_map]
    exact h t (by simpa only [ht, card_map] using hs)
  · obtain ⟨v,hvs,hv⟩ := not_subset.mp hsub
    have hz : (E.map (mapEmbedding f).toEmbedding).filter (s ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hse
      obtain ⟨e,_,rfl⟩ := mem_map.mp he
      exact hv (map_subset_map.mpr (subset_univ e) (hse hvs))
    simp [subsetDegree, hz]

end ExistenceOfDesigns.Uniform
