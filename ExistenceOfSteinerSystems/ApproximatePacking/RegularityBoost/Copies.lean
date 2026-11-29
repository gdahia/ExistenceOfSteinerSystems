/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ExistenceOfSteinerSystems.Hypergraph.Matching
import Mathlib.Tactic.Lemma

/-!
# Repeated hyperedges with private vertices

A family indexed with repetitions can be made into a simple hypergraph by
adjoining a different private vertex to each copy. Matchings project back to
matchings of the original edges, and prescribed vertex sets contain only
original vertices. Consequently the weighted matching theorem applies even
though private vertices have degree one.

## Main definitions

* `taggedEdge`: an edge with the index of its copy adjoined as a private vertex.
* `taggedCopies`: the simple hypergraph realizing all the indexed copies.
* `untagMatching`: the projection of a family of tagged copies onto the original edges.

## Main statements

* `exists_matching_of_repeated_edges`: the local matching theorem for an indexed family with
  repeated edges.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- Adjoin the index of this copy as a private vertex. -/
def taggedEdge (L : I → Finset V) (i : I) : Finset (V ⊕ I) :=
  insert (Sum.inr i) ((L i).map Function.Embedding.inl)

@[simp] private lemma inl_mem_taggedEdge (L : I → Finset V) (i : I) (v : V) :
    Sum.inl v ∈ taggedEdge L i ↔ v ∈ L i := by
  simp [taggedEdge]

@[simp] private lemma inr_mem_taggedEdge (L : I → Finset V) (i j : I) :
    Sum.inr j ∈ taggedEdge L i ↔ j = i := by
  simp [taggedEdge]

private lemma taggedEdge_injective (L : I → Finset V) : Function.Injective (taggedEdge L) := by
  intro i j h
  have hi : Sum.inr i ∈ taggedEdge L i := by simp
  rw [h] at hi
  simpa using hi

private lemma card_taggedEdge (L : I → Finset V) (i : I) :
    (taggedEdge L i).card = (L i).card + 1 := by
  simp [taggedEdge]

variable [Fintype I]

/-- The simple hypergraph realizing all the indexed copies. -/
def taggedCopies (L : I → Finset V) : Finset (Finset (V ⊕ I)) :=
  univ.image (taggedEdge L)

private lemma taggedCopies_uniform {L : I → Finset V} {r : ℕ}
    (hL : ∀ i, (L i).card = r) :
    IsUniform (taggedCopies L) (r + 1) := by
  intro Q hQ
  obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
  rw [card_taggedEdge, hL]

@[simp] private lemma card_taggedCopies (L : I → Finset V) :
    (taggedCopies L).card = Fintype.card I := by
  rw [taggedCopies, card_image_of_injective _ (taggedEdge_injective L), card_univ]

private lemma taggedCopies_filter_card (L : I → Finset V) (p : Finset (V ⊕ I) → Prop)
    [DecidablePred p] :
    ((taggedCopies L).filter p).card = (univ.filter (fun i => p (taggedEdge L i))).card := by
  rw [taggedCopies, filter_image, card_image_of_injective _ (taggedEdge_injective L)]

private lemma degree_taggedCopies_inl (L : I → Finset V) (v : V) :
    degree (taggedCopies L) (Sum.inl v) = (univ.filter (fun i => v ∈ L i)).card := by
  unfold degree
  rw [taggedCopies_filter_card]
  simp only [inl_mem_taggedEdge]

@[simp] private lemma degree_taggedCopies_inr (L : I → Finset V) (i : I) :
    degree (taggedCopies L) (Sum.inr i) = 1 := by
  unfold degree
  rw [taggedCopies_filter_card]
  have hs : univ.filter (fun j => Sum.inr i ∈ taggedEdge L j) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, inr_mem_taggedEdge, true_and, mem_singleton]
    exact eq_comm
  rw [hs, card_singleton]

private lemma codegree_taggedCopies_inl (L : I → Finset V) (v w : V) :
    codegree (taggedCopies L) (Sum.inl v) (Sum.inl w) =
      (univ.filter (fun i => v ∈ L i ∧ w ∈ L i)).card := by
  unfold codegree
  rw [taggedCopies_filter_card]
  simp only [inl_mem_taggedEdge]

private lemma codegree_taggedCopies_inr_left_le (L : I → Finset V) (i : I) (w : V ⊕ I) :
    codegree (taggedCopies L) (Sum.inr i) w ≤ 1 := by
  exact (codegree_le_degree _ _ _).trans_eq (degree_taggedCopies_inr L i)

private lemma codegree_taggedCopies_inr_right_le (L : I → Finset V) (v : V ⊕ I) (i : I) :
    codegree (taggedCopies L) v (Sum.inr i) ≤ 1 := by
  have hsym : codegree (taggedCopies L) v (Sum.inr i) =
      codegree (taggedCopies L) (Sum.inr i) v := by
    unfold codegree
    congr 2
    funext Q
    exact propext and_comm
  rw [hsym]
  exact codegree_taggedCopies_inr_left_le L i v

/-- Project a subfamily of tagged copies onto its original edges. -/
def untagMatching (L : I → Finset V) (M : Finset (Finset (V ⊕ I))) :
    Finset (Finset V) :=
  (univ.filter (fun i => taggedEdge L i ∈ M)).image L

private lemma untagMatching_subset (L : I → Finset V) (M : Finset (Finset (V ⊕ I))) :
    untagMatching L M ⊆ univ.image L := by
  exact image_subset_image (filter_subset _ _)

private lemma untagMatching_isMatching (L : I → Finset V) {M : Finset (Finset (V ⊕ I))}
    (hM : IsMatching M) : IsMatching (untagMatching L M) := by
  intro Q hQ R hR hQR
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hR
  have hij : taggedEdge L i ≠ taggedEdge L j := by
    intro h
    exact hQR (congrArg L (taggedEdge_injective L h))
  have hdis := hM _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 hij
  apply disjoint_left.mpr
  intro v hvi hvj
  exact disjoint_left.mp hdis
    ((inl_mem_taggedEdge L i v).mpr hvi) ((inl_mem_taggedEdge L j v).mpr hvj)

private lemma mem_untagMatching_union (L : I → Finset V)
    {M : Finset (Finset (V ⊕ I))} (hM : M ⊆ taggedCopies L) (v : V) :
    v ∈ (untagMatching L M).biUnion id ↔ Sum.inl v ∈ M.biUnion id := by
  constructor
  · intro hv
    obtain ⟨Q, hQ, hvQ⟩ := mem_biUnion.mp hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
    exact mem_biUnion.mpr ⟨taggedEdge L i, (mem_filter.mp hi).2,
      (inl_mem_taggedEdge L i v).mpr hvQ⟩
  · intro hv
    obtain ⟨Q, hQ, hvQ⟩ := mem_biUnion.mp hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hM hQ)
    exact mem_biUnion.mpr ⟨L i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hQ⟩, rfl⟩,
      (inl_mem_taggedEdge L i v).mp hvQ⟩

private lemma untagMatching_leave_card (L : I → Finset V)
    {M : Finset (Finset (V ⊕ I))} (hM : M ⊆ taggedCopies L) (S : Finset V) :
    (S \ (untagMatching L M).biUnion id).card =
      (S.map Function.Embedding.inl \ M.biUnion id).card := by
  have hsets : (S \ (untagMatching L M).biUnion id).map Function.Embedding.inl =
      S.map Function.Embedding.inl \ M.biUnion id := by
    ext x
    cases x with
    | inl v =>
      simp only [mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
        exists_eq_right, mem_sdiff]
      rw [mem_untagMatching_union L hM v]
    | inr i => simp
  rw [← hsets, card_map]

/-- The local matching theorem for an indexed family allowing repeated edges.
The private vertices increase the uniformity by one; only the original vertex
sets require lower degree bounds. -/
theorem exists_matching_of_repeated_edges
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : ℕ) (hr : 1 ≤ r) :
    ∃ Δ₀ : ℝ, ∀ Δ : ℝ, Δ₀ ≤ Δ →
    ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
      (L : I → Finset V),
      (∀ i, (L i).card = r) →
      (∀ v, ((univ.filter (fun i => v ∈ L i)).card : ℝ) ≤ Δ) →
      (∀ v w, v ≠ w →
        ((univ.filter (fun i => v ∈ L i ∧ w ∈ L i)).card : ℝ) ≤ Δ ^ (1 - δ)) →
      (Fintype.card I : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      ∀ (J : Type) [Fintype J] (S : J → Finset V) (η : ℝ),
      (∀ j, ∀ v ∈ S j,
        (1 - η) * Δ ≤ ((univ.filter (fun i => v ∈ L i)).card : ℝ)) →
      (Fintype.card J : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * (r + 1) ^ 2)) ^ 2)) →
      (∀ j, (r + 1 : ℝ) * Δ ^ (1 + δ) ≤ (1 - η) * Δ * (S j).card) →
      ∃ M ⊆ univ.image L, IsMatching M ∧
        ∀ j, ((S j \ M.biUnion id).card : ℝ) ≤
          (η + Δ ^ (-(δ / (50 * (r + 1) ^ 2)))) * (S j).card := by
  refine ⟨max (Real.exp (2 ^ 24 * (r + 1 : ℕ) ^ 4 / δ ^ 2)) 1, ?_⟩
  intro Δ hΔ V I _ _ _ _ L huni hmax hcode hcard J _ S η hmin hJ hmass
  have hΔ1 : 1 ≤ Δ := (le_max_right _ _).trans hΔ
  have hpow1 : 1 ≤ Δ ^ (1 - δ) :=
    Real.one_le_rpow hΔ1 (by linarith)
  let T : J → Finset (V ⊕ I) := fun j => (S j).map Function.Embedding.inl
  have htagmax : ∀ v, (degree (taggedCopies L) v : ℝ) ≤ Δ := by
    intro v
    cases v with
    | inl v => simpa only [degree_taggedCopies_inl] using hmax v
    | inr i => simpa only [degree_taggedCopies_inr, Nat.cast_one] using hΔ1
  have htagcode : ∀ v w, v ≠ w →
      (codegree (taggedCopies L) v w : ℝ) ≤ Δ ^ (1 - δ) := by
    intro v w hvw
    cases v with
    | inl v =>
      cases w with
      | inl w =>
        simpa only [codegree_taggedCopies_inl] using
          hcode v w (fun h => hvw (congrArg Sum.inl h))
      | inr i =>
        exact (Nat.cast_le.mpr (codegree_taggedCopies_inr_right_le L _ i)).trans
          (by simpa using hpow1)
    | inr i =>
      exact (Nat.cast_le.mpr (codegree_taggedCopies_inr_left_le L i w)).trans
        (by simpa using hpow1)
  have htagmin : ∀ j, ∀ v ∈ T j, (1 - η) * Δ ≤ (degree (taggedCopies L) v : ℝ) := by
    intro j v hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    exact (hmin j w hw).trans_eq (congrArg Nat.cast (degree_taggedCopies_inl L w)).symm
  have htagmass : ∀ j, ((r + 1 : ℕ) : ℝ) * Δ ^ (1 + δ) ≤
      weight (fun Q => ((Q ∩ T j).card : ℝ)) (taggedCopies L) := by
    intro j
    rw [weight_inter_card]
    calc
      _ ≤ (1 - η) * Δ * (S j).card := by simpa using hmass j
      _ = ∑ _v ∈ T j, (1 - η) * Δ := by simp [T, mul_comm]
      _ ≤ _ := sum_le_sum (fun v hv => htagmin j v hv)
  obtain ⟨M, hMH, hM, hleave⟩ :=
    exists_matching_with_local_leave_bound δ hδ0 hδ1 (r + 1) (by omega)
      ((le_max_left _ _).trans hΔ) (V ⊕ I) (taggedCopies L)
      (taggedCopies_uniform huni) htagmax htagcode (by simpa using hcard)
      J T η htagmin (by simpa using hJ) htagmass
  refine ⟨untagMatching L M, untagMatching_subset L M, untagMatching_isMatching L hM, ?_⟩
  intro j
  rw [untagMatching_leave_card L hMH]
  simpa [T] using hleave j

end ExistenceOfSteinerSystems
