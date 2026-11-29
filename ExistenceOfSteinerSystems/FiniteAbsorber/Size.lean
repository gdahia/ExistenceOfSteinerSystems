/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import ExistenceOfSteinerSystems.PairDecomposition.Map
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite absorber size bounds

A divisible graph on `n` roots has an absorber on at most `2 ^ 11 * k ^ 4 * (n + 1) ^ 2`
additional vertices. The bound is monotone in `n`, and enlarging the fresh vertex set does not
affect any root or decomposition, so the bound for `s` roots works for every root set of size at
most `s`.

## Main definitions

* `restrictPairGraph`: a graph supported on `S` as a graph whose vertex type is `S`.
* `IsRootedPairAbsorber`: an absorber for one graph, with every absorber edge meeting the fresh
  summand.
* `HasFiniteAbsorbers`: each divisible graph on `n` roots has an absorber on at most
  `2 ^ 11 * k ^ 4 * (n + 1) ^ 2` additional vertices.

## Main statements

* `HasFiniteAbsorbers.exists_uniform_size_le`: the bound `2 ^ 11 * k ^ 4 * (s + 1) ^ 2` works for
  all root sets of size at most `s`.
* `HasFiniteAbsorbers.exists_bounded_rooted`: absorbers on `2 ^ 11 * k ^ 4 * (s + 1) ^ 2`
  additional vertices on any finite type of at most `s` roots.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Incidence degree is preserved at the image of a vertex. -/
lemma degree_map_embedding (E : Finset (Finset α)) (f : α ↪ β) (v : α) :
    Pseudorandom.degree (E.map (mapEmbedding f).toEmbedding) (f v) =
      Pseudorandom.degree E v := by
  unfold Pseudorandom.degree
  have hf : (E.map (mapEmbedding f).toEmbedding).filter (f v ∈ ·) =
      (E.filter (v ∈ ·)).map (mapEmbedding f).toEmbedding := by
    ext e
    simp only [mem_filter, mem_map]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hv⟩
      exact ⟨e, ⟨he, by simpa using hv⟩, rfl⟩
    · rintro ⟨e, ⟨he, hv⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, by simpa using hv⟩
  rw [hf, card_map]

lemma IsPairDivisible.map {k : ℕ} {E : Finset (Finset α)}
    (h : IsPairDivisible k E) (f : α ↪ β) :
    IsPairDivisible k (E.map (mapEmbedding f).toEmbedding) := by
  constructor
  · simpa using h.1
  · intro v
    by_cases hv : ∃ a, f a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [degree_map_embedding]
      exact h.2 a
    · have hd : Pseudorandom.degree (E.map (mapEmbedding f).toEmbedding) v = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heE, hve⟩ := mem_filter.mp he
        obtain ⟨e, _, rfl⟩ := mem_map.mp heE
        obtain ⟨a, _, hav⟩ := mem_map.mp hve
        exact hv ⟨a, hav⟩
      rw [hd]
      exact dvd_zero _

lemma IsPairDivisible.of_map {k : ℕ} {E : Finset (Finset α)}
    (f : α ↪ β) (h : IsPairDivisible k (E.map (mapEmbedding f).toEmbedding)) :
    IsPairDivisible k E := by
  exact ⟨by simpa using h.1, fun v => by simpa only [degree_map_embedding] using h.2 (f v)⟩

/-- Regard a graph supported on `S` as a graph whose vertex type is `S`. -/
def restrictPairGraph (Q : Finset (Finset α)) (S : Finset α) : Finset (Finset S) :=
  Q.image (fun e => e.subtype (· ∈ S))

lemma restrictPairGraph_map (Q : Finset (Finset α)) (S : Finset α)
    (hQS : ∀ e ∈ Q, e ⊆ S) :
    (restrictPairGraph Q S).map
      (mapEmbedding (Function.Embedding.subtype (fun x => x ∈ S))).toEmbedding = Q := by
  ext e
  simp only [restrictPairGraph, mem_map, mem_image, RelEmbedding.coe_toEmbedding,
    mapEmbedding_apply]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    simpa only [subtype_map_of_mem (fun x hx => hQS r hr hx)] using hr
  · intro he
    refine ⟨e.subtype (· ∈ S), ⟨e, he, rfl⟩, ?_⟩
    exact subtype_map_of_mem (fun x hx => hQS e he hx)

/-- An absorber for one prescribed graph, with every absorber edge meeting
the fresh summand. -/
structure IsRootedPairAbsorber (k : ℕ) (L : Finset (Finset α))
    (A : Finset (Finset (α ⊕ β))) : Prop where
  fresh : ∀ e ∈ A, ∃ v, Sum.inr v ∈ e
  off : ∃ B, IsPairDecomposition k A B
  on : ∃ B, IsPairDecomposition k
    (A ∪ L.map (mapEmbedding Function.Embedding.inl).toEmbedding) B

/-- An injection on the additional vertices preserves a rooted absorber. -/
private lemma IsRootedPairAbsorber.map_fresh {k : ℕ} {L : Finset (Finset α)}
    {A : Finset (Finset (α ⊕ β))} (h : IsRootedPairAbsorber k L A)
    (g : β ↪ γ) :
    IsRootedPairAbsorber k L
      (A.map (mapEmbedding (Function.Embedding.sumMap (Function.Embedding.refl α)
        g)).toEmbedding) := by
  let f : α ⊕ β ↪ α ⊕ γ := Function.Embedding.sumMap (Function.Embedding.refl α) g
  have hL : (L.map (mapEmbedding Function.Embedding.inl).toEmbedding).map
      (mapEmbedding f).toEmbedding = L.map (mapEmbedding Function.Embedding.inl).toEmbedding := by
    ext e
    simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨q, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [map_map]
      rfl
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s.map Function.Embedding.inl, ⟨s, hs, rfl⟩, ?_⟩
      rw [map_map]
      rfl
  constructor
  · intro e he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    obtain ⟨v, hv⟩ := h.fresh e heA
    exact ⟨g v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · obtain ⟨B, hB⟩ := h.off
    exact ⟨_, hB.map f⟩
  · obtain ⟨B, hB⟩ := h.on
    exact ⟨_, by simpa only [map_union, hL] using hB.map f⟩

/-- Relabel the prescribed vertices of a rooted absorber. -/
private lemma IsRootedPairAbsorber.map_roots {k : ℕ} {L : Finset (Finset α)}
    {A : Finset (Finset (α ⊕ γ))} (h : IsRootedPairAbsorber k L A)
    (g : α ↪ β) :
    IsRootedPairAbsorber k (L.map (mapEmbedding g).toEmbedding)
      (A.map (mapEmbedding (Function.Embedding.sumMap g (Function.Embedding.refl
        γ))).toEmbedding) := by
  let f : α ⊕ γ ↪ β ⊕ γ := Function.Embedding.sumMap g (Function.Embedding.refl γ)
  have hL : (L.map (mapEmbedding Function.Embedding.inl).toEmbedding).map
      (mapEmbedding f).toEmbedding =
      (L.map (mapEmbedding g).toEmbedding).map (mapEmbedding
        Function.Embedding.inl).toEmbedding := by
    rw [map_map, map_map]
    congr 1
    ext e
    simp only [Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
      map_map]
    rfl
  constructor
  · intro e he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    obtain ⟨v, hv⟩ := h.fresh e heA
    exact ⟨v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · obtain ⟨B, hB⟩ := h.off
    exact ⟨_, hB.map f⟩
  · obtain ⟨B, hB⟩ := h.on
    exact ⟨_, by simpa only [map_union, hL] using hB.map f⟩

/-- Each divisible graph on `n` roots has an absorber on at most `2 ^ 11 * k ^ 4 * (n + 1) ^ 2`
additional vertices. -/
@[expose] def HasFiniteAbsorbers (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ L : Finset (Finset (Fin n)),
    L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
      ∃ N ≤ 2 ^ 11 * k ^ 4 * (n + 1) ^ 2, ∃ A : Finset (Finset (Fin n ⊕ Fin N)),
        (∀ e ∈ A, ∃ v, Sum.inr v ∈ e) ∧
        (∃ B, IsPairDecomposition k A B) ∧
        ∃ B, IsPairDecomposition k
          (A ∪ L.map (mapEmbedding Function.Embedding.inl).toEmbedding) B

/-- The bound `2 ^ 11 * k ^ 4 * (s + 1) ^ 2` works for all root sets of size at most `s`. -/
theorem HasFiniteAbsorbers.exists_uniform_size_le {k : ℕ} (h : HasFiniteAbsorbers k)
    {s m : ℕ} (hm : m ≤ s) {L : Finset (Finset (Fin m))} (hL : L ⊆ univ.powersetCard 2)
    (hdiv : IsPairDivisible k L) :
    ∃ A : Finset (Finset (Fin m ⊕ Fin (2 ^ 11 * k ^ 4 * (s + 1) ^ 2))),
      IsRootedPairAbsorber k L A := by
  obtain ⟨N, hN, A, hfresh, hoff, hon⟩ := h m L hL hdiv
  have hNs : N ≤ 2 ^ 11 * k ^ 4 * (s + 1) ^ 2 := by
    grw [hN, hm]
  exact ⟨_, IsRootedPairAbsorber.map_fresh ⟨hfresh, hoff, hon⟩ (Fin.castLEEmb hNs)⟩

/-- Absorbers on at most `2 ^ 11 * k ^ 4 * (s + 1) ^ 2` additional vertices are available on any
finite type of at most `s` roots. -/
theorem HasFiniteAbsorbers.exists_bounded_rooted {k : ℕ} (h : HasFiniteAbsorbers k)
    {s : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (hs : Fintype.card α ≤ s)
    {L : Finset (Finset α)} (hL : Pseudorandom.IsUniform L 2) (hdiv : IsPairDivisible k L) :
    ∃ A : Finset (Finset (α ⊕ Fin (2 ^ 11 * k ^ 4 * (s + 1) ^ 2))),
      IsRootedPairAbsorber k L A := by
  classical
  let f : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let L' := L.map (mapEmbedding f.toEmbedding).toEmbedding
  have hL' : L' ⊆ univ.powersetCard 2 := by
    intro e he
    obtain ⟨e, heL, rfl⟩ := mem_map.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa using hL e heL⟩
  obtain ⟨A, hA⟩ := h.exists_uniform_size_le hs hL' (hdiv.map f.toEmbedding)
  have hback : L'.map (mapEmbedding f.symm.toEmbedding).toEmbedding = L := by
    ext e
    simp only [L', mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      simpa [map_map] using hr
    · intro he
      refine ⟨e.map f.toEmbedding, ⟨e, he, rfl⟩, ?_⟩
      simp [map_map]
  exact ⟨_, hback ▸ hA.map_roots f.symm.toEmbedding⟩

end ExistenceOfSteinerSystems
