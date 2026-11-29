/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import ExistenceOfSteinerSystems.PairDecomposition.Map
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite absorber size bounds

The finite absorber theorem yields a uniform number of additional vertices
for all divisible graphs on a bounded root set. The bound need not be explicit:
there are only finitely many such graphs. Enlarging the fresh vertex set does
not affect any root or decomposition.

## Main definitions

* `restrictPairGraph`: a graph supported on `S` as a graph whose vertex type is `S`.
* `IsRootedPairAbsorber`: an absorber for one graph, with every absorber edge meeting the fresh
  summand.
* `HasFiniteAbsorbers`: each divisible graph has an absorber on finitely many additional vertices.

## Main statements

* `HasFiniteAbsorbers.exists_uniform_size_le`: one bound on the absorber size works for all root
  sets of bounded size.
* `HasFiniteAbsorbers.exists_bounded_rooted`: uniformly bounded absorbers on any finite type of
  roots.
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

/-- Each divisible graph has an absorber on finitely many additional vertices. -/
@[expose] def HasFiniteAbsorbers (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ L : Finset (Finset (Fin n)),
    L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
      ∃ N : ℕ, ∃ A : Finset (Finset (Fin n ⊕ Fin N)),
        (∀ e ∈ A, ∃ v, Sum.inr v ∈ e) ∧
        (∃ B, IsPairDecomposition k A B) ∧
        ∃ B, IsPairDecomposition k
          (A ∪ L.map (mapEmbedding Function.Embedding.inl).toEmbedding) B

/-- Finitely many root graphs permit a common finite bound on absorber size. -/
private theorem HasFiniteAbsorbers.exists_uniform_size {k : ℕ} (h : HasFiniteAbsorbers k)
    (s : ℕ) : ∃ N : ℕ, ∀ L : Finset (Finset (Fin s)),
      L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
        ∃ A : Finset (Finset (Fin s ⊕ Fin N)), IsRootedPairAbsorber k L A := by
  classical
  let T := {L : Finset (Finset (Fin s)) //
    L ⊆ univ.powersetCard 2 ∧ IsPairDivisible k L}
  have hT : ∀ L : T, ∃ N : ℕ, ∃ A : Finset (Finset (Fin s ⊕ Fin N)),
      IsRootedPairAbsorber k L.val A := by
    intro L
    obtain ⟨N, A, hfresh, hoff, hon⟩ := h s L.val L.property.1 L.property.2
    exact ⟨N, A, ⟨hfresh, hoff, hon⟩⟩
  choose n A hA using hT
  obtain ⟨N, hN⟩ := Finite.exists_le n
  refine ⟨N, fun L hL hdiv => ?_⟩
  let Q : T := ⟨L, hL, hdiv⟩
  let f : Fin (n Q) ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (hN Q)⟩,
    fun i j hij => Fin.ext (congrArg (fun x : Fin N => x.val) hij)⟩
  exact ⟨_, (hA Q).map_fresh f⟩

/-- A single bound works for all root-set sizes up to a fixed constant. -/
theorem HasFiniteAbsorbers.exists_uniform_size_le {k : ℕ} (h : HasFiniteAbsorbers k)
    (s : ℕ) : ∃ N : ℕ, ∀ m ≤ s, ∀ L : Finset (Finset (Fin m)),
      L ⊆ univ.powersetCard 2 → IsPairDivisible k L →
        ∃ A : Finset (Finset (Fin m ⊕ Fin N)), IsRootedPairAbsorber k L A := by
  classical
  have hs := fun m : Fin (s + 1) => h.exists_uniform_size m.val
  choose n hn using hs
  obtain ⟨N, hN⟩ := Finite.exists_le n
  refine ⟨N, fun m hm L hL hdiv => ?_⟩
  let j : Fin (s + 1) := ⟨m, by omega⟩
  obtain ⟨A, hA⟩ := hn j L hL hdiv
  let f : Fin (n j) ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (hN j)⟩,
    fun i j hij => Fin.ext (congrArg (fun x : Fin N => x.val) hij)⟩
  exact ⟨_, hA.map_fresh f⟩

/-- Uniformly bounded absorbers are available on any finite type of roots. -/
theorem HasFiniteAbsorbers.exists_bounded_rooted {k : ℕ} (h : HasFiniteAbsorbers k)
    (s : ℕ) : ∃ N : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α],
      Fintype.card α ≤ s → ∀ L : Finset (Finset α),
      Pseudorandom.IsUniform L 2 → IsPairDivisible k L →
        ∃ A : Finset (Finset (α ⊕ Fin N)), IsRootedPairAbsorber k L A := by
  classical
  obtain ⟨N, hN⟩ := h.exists_uniform_size_le s
  refine ⟨N, fun α _ _ hs L hL hdiv => ?_⟩
  let f : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let L' := L.map (mapEmbedding f.toEmbedding).toEmbedding
  have hL' : L' ⊆ univ.powersetCard 2 := by
    intro e he
    obtain ⟨e, heL, rfl⟩ := mem_map.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa using hL e heL⟩
  obtain ⟨A, hA⟩ := hN (Fintype.card α) hs L' hL' (hdiv.map f.toEmbedding)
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
