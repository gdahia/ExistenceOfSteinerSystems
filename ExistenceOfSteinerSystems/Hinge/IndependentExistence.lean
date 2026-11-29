/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hinge.Independent
import ExistenceOfSteinerSystems.Hinge.IndependentConstruction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TypeStar

/-!
# Independent hinges with finitely many fresh vertices

Add an intermediate clique consisting of the common pair and fresh vertices,
join two rooted hinges through it, and label all added vertices by a finite
type. Every resulting edge contains a fresh vertex. The two rooted hinges come from boosters over
prime fields of order at most `2 * k`, so at most `5 * k ^ 2` vertices are added.

## Main statements

* `exists_independent_hinge`: two cliques sharing one pair admit an independent hinge on at most
  `5 * k ^ 2` fresh vertices.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- Two cliques sharing one pair admit an independent hinge on at most `5 * k ^ 2` fresh vertices,
with no edge entirely in the original vertex set. -/
theorem exists_independent_hinge (k : ℕ) (hk : 3 ≤ k)
    (s t e : Finset α) (hs : s.card = k) (ht : t.card = k)
    (he : e.card = 2) (hst : s ∩ t = e) :
    ∃ N ≤ 5 * k ^ 2, ∃ H : Finset (Finset (α ⊕ Fin N)),
      IsIndependentCliqueHinge k (s.map Function.Embedding.inl)
        (t.map Function.Embedding.inl) (e.map Function.Embedding.inl) H ∧
      ∀ q ∈ H, ∃ v, Sum.inr v ∈ q := by
  classical
  let j : α ↪ α ⊕ Fin (k - 2) := Function.Embedding.inl
  let m : Finset (α ⊕ Fin (k - 2)) :=
    e.map j ∪ univ.map Function.Embedding.inr
  have hes : e ⊆ s := hst ▸ inter_subset_left
  have het : e ⊆ t := hst ▸ inter_subset_right
  have hm : m.card = k := by
    dsimp only [m]
    rw [card_union_of_disjoint (disjoint_map_inl_map_inr _ _), card_map, card_map,
      card_univ, Fintype.card_fin, he]
    omega
  have hsm : s.map j ∩ m = e.map j := by
    have hd : Disjoint (s.map j)
        ((univ : Finset (Fin (k - 2))).map Function.Embedding.inr) :=
      disjoint_map_inl_map_inr _ _
    dsimp only [m]
    rw [inter_union_distrib_left, ← map_inter, disjoint_iff_inter_eq_empty.mp hd,
      union_empty, inter_eq_right.mpr hes]
  have hmt : m ∩ t.map j = e.map j := by
    have hd : Disjoint (t.map j)
        ((univ : Finset (Fin (k - 2))).map Function.Embedding.inr) :=
      disjoint_map_inl_map_inr _ _
    dsimp only [m]
    rw [union_inter_distrib_right, ← map_inter, disjoint_iff_inter_eq_empty.mp hd.symm,
      union_empty, inter_eq_left.mpr het]
  obtain ⟨p, q, hp, hq, hpk, hqk, H, hH, hV⟩ :=
    exists_independent_hinge_with_middle k hk (s.map j) m (t.map j) (e.map j)
      (by simpa using hs) hm (by simpa using ht) (by simpa using he) hsm hmt
      (by rw [← map_inter, hst])
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let Γ := Fin (k - 2) ⊕ ((Fin k × ZMod p) ⊕ (Fin k × ZMod q))
  let f : (((α ⊕ Fin (k - 2)) ⊕ (Fin k × ZMod p)) ⊕ (Fin k × ZMod q)) ≃
      α ⊕ Fin (Fintype.card Γ) :=
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumAssoc _ _ _)).trans
      (Equiv.sumCongr (Equiv.refl α) (Fintype.equivFin Γ))
  have hf : ∀ a, f (Sum.inl (Sum.inl (Sum.inl a))) = Sum.inl a := fun _ => rfl
  have hroot : ∀ b : Finset α,
      (((b.map j).map Function.Embedding.inl).map Function.Embedding.inl).map
          f.toEmbedding = b.map Function.Embedding.inl := by
    intro b
    simp only [map_map]
    congr 1
  let K := H.map (mapEmbedding f.toEmbedding).toEmbedding
  have hK : IsIndependentCliqueHinge k (s.map Function.Embedding.inl)
      (t.map Function.Embedding.inl) (e.map Function.Embedding.inl) K := by
    simpa only [hroot] using hH.map f.toEmbedding
  have hKV : ∀ a, ∀ Q ∈ K, Sum.inl a ∈ Q → a ∈ s ∪ t := by
    intro a Q hQ ha
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    obtain ⟨x, hxQ, hxa⟩ := mem_map.mp ha
    have hx : x = Sum.inl (Sum.inl (Sum.inl a)) := f.injective (hxa.trans (hf a).symm)
    have hav := hV Q hQH (Sum.inl a) (hx ▸ hxQ)
    have hbase : a ∈ s ∨ a ∈ e ∨ a ∈ t := by
      simpa [m, j, or_assoc] using hav
    rcases hbase with has | hae | hat
    · exact mem_union_left _ has
    · exact mem_union_left _ (hes hae)
    · exact mem_union_right _ hat
  refine ⟨Fintype.card Γ, ?_, K, hK, ?_⟩
  · simp only [Γ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    nlinarith [Nat.mul_le_mul_left k hpk, Nat.mul_le_mul_left k hqk, Nat.sub_le k 2]
  intro Q hQ
  by_contra hno
  have hsub : Q ⊆ (s ∪ t).map Function.Embedding.inl := by
    intro x hx
    cases x with
    | inl a => exact mem_map.mpr ⟨a, hKV a Q hQ hx, rfl⟩
    | inr v => exact False.elim (hno ⟨v, hx⟩)
  have hpairs : Q ∈ ((s.map Function.Embedding.inl) ∪
      (t.map Function.Embedding.inl)).powersetCard 2 := by
    rw [← map_union]
    exact mem_powersetCard.mpr ⟨hsub, hK.toIsCliqueHinge.uniform_pairs Q hQ⟩
  exact disjoint_left.mp hK.independent hQ hpairs

end ExistenceOfSteinerSystems
