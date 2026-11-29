/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multigraph
import Aesop.BuiltinRules
import Aesop.Frontend.Tactic
import Aesop.Main
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Labels for a local star refiner

Star edges have one label per leaf. Internal edges have a pair support and
a bounded copy index. A template block becomes a clique by adding the center.

## Main definitions

* `LocalStarLabel`: old star labels together with indexed copies of internal edges.
* `localStarSupport`: the support of an old star edge or a copied internal edge.
* `localStarPiece`: the old star labels and copied internal edges forming one local piece.

## Main statements

* `localStarPiece_divisible`: each local piece is divisible.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {β : Type} [DecidableEq β]

/-- Old star labels together with indexed copies of internal edges. -/
abbrev LocalStarLabel (β : Type) (M : ℕ) := β ⊕ (Finset β × Fin (M + 1))

/-- Tag an internal edge by its copy index. -/
@[expose] def localStarInternalEmbedding (M : ℕ) (j : Fin (M + 1)) :
    Finset β ↪ LocalStarLabel β M where
  toFun e := Sum.inr (e, j)
  inj' := by intro e f h; simpa using h

/-- The support of an old star edge or a copied internal edge. -/
@[expose] def localStarSupport (M : ℕ) : LocalStarLabel β M → Finset (Option β)
  | Sum.inl v => {none, some v}
  | Sum.inr (e, _) => e.map ⟨some, Option.some_injective β⟩

/-- The old star labels and copied internal edges forming one local piece. -/
@[expose] def localStarPiece (M : ℕ) (T : Finset β) (j : Fin (M + 1)) :
    Finset (LocalStarLabel β M) :=
  T.map Function.Embedding.inl ∪ (T.powersetCard 2).map (localStarInternalEmbedding M j)

@[simp] lemma inl_mem_localStarPiece (M : ℕ) (T : Finset β) (j : Fin (M + 1)) (v : β) :
    Sum.inl v ∈ localStarPiece M T j ↔ v ∈ T := by
  simp [localStarPiece, localStarInternalEmbedding]

@[simp] lemma inr_mem_localStarPiece (M : ℕ) (T : Finset β) (j l : Fin (M + 1))
    (e : Finset β) :
    Sum.inr (e, l) ∈ localStarPiece M T j ↔ e ∈ T.powersetCard 2 ∧ l = j := by
  simp [localStarPiece, localStarInternalEmbedding, and_comm, eq_comm]

@[simp] lemma center_mem_localStarSupport (M : ℕ) (x : LocalStarLabel β M) :
    none ∈ localStarSupport M x ↔ ∃ v, x = Sum.inl v := by
  cases x with
  | inl v => simp [localStarSupport]
  | inr e => simp [localStarSupport]

@[simp] private lemma leaf_mem_localStarSupport_inl (M : ℕ) (v w : β) :
    some v ∈ localStarSupport M (Sum.inl w) ↔ v = w := by
  simp [localStarSupport]

@[simp] private lemma leaf_mem_localStarSupport_inr (M : ℕ) (v : β) (e : Finset β)
    (j : Fin (M + 1)) :
    some v ∈ localStarSupport M (Sum.inr (e, j)) ↔ v ∈ e := by
  simp [localStarSupport]

omit [DecidableEq β] in
private lemma localStarPiece_parts_disjoint (M : ℕ) (T : Finset β) (j : Fin (M + 1)) :
    Disjoint (T.map Function.Embedding.inl)
      ((T.powersetCard 2).map (localStarInternalEmbedding M j)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨v, _, rfl⟩ := mem_map.mp hx
  simp [localStarInternalEmbedding] at hy

lemma card_localStarPiece (M : ℕ) (T : Finset β) (j : Fin (M + 1)) :
    (localStarPiece M T j).card = (T.card + 1).choose 2 := by
  rw [localStarPiece, card_union_of_disjoint (localStarPiece_parts_disjoint M T j),
    card_map, card_map, card_powersetCard]
  simpa using (Nat.choose_succ_succ T.card 1).symm

lemma labeledPairDegree_map {α ι κ : Type*} [DecidableEq α]
     (p : κ → Finset α) (E : Finset ι) (f : ι ↪ κ) (v : α) :
    labeledPairDegree p (E.map f) v = (E.filter (fun i => v ∈ p (f i))).card := by
  unfold labeledPairDegree
  rw [filter_map, card_map]
  rfl

lemma localStarPiece_center_degree (M : ℕ) (T : Finset β) (j : Fin (M + 1)) :
    labeledPairDegree (localStarSupport M) (localStarPiece M T j) none = T.card := by
  rw [localStarPiece, labeledPairDegree_union (localStarSupport M)
    (localStarPiece_parts_disjoint M T j),
    labeledPairDegree_map, labeledPairDegree_map]
  simp [localStarInternalEmbedding, localStarSupport]

lemma localStarPiece_leaf_degree (M : ℕ) (T : Finset β) (j : Fin (M + 1)) (v : β) :
    labeledPairDegree (localStarSupport M) (localStarPiece M T j) (some v) =
      if v ∈ T then T.card else 0 := by
  rw [localStarPiece, labeledPairDegree_union (localStarSupport M)
    (localStarPiece_parts_disjoint M T j),
    labeledPairDegree_map, labeledPairDegree_map]
  change (T.filter (fun w => some v ∈ localStarSupport M (Sum.inl w))).card +
    ((T.powersetCard 2).filter
      (fun e => some v ∈ localStarSupport M (Sum.inr (e, j)))).card = _
  have hstar : (T.filter (fun w => some v ∈ localStarSupport M (Sum.inl w))).card =
      if v ∈ T then 1 else 0 := by
    have hs : T.filter (fun w => some v ∈ localStarSupport M (Sum.inl w)) =
        if v ∈ T then {v} else ∅ := by
      ext w
      by_cases hv : v ∈ T <;> simp [hv, eq_comm] <;> aesop
    rw [hs]
    split_ifs <;> simp
  rw [hstar]
  simp only [leaf_mem_localStarSupport_inr]
  change (if v ∈ T then 1 else 0) + Pseudorandom.degree (T.powersetCard 2) v = _
  rw [degree_pairs]
  by_cases hv : v ∈ T
  · simp only [hv, ↓reduceIte]
    have := card_pos.mpr ⟨v, hv⟩
    omega
  · simp [hv]

theorem localStarPiece_divisible {k : ℕ} (hk : 2 ≤ k) (M : ℕ)
    {T : Finset β} (hT : T.card = k - 1) (j : Fin (M + 1)) :
    IsLabeledPairDivisible k (localStarSupport M) (localStarPiece M T j) := by
  constructor
  · rw [card_localStarPiece, hT, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · intro v
    cases v with
    | none => rw [localStarPiece_center_degree, hT]
    | some v =>
      rw [localStarPiece_leaf_degree, hT]
      split_ifs <;> simp

lemma localStarPiece_support_card (M : ℕ) (T : Finset β) (j : Fin (M + 1))
    (e : LocalStarLabel β M) (he : e ∈ localStarPiece M T j) :
    (localStarSupport M e).card = 2 := by
  cases e with
  | inl v => simp [localStarSupport]
  | inr e =>
    obtain ⟨e, l⟩ := e
    have h := (inr_mem_localStarPiece M T j l e).mp he
    simpa [localStarSupport] using (mem_powersetCard.mp h.1).2

lemma leaf_mem_localStarPiece_vertices (M : ℕ) (T : Finset β) (j : Fin (M + 1)) (v : β) :
    some v ∈ (localStarPiece M T j).biUnion (localStarSupport M) ↔ v ∈ T := by
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    cases e with
    | inl w =>
      have h := (leaf_mem_localStarSupport_inl M v w).mp hve
      exact h ▸ (inl_mem_localStarPiece M T j w).mp he
    | inr e =>
      exact (mem_powersetCard.mp ((inr_mem_localStarPiece M T j e.2 e.1).mp he).1).1
        ((leaf_mem_localStarSupport_inr M v e.1 e.2).mp hve)
  · intro hv
    exact mem_biUnion.mpr ⟨Sum.inl v, (inl_mem_localStarPiece M T j v).mpr hv, by simp⟩

lemma localStarPiece_vertices (M : ℕ) (T : Finset β) (j : Fin (M + 1)) (hT : T.Nonempty) :
    (localStarPiece M T j).biUnion (localStarSupport M) =
      insert none (T.map ⟨some, Option.some_injective β⟩) := by
  ext v
  cases v with
  | none =>
    simp only [mem_insert, true_or, iff_true]
    obtain ⟨v, hv⟩ := hT
    exact mem_biUnion.mpr ⟨Sum.inl v, (inl_mem_localStarPiece M T j v).mpr hv, by simp⟩
  | some v =>
    rw [leaf_mem_localStarPiece_vertices]
    simp

lemma localStarPiece_inter_input (M : ℕ) (T X : Finset β) (j : Fin (M + 1)) :
    localStarPiece M T j ∩ X.map Function.Embedding.inl =
      (T ∩ X).map Function.Embedding.inl := by
  ext e
  cases e <;> simp

lemma localStarPiece_disjoint {T U : Finset β} (hTU : Disjoint T U)
    (M : ℕ) (j l : Fin (M + 1)) :
    Disjoint (localStarPiece M T j) (localStarPiece M U l) := by
  apply disjoint_left.mpr
  intro e heT heU
  cases e with
  | inl v =>
    exact disjoint_left.mp hTU
      ((inl_mem_localStarPiece M T j v).mp heT) ((inl_mem_localStarPiece M U l v).mp heU)
  | inr e =>
    have hT := (inr_mem_localStarPiece M T j e.2 e.1).mp heT
    have hU := (inr_mem_localStarPiece M U l e.2 e.1).mp heU
    have hepos : e.1.Nonempty := card_pos.mp (by
      have := (mem_powersetCard.mp hT.1).2
      omega)
    obtain ⟨v, hv⟩ := hepos
    exact disjoint_left.mp hTU ((mem_powersetCard.mp hT.1).1 hv)
      ((mem_powersetCard.mp hU.1).1 hv)

end ExistenceOfSteinerSystems
