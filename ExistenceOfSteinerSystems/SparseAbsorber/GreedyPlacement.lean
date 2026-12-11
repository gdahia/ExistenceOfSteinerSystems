/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

/-!
# Greedy placement of private absorber vertices

A bounded gadget whose root set is independent can be embedded while avoiding
an existing graph and a forbidden vertex set. Counting the neighbours of the
roots and earlier choices gives the explicit size condition below.

## Main definitions

* `pairNeighbors`: the vertices on edges through a prescribed vertex.

## Main statements

* `exists_rooted_embedding_avoiding_pairs`: a bounded rooted gadget embeds without creating a
  forbidden edge.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- Vertices on edges incident with a prescribed vertex. Including the vertex
itself makes the elementary upper bound convenient. -/
def pairNeighbors (F : Finset (Finset α)) (v : α) : Finset α :=
  (F.filter (v ∈ ·)).biUnion id

private lemma card_pairNeighbors_le {F : Finset (Finset α)}
    (hF : Pseudorandom.IsUniform F 2) (v : α) :
    (pairNeighbors F v).card ≤ 2 * Pseudorandom.degree F v := by
  calc
    (pairNeighbors F v).card ≤ ∑ e ∈ F.filter (v ∈ ·), e.card := card_biUnion_le
    _ = 2 * Pseudorandom.degree F v := by
      rw [sum_congr rfl (fun e he => hF e (mem_filter.mp he).1)]
      simp [Pseudorandom.degree, Nat.mul_comm]

private lemma card_pairNeighbors_biUnion_le {F : Finset (Finset α)}
    (hF : Pseudorandom.IsUniform F 2) (S : Finset α) {D : ℕ}
    (hD : ∀ v, Pseudorandom.degree F v ≤ D) :
    (S.biUnion (pairNeighbors F)).card ≤ 2 * S.card * D := by
  calc
    (S.biUnion (pairNeighbors F)).card ≤ ∑ v ∈ S, (pairNeighbors F v).card :=
      card_biUnion_le
    _ ≤ ∑ v ∈ S, 2 * D := sum_le_sum (fun v _ =>
      (card_pairNeighbors_le hF v).trans (Nat.mul_le_mul_left 2 (hD v)))
    _ = 2 * S.card * D := by simp; ring

/-- Adding a vertex outside all old neighbours creates no forbidden pair. -/
private lemma subset_of_pairNeighbors_avoid {F : Finset (Finset α)}
    (hF : Pseudorandom.IsUniform F 2) {S : Finset α} {x : α}
    (hx : x ∉ S.biUnion (pairNeighbors F)) {e : Finset α}
    (he : e ∈ F) (hes : e ⊆ insert x S) : e ⊆ S := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hF e he)
  have ha := hes (by simp : a ∈ ({a, b} : Finset α))
  have hb := hes (by simp : b ∈ ({a, b} : Finset α))
  have hax : a ≠ x := by
    intro hax
    subst a
    have hbS : b ∈ S := (mem_insert.mp hb).resolve_left (Ne.symm hab)
    exact hx (mem_biUnion.mpr ⟨b, hbS, mem_biUnion.mpr
      ⟨{x, b}, mem_filter.mpr ⟨he, by simp⟩, by simp⟩⟩)
  have hbx : b ≠ x := by
    intro hbx
    subst b
    have haS : a ∈ S := (mem_insert.mp ha).resolve_left hab
    exact hx (mem_biUnion.mpr ⟨a, haS, mem_biUnion.mpr
      ⟨{a, x}, mem_filter.mpr ⟨he, by simp⟩, by simp⟩⟩)
  simpa only [insert_subset_iff, singleton_subset_iff] using (And.intro ((mem_insert.mp
    ha).resolve_left hax)
    ((mem_insert.mp hb).resolve_left hbx))

/-- Find fresh vertices that create no forbidden edge with the roots or one
another. The forbidden set can include vertices with excessive embedding load. -/
private theorem exists_fresh_vertices_avoiding_pairs {V S Z : Finset α}
    {F : Finset (Finset α)} {t D : ℕ}
    (hF : Pseudorandom.IsUniform F 2)
    (hD : ∀ v, Pseudorandom.degree F v ≤ D)
    (hsize : S.card + Z.card + t + 2 * (S.card + t) * D < V.card) :
    ∃ T ⊆ V, T.card = t ∧ Disjoint T (S ∪ Z) ∧
      ∀ e ∈ F, e ⊆ S ∪ T → e ⊆ S := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp, by simp⟩
  | succ t ih =>
    have hsmall : S.card + Z.card + t + 2 * (S.card + t) * D < V.card := by
      nlinarith
    obtain ⟨T, hTV, hTc, hTdisj, hsafe⟩ := ih hsmall
    let W := (S ∪ T) ∪ Z ∪ (S ∪ T).biUnion (pairNeighbors F)
    have hW : W.card < V.card := by
      have hcST : (S ∪ T).card ≤ S.card + t := by
        simpa [hTc] using card_union_le S T
      have hn := card_pairNeighbors_biUnion_le hF (S ∪ T) hD
      have hcW : W.card ≤ (S ∪ T).card + Z.card +
          ((S ∪ T).biUnion (pairNeighbors F)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have hm := Nat.mul_le_mul_right (2 * D) hcST
      dsimp [W] at hcW
      nlinarith
    obtain ⟨x, hxV, hxW⟩ := exists_mem_notMem_of_card_lt_card hW
    have hxST : x ∉ S ∪ T := fun hx => hxW
      (mem_union_left _ (mem_union_left _ hx))
    have hxZ : x ∉ Z := fun hx => hxW (mem_union_left _ (mem_union_right _ hx))
    have hxN : x ∉ (S ∪ T).biUnion (pairNeighbors F) := fun hx =>
      hxW (mem_union_right _ hx)
    refine ⟨insert x T, insert_subset hxV hTV, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun hx => hxST (mem_union_right _ hx)), hTc]
    · apply disjoint_left.mpr
      intro y hy hySZ
      rcases mem_insert.mp hy with rfl | hyT
      · rcases mem_union.mp hySZ with hxS | hxZ'
        · exact hxST (mem_union_left _ hxS)
        · exact hxZ hxZ'
      · exact disjoint_left.mp hTdisj hyT hySZ
    · intro e he hes
      apply hsafe e he
      apply subset_of_pairNeighbors_avoid hF hxN he
      simpa only [union_insert] using hes

omit [DecidableEq α] in
/-- Embed a whole bounded rooted gadget. Every pair meeting a fresh vertex
avoids the existing graph; fresh vertices also avoid the specified set. -/
theorem exists_rooted_embedding_avoiding_pairs {β : Type*}
    [DecidableEq β] [Fintype α] [Fintype β]
    (f : α ↪ β) {Z : Finset β} {F : Finset (Finset β)} {t D : ℕ}
    (hF : Pseudorandom.IsUniform F 2)
    (hD : ∀ v, Pseudorandom.degree F v ≤ D)
    (hsize : Fintype.card α + Z.card + t +
      2 * (Fintype.card α + t) * D < Fintype.card β) :
    ∃ g : α ⊕ Fin t ↪ β, (∀ a, g (Sum.inl a) = f a) ∧
      (∀ b, g (Sum.inr b) ∉ Z) ∧
      ∀ e : Finset (α ⊕ Fin t), (∃ b, Sum.inr b ∈ e) → e.map g ∉ F := by
  classical
  let S : Finset β := univ.map f
  have hSc : S.card = Fintype.card α := by simp [S]
  obtain ⟨T, _, hTc, hTdisj, hsafe⟩ :=
    exists_fresh_vertices_avoiding_pairs (V := univ) (S := S) (Z := Z) (t := t) hF hD
      (by simpa [hSc] using hsize)
  let gT : Fin t ↪ β := (T.equivFinOfCardEq hTc).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun x => x ∈ T))
  have hgT (b : Fin t) : gT b ∈ T :=
    ((T.equivFinOfCardEq hTc).symm b).property
  have hcross (a : α) (b : Fin t) : f a ≠ gT b := by
    intro hab
    apply disjoint_left.mp hTdisj (hgT b)
    exact mem_union_left _ (hab ▸ mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  let g : α ⊕ Fin t ↪ β := ⟨Sum.elim f gT, by
    intro a b hab
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg Sum.inl (f.injective hab)
      | inr b => exact False.elim (hcross a b hab)
    | inr a => cases b with
      | inl b => exact False.elim (hcross b a hab.symm)
      | inr b => exact congrArg Sum.inr (gT.injective hab)⟩
  refine ⟨g, fun _ => rfl, ?_, ?_⟩
  · intro b hb
    exact disjoint_left.mp hTdisj (hgT b) (mem_union_right _ hb)
  · intro e hefresh heF
    have hsub : e.map g ⊆ S ∪ T := by
      intro v hv
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hv
      cases v with
      | inl a => exact mem_union_left _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
      | inr b => exact mem_union_right _ (hgT b)
    obtain ⟨b, hb⟩ := hefresh
    have hbS := hsafe _ heF hsub (mem_map.mpr ⟨Sum.inr b, hb, rfl⟩)
    exact disjoint_left.mp hTdisj (hgT b) (mem_union_left _ hbS)

end ExistenceOfSteinerSystems
