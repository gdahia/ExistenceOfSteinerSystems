/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Data.Finset.Union
import ExistenceOfSteinerSystems.Hypergraph.Haxell
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.TypeStar

/-!
# Disjoint reserve completions

A counting corollary of Haxell's matching theorem, using the formalization by Shengtong
Zhang and contributors in `lovasz-opus`. If each demand has many candidate resource sets
and each resource occurs in few candidates in total, all demands can be met disjointly.

For clique decompositions a demand is an uncovered graph edge, and a resource set consists
of the reserve edges completing it to a clique. Verifying the two counting assumptions
for a suitable reserve is a separate part of the existence proof.

## Main statements

* `exists_disjoint_representatives_of_degree_bound`: a degree condition for disjoint
  representatives of families of small sets.
* `exists_matching_covering_demands`: all demands are met by pairwise disjoint resource sets.
-/

public section

open Finset

namespace ExistenceOfSteinerSystems

/-- A sufficient degree condition for disjoint representatives of families of small sets.
The degree bound counts a candidate separately for each family in which it occurs. -/
theorem exists_disjoint_representatives_of_degree_bound
    {α β : Type*} [Fintype α] [DecidableEq β]
    (r D : ℕ) (hr : 2 ≤ r) (edges : α → Finset (Finset β))
    (hsize : ∀ a, ∀ e ∈ edges a, e.card ≤ r - 1)
    (hmany : ∀ a, (2 * r - 3) * D < (edges a).card)
    (hdegree : ∀ b, ∑ a, Pseudorandom.degree (edges a) b ≤ D) :
    ∃ f : α → Finset β, (∀ a, f a ∈ edges a) ∧
      ∀ a a', a ≠ a' → Disjoint (f a) (f a') := by
  classical
  apply Lovasz.haxell r hr edges hsize
  intro I hI C hC
  by_contra h
  push Not at h
  have hmeet : ∀ a ∈ I, Pseudorandom.meet (edges a) C = edges a := by
    intro a ha
    apply Finset.filter_eq_self.2
    intro e he
    exact h a ha e he
  have hcover : ∑ a ∈ I, (edges a).card ≤
      ∑ b ∈ C, ∑ a ∈ I, Pseudorandom.degree (edges a) b := by
    calc
      _ ≤ ∑ a ∈ I, ∑ b ∈ C, Pseudorandom.degree (edges a) b := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          _ = (Pseudorandom.meet (edges a) C).card := congrArg Finset.card (hmeet a ha).symm
          _ ≤ _ := Pseudorandom.card_meet_le _ _
      _ = _ := Finset.sum_comm
  have hupper : ∑ b ∈ C, ∑ a ∈ I, Pseudorandom.degree (edges a) b ≤ C.card * D := by
    calc
      _ ≤ ∑ _b ∈ C, D := by
        apply Finset.sum_le_sum
        intro b _
        exact (Finset.sum_le_sum_of_subset (Finset.subset_univ I)).trans (hdegree b)
      _ = _ := by simp
  have hlower : I.card * ((2 * r - 3) * D) < ∑ a ∈ I, (edges a).card := by
    calc
      _ = ∑ _a ∈ I, (2 * r - 3) * D := by simp
      _ < _ := Finset.sum_lt_sum
        (fun a _ => (hmany a).le) (hI.imp (fun a ha => ⟨ha, hmany a⟩))
  have hC' : C.card ≤ (2 * r - 3) * I.card :=
    hC.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hlast : C.card * D ≤ I.card * ((2 * r - 3) * D) := by
    calc
      _ ≤ ((2 * r - 3) * I.card) * D := Nat.mul_le_mul_right D hC'
      _ = _ := by ring
  exact (not_lt_of_ge (hcover.trans (hupper.trans hlast))) hlower

/-- Complete all demands with pairwise disjoint resource sets inside a disjoint reserve.
Each output hyperedge consists of exactly its demand and one of its allowed completions. -/
theorem exists_matching_covering_demands
    {V : Type*} [DecidableEq V] (L R : Finset V) (hLR : Disjoint L R)
    (r D : ℕ) (hr : 2 ≤ r) (choices : {v // v ∈ L} → Finset (Finset V))
    (hsize : ∀ a, ∀ e ∈ choices a, e.card ≤ r - 1)
    (hreserve : ∀ a, ∀ e ∈ choices a, e ⊆ R)
    (hmany : ∀ a, (2 * r - 3) * D < (choices a).card)
    (hdegree : ∀ b, ∑ a, Pseudorandom.degree (choices a) b ≤ D) :
    ∃ M : Finset (Finset V), Pseudorandom.IsMatching M ∧
      L ⊆ M.biUnion id ∧ M.biUnion id ⊆ L ∪ R ∧
      ∀ e ∈ M, ∃ a : {v // v ∈ L}, ∃ c ∈ choices a, e = insert a.val c := by
  classical
  obtain ⟨f, hf, hdisj⟩ := exists_disjoint_representatives_of_degree_bound
    r D hr choices hsize hmany hdegree
  let M := univ.image (fun a : {v // v ∈ L} => insert a.val (f a))
  have hnot : ∀ (a b : {v // v ∈ L}), a.val ∉ f b := by
    intro a b ha
    exact disjoint_left.mp hLR a.property (hreserve b (f b) (hf b) ha)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro e he g hg hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨b, _, rfl⟩ := mem_image.mp hg
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    rw [disjoint_left]
    intro v hv hw
    rcases mem_insert.mp hv with hv | hv <;> rcases mem_insert.mp hw with hw | hw
    · exact hab (Subtype.ext (hv.symm.trans hw))
    · exact hnot a b (hv ▸ hw)
    · exact hnot b a (hw ▸ hv)
    · exact disjoint_left.mp (hdisj a b hab) hv hw
  · intro v hv
    exact mem_biUnion.mpr ⟨insert v (f ⟨v, hv⟩),
      mem_image.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩, mem_insert_self _ _⟩
  · intro v hv
    obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_union_left _ a.property
    · exact mem_union_right _ (hreserve a (f a) (hf a) hv)
  · intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact ⟨a, f a, hf a, rfl⟩

end ExistenceOfSteinerSystems
