/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledBounds

/-! # Uniform absorber templates for bounded labeled refinement pieces -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
universe u v
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- The union of the vertex supports of a labeled piece. -/
def pieceVertex (p : ι → Finset α) (Q : Finset ι) : Finset α := Q.biUnion p

/-- An input label's support restricted to the vertex type of its piece. -/
def pieceSupport (p : ι → Finset α) (Q : Finset ι) (i : Q) : Finset (pieceVertex p Q) :=
  (p i.val).subtype (· ∈ pieceVertex p Q)

omit [DecidableEq ι] in
lemma pieceSupport_map (p : ι → Finset α) (Q : Finset ι) (i : Q) :
    (pieceSupport p Q i).map (Function.Embedding.subtype (· ∈ pieceVertex p Q)) = p i.val := by
  exact subtype_map_of_mem (fun v hv => mem_biUnion.mpr ⟨i.val, i.property, hv⟩)

omit [DecidableEq ι] in
lemma pieceSupport_card (p : ι → Finset α) (Q : Finset ι) (i : Q) :
    (pieceSupport p Q i).card = (p i.val).card := by
  have h := congrArg Finset.card (pieceSupport_map p Q i)
  simpa only [card_map] using h

omit [DecidableEq ι] in
lemma IsLabeledDivisible.of_map_vertices {β : Type*} [DecidableEq β]
    {r k : ℕ} {p : ι → Finset α} {Q : Finset ι} (f : α ↪ β)
    (h : IsLabeledDivisible r k (fun i => (p i).map f) Q) :
    IsLabeledDivisible r k p Q := by
  intro s hs
  have hh := h (s.map f) (by simpa using hs)
  simpa only [card_map, labeledSubsetDegree, map_subset_map] using hh

omit [DecidableEq ι] in
lemma pieceSupport_divisible {r k : ℕ} (p : ι → Finset α) (Q : Finset ι)
    (h : IsLabeledDivisible r k p Q) :
    IsLabeledDivisible r k (pieceSupport p Q) univ := by
  apply IsLabeledDivisible.of_map_vertices (Function.Embedding.subtype (· ∈ pieceVertex p Q))
  simp only [pieceSupport_map]
  have hmap : (univ : Finset Q).map (Function.Embedding.subtype (· ∈ Q)) = Q := by
    ext i
    simp
  have hh := (labeledDivisible_map_iff r k (fun i : Q => p i.val) p
    (Function.Embedding.subtype (· ∈ Q)) (fun _ => rfl) univ).mp
  rw [hmap] at hh
  exact hh h

omit [DecidableEq ι] in
lemma pieceVertex_card_le {r C : ℕ} (p : ι → Finset α) (Q : Finset ι)
    (hQ : Q.card ≤ C) (hp : ∀ i ∈ Q, (p i).card = r) : (pieceVertex p Q).card ≤ r*C := by
  calc
    _ ≤ ∑ i ∈ Q, (p i).card := card_biUnion_le
    _ = ∑ _i ∈ Q, r := sum_congr rfl hp
    _ = r*Q.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left r hQ

/-- Bounded refinement pieces use only finitely many absorber types. -/
theorem exists_bounded_piece_absorber (r k C : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    ∃ B : ℕ, ∀ (α : Type u) (ι : Type v) [DecidableEq α] [DecidableEq ι],
      ∀ p : ι → Finset α, ∀ Q : Finset ι,
      Q.card ≤ C → (∀ i ∈ Q, (p i).card = r) → IsLabeledDivisible r k p Q →
      ∃ N ≤ B, ∃ m ≤ B,
      ∃ q : (Q ⊕ Fin m) → Finset (pieceVertex p Q ⊕ Fin N), ∃ A,
        IsRootedLabeledAbsorber r k (pieceSupport p Q) univ N m q A := by
  classical
  obtain ⟨B, hB⟩ := exists_bounded_finite_labeled_absorber r k (max C (r*C)) hr hrk
  refine ⟨B, ?_⟩
  intro α ι _ _ p Q hQ hp hdiv
  apply hB (pieceVertex p Q) Q
  · simpa using (pieceVertex_card_le p Q hQ hp).trans (le_max_right C (r*C))
  · simpa using hQ.trans (le_max_left C (r*C))
  · intro i _
    rw [pieceSupport_card]
    exact hp i.val i.property
  · exact pieceSupport_divisible p Q hdiv

end ExistenceOfDesigns.Uniform
