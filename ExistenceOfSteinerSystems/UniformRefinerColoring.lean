/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRootLayering
public import ExistenceOfSteinerSystems.RefinerParticipation

/-! # Coloring edge labels so that each piece meets each color at most once -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Bounded piece sizes and bounded label participation give a fixed coloring
whose labels can be replaced simultaneously within each color. -/
theorem exists_refiner_label_coloring (C : ℕ) (I : Finset ι)
    (H : Finset (Finset ι))
    (hcard : ∀ Q ∈ H, Q.card ≤ C)
    (hdegree : ∀ i, Pseudorandom.degree H i ≤ C) :
    ∃ color : ι → Fin (C * C + 1),
      ∀ Q ∈ H, ∀ a, (I.filter (fun i => i ∈ Q ∧ color i = a)).card ≤ 1 := by
  classical
  let root : ι → Finset (Finset ι) := fun i => H.filter (i ∈ ·)
  have hs : ∀ i ∈ I, (root i).card ≤ C := fun i _ => hdegree i
  have hd : ∀ s : Finset (Finset ι), s.card = 1 →
      (I.filter (fun i => s ⊆ root i)).card ≤ C := by
    intro s hs
    obtain ⟨Q, rfl⟩ := card_eq_one.mp hs
    by_cases hQ : Q ∈ H
    · apply (card_le_card (show I.filter (fun i => {Q} ⊆ root i) ⊆ Q from ?_)).trans
        (hcard Q hQ)
      intro i hi
      have := singleton_subset_iff.mp (mem_filter.mp hi).2
      exact (mem_filter.mp this).2
    · have hz : I.filter (fun i => {Q} ⊆ root i) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro i hi hsub
        exact hQ (mem_filter.mp (singleton_subset_iff.mp hsub)).1
      rw [hz, card_empty]
      exact Nat.zero_le _
  obtain ⟨color, hc⟩ := exists_root_layers 1 C C 1 (C * C + 1)
    (by simp) I root hs hd
  refine ⟨color, ?_⟩
  intro Q hQ a
  have hh := hc a {Q} (by simp)
  have heq : I.filter (fun i => color i = a ∧ {Q} ⊆ root i) =
      I.filter (fun i => i ∈ Q ∧ color i = a) := by
    apply filter_congr
    intro i hi
    simp [root, hQ, and_comm]
  rwa [heq] at hh

end SteinerSystems.Uniform
