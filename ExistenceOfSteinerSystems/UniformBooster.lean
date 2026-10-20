/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformTransversal
public import ExistenceOfSteinerSystems.UniformBoosterBase

/-! # Polynomial orthogonal boosters in arbitrary uniformity -/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]

/-- Remove the zero polynomial block from one transversal decomposition.
Changing its highest coefficient provides the orthogonal on-decomposition. -/
theorem transversal_orthogonal_booster (r : ℕ) (hr : 0 < r) (x : ι ↪ F)
    (hrk : r ≤ Fintype.card ι) :
    IsOrthogonalBooster r (Fintype.card ι) (transversalBlock r x 0 0)
      (transversalEdges r \ (transversalBlock r x 0 0).powersetCard r) := by
  have hroot : transversalBlock r x 0 0 ∈ transversalBlocks r x 0 :=
    mem_image.mpr ⟨0, mem_univ _, rfl⟩
  have hsub := transversalBlock_edges_subset r x 0 0
  refine ⟨transversalBlock_card r x 0 0, disjoint_sdiff_self_left, ?_, ?_⟩
  · exact ⟨(transversalBlocks r x 0).erase (transversalBlock r x 0 0),
      (transversalBlocks_decompose r hr x 0).erase_block hr hrk hroot⟩
  · refine ⟨transversalBlocks r x 1, ?_, ?_⟩
    · rw [sdiff_union_of_subset hsub]
      exact transversalBlocks_decompose r hr x 1
    · intro b hb
      obtain ⟨a, _, rfl⟩ := mem_image.mp hb
      rw [← powersetCard_inter, card_powersetCard]
      have h := Nat.choose_le_choose r (transversalBlock_inter_card_le r x 1 0 a 0 one_ne_zero)
      simpa using h

/-- Every finite clique size admits an orthogonal booster in every positive
uniformity at most that size. -/
theorem exists_orthogonal_booster (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    ∃ p : ℕ, p.Prime ∧ ∃ s : Finset (Fin k × ZMod p),
      ∃ A : Finset (Finset (Fin k × ZMod p)), IsOrthogonalBooster r k s A := by
  classical
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes k
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (ZMod p) := by simpa using hkp
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨p, hp, transversalBlock r x 0 0,
    transversalEdges r \ (transversalBlock r x 0 0).powersetCard r, ?_⟩
  simpa only [Fintype.card_fin] using transversal_orthogonal_booster r hr x (by simpa using hrk)

end SteinerSystems.Uniform
