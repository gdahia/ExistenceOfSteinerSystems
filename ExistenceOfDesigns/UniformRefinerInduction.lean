/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFlatToWeak
public import ExistenceOfDesigns.UniformRefinerToOmniIteration
public import ExistenceOfDesigns.UniformRefinerPacket

/-! # Induction on uniformity through lower-dimensional omni-absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

lemma HasDenseSparseOmni.mono_input_multiplicity {r k μ ν : ℕ}
    (h : HasDenseSparseOmni r k ν) (hμν : μ ≤ ν) : HasDenseSparseOmni r k μ := by
  obtain ⟨C, L, hC, A, hA, n₀, hd, hs⟩ := h
  refine ⟨C, L, hC, A, hA, n₀, ?_, ?_⟩
  · intro α ι _ _ _ _ p X S P hn hPS hSP hsupport hμ hdegree
    apply hd α ι p X S P hn hPS hSP hsupport (fun e => (hμ e).trans hμν)
    intro s hsc
    exact (hdegree s hsc).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hμν) (Nat.cast_nonneg _))
  · intro ε hε
    obtain ⟨ρ, hρ, n₁, hstep⟩ := hs ε hε
    refine ⟨ρ, hρ, n₁, ?_⟩
    intro α ι _ _ _ _ p X S P hn hPS hSP hsupport hμ hdegree
    exact hstep α ι p X S P hn hPS hSP hsupport (fun e => (hμ e).trans hμν) hdegree

/-- The first phase starts the induction at uniformity one. Every other phase
uses only omni-absorbers of strictly smaller positive uniformity. -/
theorem has_dense_sparse_omni_of_flat_refinement
    (first : ∀ r k μ b : ℕ, 0 < r → r < k → 0 < b →
      multiplicityPacketSize r k ≤ μ → HasDenseSparseFlatRefinement r k r μ b)
    (lower : ∀ r k i μ b : ℕ, 0 < i → i < r → r < k → 0 < b →
      multiplicityPacketSize r k ≤ μ →
      HasDenseSparseOmni (r - i) (k - i) μ →
      HasDenseSparseFlatRefinement r k i μ b) :
    ∀ r k μ : ℕ, 0 < r → r < k → HasDenseSparseOmni r k μ := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k μ hr hrk
    let ν := max μ (multiplicityPacketSize r k)
    have hpacket : multiplicityPacketSize r k ≤ ν := le_max_right _ _
    have hphases : ∀ i, 0 < i → i ≤ r →
        HasDenseSparseFlatRefinement r k i ν (12 * 2 ^ r) := by
      intro i hi hir
      obtain hlt | rfl := lt_or_eq_of_le hir
      · exact lower r k i ν _ hi hlt hrk (by positivity) hpacket
          (ih (r - i) (by omega) (k - i) ν (by omega) (by omega))
      · exact first _ k ν _ hr hrk (by positivity) hpacket
    have hν := (has_dense_sparse_weak_refinement_of_flat_phases hr hphases).toOmni hr hrk.le
    exact hν.mono_input_multiplicity (le_max_left _ _)

end ExistenceOfDesigns.Uniform
