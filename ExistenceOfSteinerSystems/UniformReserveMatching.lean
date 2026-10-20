/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformCliqueReserve
public import ExistenceOfSteinerSystems.UniformReserveOverlap

/-! # Completing codegree-sparse leftovers inside a uniform reserve -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

theorem exists_cliquePacking_covering_sparse_leftover
    (V : Finset α) (r k d : ℕ) (hr : 0 < r) (hrk : r < k)
    (L R : Finset (Finset α))
    (hL : L ⊆ V.powersetCard r) (hR : R ⊆ V.powersetCard r)
    (hLR : Disjoint L R)
    (hdeg : ∀ s : Finset α, s.card = r - 1 → subsetDegree L s ≤ d)
    (hmany : ∀ e ∈ L,
      (2 * k.choose r - 3) * (2 ^ r * d * V.card ^ (k - r - 1)) <
        (cliqueReserveChoices V r k R e).card) :
    ∃ Q B, L ⊆ Q ∧ Q ⊆ L ∪ R ∧ IsDecomposition r k Q B := by
  apply exists_cliquePacking_covering_leftover V r k _ hr hrk L R hLR hmany
  intro f hf
  exact sum_cliqueHypergraph_codegree_le hr hrk hL hdeg (hR hf)
    (fun hfL => disjoint_left.mp hLR hfL hf)

end SteinerSystems.Uniform
