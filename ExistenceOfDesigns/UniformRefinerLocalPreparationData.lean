/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.RefinerParticipation
public import ExistenceOfDesigns.UniformRefinerFlatness
public import ExistenceOfDesigns.UniformRefinerLocal

/-! # A normalized local component with geometric and algebraic certificates -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- A local refiner with specified roots, fresh labels, participation, and degree bounds. -/
structure PreparedLocalRefiner (α ι κ : Type) [DecidableEq α] [DecidableEq ι]
    [DecidableEq κ] (r k i C K U C₀ DL : ℕ) (S Y Z : Finset α)
    (p : ι → Finset α) (X : Finset ι) where
  /-- The vertex set represented by each label. -/
  support : ι ⊕ κ → Finset α
  roots : ∀ e, support (Sum.inl e) = p e
  /-- The reserve labels used by the construction. -/
  reserve : Finset (ι ⊕ κ)
  /-- The labels left for a subsequent refinement step. -/
  remainder : Finset (ι ⊕ κ)
  /-- The family of labeled refinement pieces. -/
  family : Finset (Finset (ι ⊕ κ))
  /-- The vertex root assigned to each refinement piece. -/
  root : Finset (ι ⊕ κ) → Finset α
  local_refiner : IsLocalRefiner r k S support reserve (X.map Function.Embedding.inl) remainder
    family
  participation : HasRefinementParticipation C reserve (X.map Function.Embedding.inl) remainder
    family
  new_labels : ∀ e ∈ reserve, ∃ a, e = Sum.inr a
  reserve_uniform : ∀ e ∈ reserve, (support e).card = r ∧ support e ⊆ S ∪ Z
  reserve_fresh : ∀ e ∈ reserve, (support e ∩ (Z \ Y)).Nonempty
  remainder_flat : IsFlat support remainder Z (i - 1)
  root_subset : ∀ Q ∈ family, root Q ⊆ Z
  root_card : ∀ Q ∈ family, (root Q).card = k - i
  root_flat : ∀ Q ∈ family, (root Q ∩ Y).card ≤ r - i
  old_input : ∀ Q ∈ family, (root Q ∩ Y).card = r - i →
    ∃ e ∈ X, p e = S ∪ (root Q ∩ Y)
  root_eq : ∀ Q ∈ family, Q.biUnion support = S ∪ root Q
  lower_degree : ∀ s, s.card = r - i - 1 → (family.filter (fun Q => s ⊆ root Q)).card ≤ DL
  upper_degree : ∀ s, s.card = r - i → (family.filter (fun Q => s ⊆ root Q)).card ≤ U
  old_degree : ∀ s ⊆ Y, s.card = r - i → (family.filter (fun Q => s ⊆ root Q)).card ≤ C₀
  reserve_bound : ∀ s, labeledSubsetDegree support reserve s ≤
    K * (family.filter (fun Q => s ⊆ S ∪ root Q)).card

end ExistenceOfDesigns.Uniform
