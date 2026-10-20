/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerLocalPreparationMap
public import ExistenceOfSteinerSystems.UniformRefinerOmniLocal

/-! # A normalized local component with geometric and algebraic certificates -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset

structure PreparedLocalRefiner (α ι κ : Type) [DecidableEq α] [DecidableEq ι]
    [DecidableEq κ] (r k i C K U C₀ DL : ℕ) (S Y Z : Finset α)
    (p : ι → Finset α) (X : Finset ι) where
  support : ι ⊕ κ → Finset α
  roots : ∀ e, support (Sum.inl e) = p e
  reserve : Finset (ι ⊕ κ)
  remainder : Finset (ι ⊕ κ)
  family : Finset (Finset (ι ⊕ κ))
  root : Finset (ι ⊕ κ) → Finset α
  local_refiner : IsLocalRefiner r k S support reserve (X.map Function.Embedding.inl) remainder family
  participation : HasRefinementParticipation C reserve (X.map Function.Embedding.inl) remainder family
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

end SteinerSystems.Uniform
