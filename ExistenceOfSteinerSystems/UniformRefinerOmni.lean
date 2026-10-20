/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerClique
public import ExistenceOfSteinerSystems.UniformRefinerRemainder

/-! # Clique decompositions and omni-absorbers with labeled edges -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A labeled clique partition. Distinct labels may have the same support
in the whole hypergraph, but every individual clique has distinct supports. -/
structure IsLabeledCliqueDecomposition (r k : ℕ) (p : ι → Finset α)
    (E : Finset ι) (H : Finset (Finset ι)) : Prop where
  cliques : ∀ Q ∈ H, ∃ t, IsLabeledClique r k p Q t
  disjoint : (H : Set (Finset ι)).PairwiseDisjoint id
  cover : H.biUnion id = E

lemma IsLabeledCliqueDecomposition.divisible {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledCliqueDecomposition r k p E H) : IsLabeledDivisible r k p E := by
  rw [← h.cover]
  exact IsLabeledDivisible.biUnion H (fun Q hQ => by
    obtain ⟨t, ht⟩ := h.cliques Q hQ
    exact ht.divisible) h.disjoint

/-- A universal labeled absorber whose fixed refinement pieces are cliques. -/
structure IsLabeledOmniAbsorber (r k : ℕ) (p : ι → Finset α)
    (A X : Finset ι) (H : Finset (Finset ι)) : Prop
    extends IsLabeledRefiner r k p A X H where
  cliques : ∀ Q ∈ H, ∃ t, IsLabeledClique r k p Q t

lemma IsLabeledOmniAbsorber.exists_decomposition {r k : ℕ} {p : ι → Finset α}
    {A X : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledOmniAbsorber r k p A X H) :
    ∃ J ⊆ H, IsLabeledCliqueDecomposition r k p A J := by
  obtain ⟨J, hJ, hd, hc⟩ := h.refine ∅ (empty_subset _) (by
    intro s hs
    simp [labeledSubsetDegree])
  exact ⟨J, hJ, ⟨fun Q hQ => h.cliques Q (hJ hQ), hd, by simpa using hc⟩⟩

/-- A finite absorber for a labeled input on a vertex extension. -/
structure IsRootedLabeledAbsorber (r k : ℕ) (p : ι → Finset α) (X : Finset ι)
    (N m : ℕ) (p' : (ι ⊕ Fin m) → Finset (α ⊕ Fin N))
    (A : Finset (ι ⊕ Fin m)) : Prop where
  roots : ∀ i, p' (Sum.inl i) = (p i).map Function.Embedding.inl
  new_labels : ∀ a ∈ A, ∃ j, a = Sum.inr j
  fresh : ∀ a ∈ A, ∃ v, Sum.inr v ∈ p' a
  off : ∃ H, IsLabeledCliqueDecomposition r k p' A H
  on : ∃ H, IsLabeledCliqueDecomposition r k p' (A ∪ X.map Function.Embedding.inl) H

end SteinerSystems.Uniform
