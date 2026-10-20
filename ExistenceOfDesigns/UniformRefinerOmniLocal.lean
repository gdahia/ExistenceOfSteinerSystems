/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerCliqueBounds
public import ExistenceOfDesigns.UniformRefinerLocalBounds
public import ExistenceOfDesigns.UniformRefinerOmni

/-! # Geometric witnesses extracted from a lower-uniformity omni-absorber -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A fixed family of vertex roots and an off-decomposition, including the two
consecutive-rank incidence bounds needed for random placement of local refiners. -/
theorem IsLabeledOmniAbsorber.local_witnesses {r k B M μ DX DA : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) {p : ι → Finset α} {X A : Finset ι}
    {H : Finset (Finset ι)} (h : IsLabeledOmniAbsorber r k p A X H)
    (Y Z : Finset α)
    (hE : ∀ e ∈ X ∪ A, (p e).card = r ∧ p e ⊆ Z)
    (hfresh : ∀ e ∈ A, (p e ∩ (Z \ Y)).Nonempty)
    (hold : ∀ Q ∈ H, (Q ∩ X).card ≤ 1)
    (hpart : ∀ e, Pseudorandom.degree H e ≤ B)
    (hmult : ∀ e, ((X ∪ A).filter (p · = e)).card ≤ M)
    (hμ : ∀ e, (X.filter (p · = e)).card ≤ μ)
    (hDX : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ DX)
    (hDA : ∀ s, s.card = r - 1 → labeledSubsetDegree p A s ≤ DA) :
    ∃ (t : Finset ι → Finset α) (J₀ : Finset (Finset ι)),
      J₀ ⊆ H ∧ (J₀ : Set (Finset ι)).PairwiseDisjoint id ∧ J₀.biUnion id = A ∧
      (∀ Q ∈ H, IsLabeledClique r k p Q (t Q)) ∧
      (∀ Q ∈ H, t Q ⊆ Z) ∧
      (∀ Q ∈ H, (t Q ∩ Y).card ≤ r) ∧
      (∀ Q ∈ H, (t Q ∩ Y).card = r → ∃ e ∈ X, p e = t Q ∩ Y) ∧
      (∀ s, s.card = r - 1 → (H.filter (fun Q => s ⊆ t Q)).card ≤ B * (DX + DA)) ∧
      (∀ s, s.card = r → (H.filter (fun Q => s ⊆ t Q)).card ≤ B * M) ∧
      (∀ s ⊆ Y, s.card = r → (H.filter (fun Q => s ⊆ t Q)).card ≤ B * μ) := by
  classical
  have hex (Q : Finset ι) : ∃ t, Q ∈ H → IsLabeledClique r k p Q t := by
    by_cases hQ : Q ∈ H
    · obtain ⟨t, ht⟩ := h.cliques Q hQ
      exact ⟨t, fun _ => ht⟩
    · exact ⟨∅, fun hQ' => False.elim (hQ hQ')⟩
  choose t ht using hex
  obtain ⟨J₀, hJ, hJdec⟩ := h.exists_decomposition
  have hfresh' : ∀ e ∈ A, ¬ p e ⊆ Y := by
    intro e he heY
    obtain ⟨v, hv⟩ := hfresh e he
    exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (heY (mem_inter.mp hv).1)
  refine ⟨t, J₀, hJ, hJdec.disjoint, hJdec.cover, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    rw [← (ht Q hQ).support hr hrk]
    intro v hv
    obtain ⟨e, heQ, hve⟩ := mem_biUnion.mp hv
    exact (hE e (h.subset Q hQ heQ)).2 hve
  · intro Q hQ
    exact (ht Q hQ).old_vertices_le hr X A Y (h.subset Q hQ) hfresh' (hold Q hQ)
  · intro Q hQ hcard
    exact (ht Q hQ).old_vertices_input X A Y (h.subset Q hQ) hfresh' hcard
  · intro s hs
    have hb := clique_family_subset_incidence_le hrk p t H (X ∪ A) ht h.subset
      (fun e _ => hpart e) s (hs ▸ Nat.sub_le r 1)
    rw [labeledSubsetDegree_union p h.disjoint.symm] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (hDX s hs) (hDA s hs)))
  · intro s hs
    exact clique_family_large_subset_incidence_le hrk p t H (X ∪ A) ht h.subset
      (fun e _ => hpart e) (fun e he => (hE e he).1) hmult s hs.ge
  · intro s hsY hs
    exact clique_family_old_face_incidence_le p t H X A Y ht h.subset hfresh'
      (fun e _ => hpart e) hμ s hs hsY

end ExistenceOfDesigns.Uniform
