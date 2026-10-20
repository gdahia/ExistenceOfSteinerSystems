/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalPreparation
public import ExistenceOfDesigns.UniformRefinerOmniBounds

/-! # Preparing cone components directly from lower omni certificates -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma labeledLink_multiplicity {p : ι → Finset α} {X : Finset ι} {μ : ℕ}
    (h : HasSupportMultiplicity p X μ) (S : Finset α) :
    HasSupportMultiplicity (fun e => p e \ S) (labeledLinkEdges p X S) μ := by
  intro t
  apply (card_le_card (show (labeledLinkEdges p X S).filter (fun e => p e \ S = t) ⊆
    X.filter (fun e => p e = S ∪ t) from ?_)).trans (h (S ∪ t))
  intro e he
  obtain ⟨he, ht⟩ := mem_filter.mp he
  obtain ⟨heX, hSe⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨heX, ?_⟩
  rw [← ht, union_sdiff_of_subset hSe]

omit [DecidableEq ι] in
lemma labeledLink_codegree {p : ι → Finset α} {X : Finset ι} {r i D : ℕ}
    (hir : i < r) (S : Finset α) (hS : S.card = i)
    (h : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D) :
    ∀ s, s.card = r - i - 1 →
      labeledSubsetDegree (fun e => p e \ S) (labeledLinkEdges p X S) s ≤ D := by
  intro s hs
  by_cases hSs : Disjoint S s
  · rw [labeledSubsetDegree_link p X S s hSs]
    apply h
    rw [card_union_of_disjoint hSs, hS, hs]
    omega
  · have he : (labeledLinkEdges p X S).filter (fun e => s ⊆ p e \ S) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hse
      exact hSs ((disjoint_sdiff_self_left : Disjoint (p e \ S) S).mono_left hse).symm
    simp only [labeledSubsetDegree, he, card_empty, Nat.zero_le]

omit [DecidableEq ι] in
lemma supportMultiplicity_map_on {β : Type}
    (p : ι → Finset α) (q : β → Finset α) (f : ι ↪ β) (E : Finset ι)
    (hf : ∀ e ∈ E, q (f e) = p e) {μ : ℕ} (h : HasSupportMultiplicity p E μ) :
    HasSupportMultiplicity q (E.map f) μ := by
  intro s
  rw [filter_map, card_map]
  have he : E.filter (fun e => q (f e) = s) = E.filter (fun e => p e = s) := by
    apply filter_congr
    intro e he
    rw [hf e he]
  exact (congrArg card he).le.trans (h s)

/-- A lower-uniformity certificate is sufficient for the full prepared local
component; original input degree and multiplicity control its link. -/
theorem RefinedOmniCertificate.prepare_local {r k i M B U μ D m : ℕ} {DA : ℝ}
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (S Y Z : Finset α) (hS : S.card = i) (hSZ : Disjoint S Z)
    (p : ι → Finset α) (X : Finset ι) (q : ι ⊕ Fin m → Finset α)
    (A : Finset (ι ⊕ Fin m)) (H : Finset (Finset (ι ⊕ Fin m)))
    (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (h : RefinedOmniCertificate (r - i) (k - i) B U (fun e => p e \ S)
      (labeledLinkEdges p X S) Z (Z \ Y) DA m q A H) :
    Nonempty (PreparedLocalRefiner α ι (LocalExtensionAux α ι m M) r k i
      (max (max (k.choose r) B) 1) ((M + 1) * k.choose r) (B * U) (B * μ)
      (B * (D + ⌈DA⌉₊)) S Y Z p (labeledLinkEdges p X S)) := by
  apply prepare_local_refiner hi hir hrk hM hmod S Y Z hS hSZ p
    (labeledLinkEdges p X S) q A H h.roots
    (fun e he => (mem_filter.mp he).2) h.new_labels h.omni
    (fun e he => ⟨h.uniform e he, h.ambient e he⟩) h.fresh h.old_card h.participation
    h.multiplicity
  · exact supportMultiplicity_map_on (fun e => p e \ S) q Function.Embedding.inl _
      (fun e _ => h.roots e) (labeledLink_multiplicity hμ S)
  · intro s hs
    rw [labeledSubsetDegree_map_on (fun e => p e \ S) q Function.Embedding.inl _
      (fun e _ => h.roots e)]
    exact labeledLink_codegree hir S hS hD s hs
  · intro s hs
    exact_mod_cast (h.reserve_degree s hs).trans (Nat.le_ceil DA)

end ExistenceOfDesigns.Uniform
