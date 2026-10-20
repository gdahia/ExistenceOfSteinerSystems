/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFlatness
public import Mathlib.Basic.Real.Basic

/-! # Quantitative link inputs for induction on uniformity -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma labeledLink_multiplicity_le (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (μ : ℕ) (hμ : ∀ e, (X.filter (p · = e)).card ≤ μ)
    (e : Finset α) :
    ((labeledLinkEdges p X S).filter (fun a => p a \ S = e)).card ≤ μ := by
  apply (card_le_card (show
    (labeledLinkEdges p X S).filter (fun a => p a \ S = e) ⊆
      X.filter (p · = S ∪ e) from ?_)).trans (hμ _)
  intro a ha
  obtain ⟨haL, hae⟩ := mem_filter.mp ha
  obtain ⟨haX, hSa⟩ := mem_filter.mp haL
  refine mem_filter.mpr ⟨haX, ?_⟩
  rw [← hae, union_sdiff_of_subset hSa]

lemma labeledLink_ambient_of_flat {p : ι → Finset α} {X : Finset ι}
    {Y S : Finset α} {i : ℕ} (hflat : IsFlat p X Y i)
    (hS : S.card = i) (hSY : Disjoint S Y) :
    ∀ e ∈ labeledLinkEdges p X S, p e \ S ⊆ Y := by
  intro e he
  have heq := flat_link_outside_eq hflat hS hSY he
  intro v hv
  by_contra hvY
  exact (mem_sdiff.mp hv).2 (heq ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, hvY⟩)

lemma labeledLink_codegree_bound {r : ℕ} (p : ι → Finset α) (X : Finset ι)
    (S : Finset α) (hSr : S.card < r) (D : ℝ) (hD : 0 ≤ D)
    (hdeg : ∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ D) :
    ∀ s, s.card = r - S.card - 1 →
      (labeledSubsetDegree (fun e => p e \ S) (labeledLinkEdges p X S) s : ℝ) ≤ D := by
  intro s hs
  by_cases hSs : Disjoint S s
  · rw [labeledSubsetDegree_link p X S s hSs]
    apply hdeg
    rw [card_union_of_disjoint hSs, hs]
    omega
  · have hzero : labeledSubsetDegree (fun e => p e \ S) (labeledLinkEdges p X S) s = 0 := by
      unfold labeledSubsetDegree
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he hse
      apply hSs
      exact disjoint_left.mpr (fun v hvS hvs => (mem_sdiff.mp (hse hvs)).2 hvS)
    simpa only [hzero, Nat.cast_zero] using hD

end ExistenceOfDesigns.Uniform
