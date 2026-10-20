/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerCapBounds
public import ExistenceOfDesigns.UniformRefinerFlatNormalize

/-! # Capping a placed flat phase and normalizing its labels -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
lemma cap_flat_extension [Finite κ] [Finite ι] {r k i C μ M q : ℕ}
    (hi : i ≤ r) (hq : 0 < q) (hqμ : q ≤ μ)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ q)
    (p : ι → Finset α) (X : Finset ι) (V Z : Finset α)
    (p' : ι ⊕ κ → Finset α) (R Y : Finset (ι ⊕ κ))
    (H : Finset (Finset (ι ⊕ κ))) (DX DR DH : ℝ)
    (hroots : ∀ e, p' (Sum.inl e) = p e)
    (hnew : ∀ a ∈ R, ∀ e, a ≠ Sum.inl e)
    (h : IsLabeledRefinerWithRemainder r k p' R (X.map Function.Embedding.inl) Y H)
    (hc : HasRefinementParticipation C R (X.map Function.Embedding.inl) Y H)
    (hu : ∀ a ∈ X.map Function.Embedding.inl ∪ R, (p' a).card = r ∧ p' a ⊆ V)
    (hfresh : ∀ a ∈ R, (p' a ∩ Z).Nonempty)
    (hflat : IsFlat p' Y Z (i - 1)) (hi0 : 0 < i)
    (hXmult : HasSupportMultiplicity p X μ)
    (hRmult : HasSupportMultiplicity p' R M)
    (hDX : ∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ DX)
    (hDR : ∀ s, s.card = r - 1 → (labeledSubsetDegree p' R s : ℝ) ≤ DR)
    (hDH : ∀ s, s.card = r - 1 → (refinementSubsetDegree p' H s : ℝ) ≤ DH) :
    ∃ m, ∃ p'' : ι ⊕ Fin m → Finset α, ∃ R' T H',
      FlatRefinementCertificate r k i (max C (2 * 2 ^ (2 * q + 1))) μ (M + q * (μ + M))
        p X V Z (max ((q + 1) * DR + q * DX) (DH + (2 * 2 ^ (2 * q + 1) * (q + 1) : ℕ) * (DX + DR)))
        m p'' R' T H' := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  classical
  have hYR := h.remainder_subset
  have hYsupport := fun a ha => hu a (hYR ha)
  have hXm : HasSupportMultiplicity p' (X.map Function.Embedding.inl) μ :=
    hXmult.map_labels p' Function.Embedding.inl hroots
  obtain ⟨T, J, hcap, hcCap, hT, hTmult, hJ⟩ :=
    cap_refiner_remainder p' R (X.map Function.Embedding.inl) Y H h hc hq hmod
  let R' := R.map Function.Embedding.inl ∪ multiplicityReserve Y q
  let H' := H.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ J
  have hs : ∀ a ∈ ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ R',
      (multiplicitySupport p' q a).card = r ∧ multiplicitySupport p' q a ⊆ V := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact hu b (mem_union_left _ hb)
    · rcases mem_union.mp ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
        exact hu b (mem_union_right _ hb)
      · obtain ⟨b, hb, heq⟩ := multiplicityReserve_support (p := p') ha
        rw [heq]
        exact hYsupport b hb
  refine normalize_flat_extension p X V Z _ (multiplicitySupport p' q) R' T H'
    hroots ?_ hcap hcCap (fun a ha => (hs a ha).1) (fun a ha => (hs a ha).2)
    ?_ ?_ ?_ (fun e => (hTmult e).trans hqμ) (capped_reserve_multiplicity hXm hRmult hYR q) ?_ ?_
  · intro a ha e hae
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, hba⟩ := mem_map.mp ha
      exact hnew b hb e (Sum.inl.inj (hba.trans hae))
    · obtain ⟨j, hj⟩ := multiplicityReserve_new ha
      cases hj.symm.trans hae
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact hfresh b hb
    · obtain ⟨b, hb, heq⟩ := multiplicityReserve_support (p := p') ha
      rw [heq]
      exact flat_edge_meets_pool (by omega : i - 1<r) (hYsupport b hb).1 (hflat b hb)
  · intro a ha
    exact hflat.multiplicityReserve q a (hT ha)
  · intro a ha e hae
    obtain ⟨j, hj⟩ := multiplicityReserve_new (hT ha)
    cases hj.symm.trans hae
  · intro s hs
    have hbound := capped_reserve_degree_le (p := p') h.disjoint hYR q s
    have hDx : (labeledSubsetDegree p' (X.map Function.Embedding.inl) s : ℝ) ≤ DX := by
      rw [labeledSubsetDegree_map_preserving_support p p' Function.Embedding.inl hroots]
      exact hDX s hs
    have hb : (labeledSubsetDegree (multiplicitySupport p' q) R' s : ℝ) ≤ (q + 1) * DR + q * DX
        := by
      have hb' : (labeledSubsetDegree (multiplicitySupport p' q) R' s : ℝ) ≤ ((q : ℝ) + 1) *
          (labeledSubsetDegree p' R s : ℝ) + q * (labeledSubsetDegree p' (X.map
              Function.Embedding.inl) s : ℝ) := by
        exact_mod_cast hbound
      exact hb'.trans (add_le_add (mul_le_mul_of_nonneg_left (hDR s hs) (by positivity))
        (mul_le_mul_of_nonneg_left hDx (by positivity)))
    exact hb.trans (le_max_left _ _)
  · intro s hs
    have hbound := capped_family_degree_le h.disjoint hYR q ((2 * 2 ^ (2 * q + 1)) * (q + 1)) H
        J hJ s
    have hDx : (labeledSubsetDegree p' (X.map Function.Embedding.inl) s : ℝ) ≤ DX := by
      rw [labeledSubsetDegree_map_preserving_support p p' Function.Embedding.inl hroots]
      exact hDX s hs
    have hb : (refinementSubsetDegree (multiplicitySupport p' q) H' s : ℝ) ≤ DH + (2 * 2 ^ (2 *
        q + 1) * (q + 1) : ℕ) * (DX + DR) := by
      have hb' : (refinementSubsetDegree (multiplicitySupport p' q) H' s : ℝ) ≤
          (refinementSubsetDegree p' H s : ℝ) + (2 * 2 ^ (2 * q + 1) * (q + 1) : ℕ) *
            ((labeledSubsetDegree p' (X.map Function.Embedding.inl) s : ℝ) +
                labeledSubsetDegree p' R s) := by
        exact_mod_cast hbound
      exact hb'.trans (add_le_add (hDH s hs) (mul_le_mul_of_nonneg_left
        (add_le_add hDx (hDR s hs)) (by positivity)))
    exact hb.trans (le_max_right _ _)

end ExistenceOfDesigns.Uniform
