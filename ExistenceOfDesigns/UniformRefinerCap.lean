/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerMultiplicityGlobal
public import ExistenceOfDesigns.UniformRefinerParticipation
public import ExistenceOfDesigns.UniformRefinerLabelMap
public import ExistenceOfDesigns.UniformRefinerFlatness
public import ExistenceOfDesigns.RefinerMultiplicityGlobalParticipation
public import ExistenceOfDesigns.RefinerParticipationAssembly
public import ExistenceOfDesigns.RefinerStages

/-! # Capping a remainder after a flatness phase -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma multiplicityReserve_disjoint_old (X E : Finset ι) (q : ℕ) :
    Disjoint (multiplicityReserve X q) (E.map Function.Embedding.inl) := by
  apply disjoint_left.mpr
  intro a haR haE
  obtain ⟨e, he, rfl⟩ := mem_map.mp haE
  simpa [multiplicityReserve] using haR

omit [DecidableEq α] [DecidableEq ι] in
lemma multiplicityReserve_support {p : ι → Finset α} {X : Finset ι} {q : ℕ}
    {a : MultiplicityLabel ι q} (ha : a ∈ multiplicityReserve X q) :
    ∃ e ∈ X, multiplicitySupport p q a = p e := by
  obtain ⟨⟨e, j⟩, he, rfl⟩ := mem_map.mp ha
  exact ⟨e, (mem_product.mp he).1, rfl⟩

omit [DecidableEq ι] in
lemma multiplicityReserve_new {X : Finset ι} {q : ℕ} {a : MultiplicityLabel ι q}
    (ha : a ∈ multiplicityReserve X q) : ∃ j, a = Sum.inr j := by
  obtain ⟨j, hj, rfl⟩ := mem_map.mp ha
  exact ⟨j, rfl⟩

omit [DecidableEq ι] in
/-- The multiplicity reduction preserves flatness since it leaves every edge
support unchanged. -/
lemma IsFlat.multiplicityReserve {p : ι → Finset α} {X : Finset ι} {Z : Finset α}
    {i : ℕ} (h : IsFlat p X Z i) (q : ℕ) :
    IsFlat (multiplicitySupport p q) (multiplicityReserve X q) Z i := by
  intro a ha
  obtain ⟨e, he, heq⟩ := multiplicityReserve_support (p := p) ha
  rw [heq]
  exact h e he

/-- Compose with a parallel-class refiner. The new remainder uses only new
labels, has bounded multiplicity, and retains every support property. -/
theorem cap_refiner_remainder {r k C q : ℕ} (p : ι → Finset α)
    (R X Y : Finset ι) (H : Finset (Finset ι))
    (h : IsLabeledRefinerWithRemainder r k p R X Y H)
    (hC : HasRefinementParticipation C R X Y H)
    (hq : 0 < q) (hmod : ∀ j < r, (k - j).choose (r - j) ∣ q) :
    ∃ T : Finset (MultiplicityLabel ι q), ∃ J : Finset (Finset (MultiplicityLabel ι q)),
      IsLabeledRefinerWithRemainder r k (multiplicitySupport p q)
        (R.map Function.Embedding.inl ∪ multiplicityReserve Y q)
        (X.map Function.Embedding.inl) T
        (H.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ J) ∧
      HasRefinementParticipation (max C (2 * 2 ^ (2 * q + 1)))
        (R.map Function.Embedding.inl ∪ multiplicityReserve Y q)
        (X.map Function.Embedding.inl) T
        (H.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ J) ∧
      T ⊆ multiplicityReserve Y q ∧
      (∀ e, (T.filter (multiplicitySupport p q · = e)).card ≤ q) ∧
      (∀ s, (J.filter (fun Q => s ⊆ Q.biUnion (multiplicitySupport p q))).card ≤
        (2 * 2 ^ (2 * q + 1)) * (q + 1) * labeledSubsetDegree p Y s) := by
  obtain ⟨T, J, hJ, hT, hmult, hQ, hpart, hfamily, _⟩ :=
    exists_global_multiplicity_refiner r k q p Y hq hmod
  have hmap := h.map_labels (multiplicitySupport p q) Function.Embedding.inl (fun _ => rfl)
  have hnew : Disjoint (multiplicityReserve Y q)
      (X.map Function.Embedding.inl ∪ R.map Function.Embedding.inl) := by
    rw [← map_union]
    exact multiplicityReserve_disjoint_old Y (X ∪ R) q
  have hJ' : IsLabeledRefinerWithRemainder r k (multiplicitySupport p q)
      (multiplicityReserve Y q) (Y.map Function.Embedding.inl) T J := hJ
  have hcomp := hmap.trans hJ' hnew
  have hcmap := (hC.map_labels (Function.Embedding.inl : ι ↪ MultiplicityLabel ι q)).mono (le_max_left C (2 * 2 ^ (2 * q + 1)))
  have hcJ := (multiplicity_refinement_participation Y q T J hT hQ hpart).mono
    (le_max_right C (2 * 2 ^ (2 * q + 1)))
  have hccomp := refinementParticipation_trans hmap hJ' hcmap hcJ hnew
  exact ⟨T, J, hcomp, hccomp, hT, hmult, hfamily⟩

end ExistenceOfDesigns.Uniform
