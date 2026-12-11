/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multiplicity.Global
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ParticipationComposition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Putting a finite refinement step into a standard label type

## Main definitions

* `normalizeThreeLabelExtensions`: three successive finite label extensions flattened into one.

## Main statements

* `transport_weak_refinement`: relabeling preserves all fields of a weak refinement step.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

/-- Flatten three successive finite label extensions into a single finite extension. -/
@[expose]
noncomputable def normalizeThreeLabelExtensions (ι β γ τ : Type*)
    [Fintype β] [Fintype γ] [Fintype τ] :
    ((ι ⊕ β) ⊕ γ) ⊕ τ ≃ ι ⊕ Fin (Fintype.card (β ⊕ (γ ⊕ τ))) :=
  ((Equiv.sumAssoc (ι ⊕ β) γ τ).trans (Equiv.sumAssoc ι β (γ ⊕ τ))).trans
    (Equiv.sumCongr (Equiv.refl ι) (Fintype.equivFin (β ⊕ (γ ⊕ τ))))

@[simp] private lemma normalizeThreeLabelExtensions_old {ι : Type*} (β γ τ : Type*)
    [Fintype β] [Fintype γ] [Fintype τ] (i : ι) :
    normalizeThreeLabelExtensions ι β γ τ (Sum.inl (Sum.inl (Sum.inl i))) = Sum.inl i := rfl

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma support_fiber_card_map {p : ι → Finset α} {p' : κ → Finset α}
    {f : ι ↪ κ} (hf : ∀ i, p' (f i) = p i) (E : Finset ι) (e : Finset α) :
    ((E.map f).filter (p' · = e)).card = (E.filter (p · = e)).card := by
  rw [filter_map]
  simp only [Function.comp_apply, hf, card_map]

/-- Relabeling preserves all fields needed by a weak refinement step. -/
theorem transport_weak_refinement {k C d m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S Z : Finset α}
    {old : ι ↪ κ} {e : κ ≃ ι ⊕ Fin m}
    (he : ∀ i, e (old i) = Sum.inl i)
    {p₀ : κ → Finset α} {R Y : Finset κ} {H : Finset (Finset κ)}
    (hp : ∀ i, p₀ (old i) = p i) (hnew : ∀ i, old i ∉ R)
    (hr : IsLabeledPairRefinerWithRemainder k p₀ R (X.map old) Y H)
    (hc : HasRefinementParticipation C R (X.map old) Y H)
    (hs : ∀ i ∈ X.map old ∪ R, p₀ i ∈ S.powersetCard 2)
    (hZS : Z ⊆ S) (hZcard : Z.card ≤ S.card / 2)
    (hY : ∀ i ∈ Y, p₀ i ⊆ Z)
    (hm : ∀ f, (Y.filter (p₀ · = f)).card ≤ multiplicityPacketSize k)
    (hdeg : ∀ v, labeledPairDegree p₀ R v ≤ C * (d + 1)) :
    ∃ p' : (ι ⊕ Fin m) → Finset α,
    ∃ R' Y' : Finset (ι ⊕ Fin m), ∃ H' : Finset (Finset (ι ⊕ Fin m)),
      (∀ i, p' (Sum.inl i) = p i) ∧
      (∀ i ∈ R', ∃ j, i = Sum.inr j) ∧
      IsLabeledPairRefinerWithRemainder k p' R' (X.map Function.Embedding.inl) Y' H' ∧
      HasRefinementParticipation C R' (X.map Function.Embedding.inl) Y' H' ∧
      (∀ i ∈ X.map Function.Embedding.inl ∪ R', p' i ∈ S.powersetCard 2) ∧
      Z ⊆ S ∧ Z.card ≤ S.card / 2 ∧
      (∀ i ∈ Y', p' i ⊆ Z) ∧
      (∀ f, (Y'.filter (p' · = f)).card ≤ multiplicityPacketSize k) ∧
      (∀ v, labeledPairDegree p' R' v ≤ C * (d + 1)) := by
  classical
  let p' := p₀ ∘ e.symm
  have hep : ∀ i, p' (e i) = p₀ i := fun i => by simp [p']
  have hX : (X.map old).map e.toEmbedding = X.map Function.Embedding.inl := by
    rw [map_map]
    congr 1
    ext i
    exact he i
  have hro := hr.map_labels (f := e.toEmbedding) hep
  have hco := hc.map_labels e.toEmbedding
  rw [hX] at hro hco
  refine ⟨p', R.map e.toEmbedding, Y.map e.toEmbedding,
    H.map (mapEmbedding e.toEmbedding).toEmbedding, ?_, ?_, hro, hco, ?_,
    hZS, hZcard, ?_, ?_, ?_⟩
  · intro i
    rw [← he i, hep, hp]
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    cases hej : e j with
    | inl a =>
      have hja : j = old a := e.injective (hej.trans (he a).symm)
      exact False.elim (hnew a (hja ▸ hj))
    | inr b => exact ⟨b,rfl⟩
  · intro i hi
    rw [← hX, ← map_union] at hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change p' (e j) ∈ S.powersetCard 2
    rw [hep]
    exact hs j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change p' (e j) ⊆ Z
    rw [hep]
    exact hY j hj
  · intro f
    rw [support_fiber_card_map (f := e.toEmbedding) hep]
    exact hm f
  · intro v
    rw [labeledPairDegree_map_preserving_support (f := e.toEmbedding) hep]
    exact hdeg v

end ExistenceOfSteinerSystems
