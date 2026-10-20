/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerPlacementBothRanks

/-! # Placement for component families with different label types -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α η : Type*} [DecidableEq α] [DecidableEq η]
variable {κ : Finset α → Type*} [∀ S, DecidableEq (κ S)]

def dependentFamilyEmbedding (S : Finset α) : κ S ↪ Sigma κ where
  toFun q := ⟨S, q⟩
  inj' := by intro a b hab; exact eq_of_heq (Sigma.mk.inj_iff.mp hab).2

lemma dependentFamily_filter_card (S : Finset α) (H : Finset (κ S))
    (f : (Sigma κ) → Prop) [DecidablePred f] :
    ((H.map (dependentFamilyEmbedding S)).filter f).card =
      (H.filter (fun q => f ⟨S, q⟩)).card := by
  rw [filter_map, card_map]
  rfl

/-- Dependent local label types are combined by tagging each family member
with its center. Tagging preserves every incidence count. -/
noncomputable def dependentPoolPlacementSystem (r i k C D DL : ℕ)
    (V Y Z : Finset α) (I : Finset (Finset α))
    (H : ∀ S, Finset (κ S)) (t : ∀ S, κ S → Finset α)
    (X : Finset η) (p : η → Finset α)
    (hir : i < r) (hrk : r ≤ k) (hYZ : Y ⊆ Z) (hZV : Z ⊆ V)
    (hI : I ⊆ V.powersetCard i) (hIZ : ∀ S ∈ I, Disjoint S Z)
    (htZ : ∀ S ∈ I, ∀ q ∈ H S, t S q ⊆ Z)
    (htcard : ∀ S ∈ I, ∀ q ∈ H S, (t S q).card = k - i)
    (hflat : ∀ S ∈ I, ∀ q ∈ H S, (t S q ∩ Y).card ≤ r - i)
    (hinput : ∀ S ∈ I, ∀ q ∈ H S, (t S q ∩ Y).card = r - i →
      ∃ e ∈ X, p e = S ∪ (t S q ∩ Y))
    (hpV : ∀ e ∈ X, p e ⊆ V) (hpcard : ∀ e ∈ X, (p e).card = r)
    (hpD : ∀ U, U.card = r - 1 → (X.filter (fun e => U ⊆ p e)).card ≤ D)
    (hlower : ∀ S ∈ I, ∀ U, U.card = r - i - 1 →
      ((H S).filter (fun q => U ⊆ t S q)).card ≤ DL)
    (hupper : ∀ S ∈ I, ∀ U, U.card = r - i →
      ((H S).filter (fun q => U ⊆ t S q)).card ≤ C) :
    PoolPlacementSystem α (Sigma κ) η r i k C D DL := by
  classical
  refine ⟨V, Y, Z, I, fun S => (H S).map (dependentFamilyEmbedding S),
    fun _ q => t q.1 q.2, X, p, hir, hrk, hYZ, hZV, hI, hIZ,
    ?_, ?_, ?_, ?_, hpV, hpcard, hpD, ?_, ?_⟩
  · intro S hS q hq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hq
    exact htZ S hS a ha
  · intro S hS q hq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hq
    exact htcard S hS a ha
  · intro S hS q hq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hq
    exact hflat S hS a ha
  · intro S hS q hq hc
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hq
    exact hinput S hS a ha hc
  · intro S hS U hU
    rw [dependentFamily_filter_card]
    exact hlower S hS U hU
  · intro S hS U hU
    rw [dependentFamily_filter_card]
    exact hupper S hS U hU

end ExistenceOfDesigns.Uniform
