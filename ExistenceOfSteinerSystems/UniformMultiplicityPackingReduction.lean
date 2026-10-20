/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformForbiddenCliqueInterface
public import ExistenceOfSteinerSystems.UniformMultiplicityPackingLayers
public import ExistenceOfSteinerSystems.UniformMultiplicityLayers

/-! # Robust packing of bounded edge multiplicities by distinct blocks -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset Filter

/-- Robust approximate decompositions of a locally small deletion from `ℓ` copies
of the complete `r`-graph. The blocks are distinct and avoid a prescribed family
with at most `C` blocks through any `r`-set. The deletion tolerance is chosen
before the desired leftover accuracy. -/
def HasRobustMultiplicityPackings (r k ℓ C : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ m : Finset (Fin n) → ℕ,
      (∀ e ∈ univ.powersetCard r, m e ≤ ℓ) →
      (∀ s, s.card = r - 1 →
        (multiplicityDegree r univ (fun e => ℓ - m e) s : ℝ) ≤ ε * n) →
    ∀ Z : Finset (Finset (Fin n)),
      (∀ e, e.card = r → subsetDegree Z e ≤ C) →
    ∃ B : Finset (Finset (Fin n)), B ⊆ univ.powersetCard k ∧ Disjoint B Z ∧
      (∀ e ∈ univ.powersetCard r, subsetDegree B e ≤ m e) ∧
      ∀ s, s.card = r - 1 →
        (localPackingDeficit (univ.powersetCard r) m B s : ℝ) ≤ η * n

/-- Sequential layers reduce multiplicity packing to simple packing with bounded
forbidden-block incidence. Each earlier layer adds at most one forbidden block
through each `r`-set. -/
theorem HasForbiddenRobustCliquePackings.toMultiplicity {r k ℓ C : ℕ}
    (hpack : HasForbiddenRobustCliquePackings r k (C + ℓ))
    (hr : 0 < r) (hrk : r ≤ k) (hℓ : 0 < ℓ) :
    HasRobustMultiplicityPackings r k ℓ C := by
  classical
  obtain ⟨ε, hε, hpack⟩ := hpack
  refine ⟨ε, hε, ?_⟩
  intro η hη
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hηℓ : 0 < η / (ℓ : ℝ) := div_pos hη hℓR
  filter_upwards [hpack (η / ℓ) hηℓ] with n hn
  intro m hm hmissing Z hZ
  let E : Finset (Finset (Fin n)) := univ.powersetCard r
  let I : Finset (Fin ℓ) := univ
  let F : Fin ℓ → Finset (Finset (Fin n)) := multiplicityThresholdLayer r univ m
  let δ : Fin ℓ → ℝ := fun _ => η / (ℓ : ℝ) * n
  have hI : I.card = ℓ := by simp [I]
  have horacle : ∀ i ∈ I, ∀ Z' : Finset (Finset (Fin n)),
      (∀ e, e.card = r → subsetDegree Z' e ≤ C + I.card) →
      ∃ P B, P ⊆ E \ F i ∧ IsDecomposition r k P B ∧ Disjoint B Z' ∧
        HasCodegreeBound r ((E \ F i) \ P) (δ i) := by
    intro i _ Z' hZ'
    apply hn (F i) (multiplicityThresholdLayer_subset r univ m i)
      (hasCodegreeBound_multiplicityThresholdLayer r univ m hmissing i) Z'
    simpa only [hI] using hZ'
  obtain ⟨P, B, hPB, hdis⟩ :=
    exists_disjoint_layer_packings r k C hr hrk I E Z F δ hZ horacle
  have hsub := fun i hi => (hPB i hi).1
  have hdec := fun i hi => (hPB i hi).2.1
  have hprops := layered_packing_union_properties I E Z F P B
    (fun i hi => ⟨(hPB i hi).1, (hPB i hi).2.1, (hPB i hi).2.2.1⟩)
  have hcap : ∀ e ∈ E, layerCapacity I F e = m e := by
    intro e he
    exact card_allowed_multiplicityThresholdLayers r univ m he (hm e he)
  refine ⟨I.biUnion B, ?_, hprops.2, ?_, ?_⟩
  · intro b hb
    exact mem_powersetCard.mpr ⟨subset_univ _, hprops.1 b hb⟩
  · intro e he
    rw [← hcap e he]
    exact layered_packing_usage_le_capacity hr hrk I E F P B hsub hdec hdis e
      (mem_powersetCard.mp he).2
  · intro s hs
    have hE : Pseudorandom.IsUniform E r := fun e he => (mem_powersetCard.mp he).2
    have hbound := layered_packing_local_deficit_le hr hrk I E F P B δ hE hsub hdec hdis
      (fun i hi => (hPB i hi).2.2.2) s hs
    have heq : localPackingDeficit E (layerCapacity I F) (I.biUnion B) s =
        localPackingDeficit E m (I.biUnion B) s := by
      unfold localPackingDeficit
      apply sum_congr rfl
      intro e he
      rw [hcap e (mem_filter.mp he).1]
    rw [heq] at hbound
    have hsum : (∑ i ∈ I, δ i) = η * n := by
      simp only [δ, sum_const, nsmul_eq_mul, hI]
      field_simp
    exact hbound.trans_eq hsum

end SteinerSystems.Uniform
