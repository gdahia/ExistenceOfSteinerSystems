/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformDesignAssembly
public import ExistenceOfSteinerSystems.UniformRefinedAbsorber

/-! # Exact completion using a refined absorber and a simple reserve -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Once the reserve covers every remaining multiplicity, its unused simple
subset is divisible and can be absorbed. Avoiding the absorber's fixed family
ensures that all blocks in the final design are distinct. -/
theorem IsRefinedAbsorber.complete_multiplicity {r k ℓ C : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) (hℓ : 1 ≤ ℓ)
    {A R Z : Finset (Finset α)} (habs : IsRefinedAbsorber r k C A R Z)
    (hA : A ⊆ univ.powersetCard r) (hR : R ⊆ univ.powersetCard r)
    (hcomplete : IsMultiplicityDivisible r k (univ : Finset α) (fun _ => ℓ))
    (U P Q : Finset (Finset α)) (hU : U ⊆ R)
    (hP : P ⊆ univ.powersetCard k) (hQ : Q ⊆ univ.powersetCard k)
    (hPZ : Disjoint P Z) (hQZ : Disjoint Q Z) (hPQ : Disjoint P Q)
    (husageP : ∀ e ∈ univ.powersetCard r,
      subsetDegree P e ≤ ℓ - if e ∈ A ∪ R then 1 else 0)
    (husageQ : ∀ e ∈ univ.powersetCard r,
      subsetDegree Q e = (ℓ - if e ∈ A ∪ R then 1 else 0) - subsetDegree P e +
        if e ∈ U then 1 else 0) :
    ∃ H : Hypergraph α, H.vertexSet = Set.univ ∧ H.IsDesign r k ℓ := by
  obtain ⟨BA, hBA⟩ := habs.toAbsorber.exists_decomposition
  have hleft := reserve_completion_leftover_divisible hℓ univ A R U P Q hA hR
    habs.disjoint hU hP hQ hcomplete (hBA.isDivisible hr hrk) husageP husageQ
  obtain ⟨B, hBZ, hB⟩ := habs.absorb (R \ U) sdiff_subset hleft
  have hdec := reserve_completion_exact hr hrk hℓ A R U P Q B habs.disjoint hU hP hQ hB
    hPQ (hPZ.mono_right hBZ) (hQZ.mono_right hBZ) husageP husageQ
  exact ⟨blockHypergraph (P ∪ Q ∪ B), rfl, hdec.isDesign⟩

end SteinerSystems.Uniform
