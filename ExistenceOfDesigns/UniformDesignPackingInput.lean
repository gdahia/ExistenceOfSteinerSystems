/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformMultiplicityPacking

/-! # Reserving one copy of each absorber and reserve edge -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- Available multiplicity after reserving one copy of every edge in `F`. -/
def reservedMultiplicity (ℓ : ℕ) (F : Finset (Finset α)) (e : Finset α) : ℕ :=
  ℓ - if e ∈ F then 1 else 0

lemma reservedMultiplicity_le (ℓ : ℕ) (F : Finset (Finset α)) (e : Finset α) :
    reservedMultiplicity ℓ F e ≤ ℓ := Nat.sub_le _ _

/-- Reserving a simple edge set deletes exactly its ordinary subset degrees. -/
lemma multiplicityDegree_reserved_defect {r ℓ : ℕ} (hℓ : 0 < ℓ)
    {V : Finset α} {F : Finset (Finset α)} (hF : F ⊆ V.powersetCard r) (s : Finset α) :
    multiplicityDegree r V (fun e => ℓ - reservedMultiplicity ℓ F e) s = subsetDegree F s := by
  unfold multiplicityDegree
  have hvalue (e : Finset α) : ℓ - reservedMultiplicity ℓ F e = if e ∈ F then 1 else 0 := by
    unfold reservedMultiplicity
    split_ifs <;> omega
  simp_rw [hvalue]
  rw [sum_boole]
  unfold subsetDegree
  apply congrArg Finset.card
  ext e
  simp only [mem_filter]
  constructor
  · exact fun he => ⟨he.2, he.1.2⟩
  · exact fun he => ⟨⟨hF he.1, he.2⟩, he.1⟩

lemma reservedMultiplicity_defect_bound {r ℓ : ℕ} (hℓ : 0 < ℓ)
    {V : Finset α} {F : Finset (Finset α)} (hF : F ⊆ V.powersetCard r) {D : ℝ}
    (hD : HasCodegreeBound r F D) :
    ∀ s, s.card = r - 1 →
      (multiplicityDegree r V (fun e => ℓ - reservedMultiplicity ℓ F e) s : ℝ) ≤ D := by
  intro s hs
  rw [multiplicityDegree_reserved_defect hℓ hF s]
  exact hD s hs

end ExistenceOfDesigns.Uniform
