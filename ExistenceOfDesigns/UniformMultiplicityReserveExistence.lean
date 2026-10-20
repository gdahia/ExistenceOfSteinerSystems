/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformMultiplicityReserveMatching
public import ExistenceOfDesigns.UniformMultiplicityReserveNumerics
public import ExistenceOfDesigns.UniformReserveAsymptotics
public import ExistenceOfDesigns.UniformMultiplicityReserveInterface

/-! # Sparse reserves completing bounded multiplicities without repeated blocks -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

theorem eventually_exists_multiplicity_reserve
    (r k m ℓ C : ℕ) (hr : 2 ≤ r) (hrk : r < k) (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∃ R : Finset (Finset (Fin n)), R ⊆ univ.powersetCard r ∧
        HasCodegreeBound r R (2 * (((n - (r - 1) : ℕ) : ℝ) / m)) ∧
        ∀ l : Finset (Fin n) → ℕ,
          (∀ e ∈ univ.powersetCard r, l e ≤ ℓ) →
          (∀ s, s.card = r - 1 → (multiplicityDegree r univ l s : ℝ) ≤ η * n) →
        ∀ Z : Finset (Finset (Fin n)), (∀ e, e.card = r → subsetDegree Z e ≤ C) →
          ∃ U B : Finset (Finset (Fin n)), U ⊆ R ∧ B ⊆ univ.powersetCard k ∧ Disjoint B Z ∧
            ∀ e ∈ univ.powersetCard r, subsetDegree B e = l e + if e ∈ U then 1 else 0 := by
  let p : ℝ := (1 / (m : ℝ)) ^ (k.choose r - 1)
  have hp : 0 < p := pow_pos (div_pos zero_lt_one (by exact_mod_cast hm)) _
  obtain ⟨η, hη, htol⟩ := exists_multiplicity_reserve_covering_tolerance r k ℓ C hrk p hp
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_exists_cliqueReserve r k m (by omega) hrk hm, htol]
    with n hn htoln
  obtain ⟨R, hR, hRdeg, hcounts⟩ := hn
  refine ⟨R, hR, hRdeg, ?_⟩
  intro l hl hdeg Z hZ
  let d : ℕ := ⌊η * n⌋₊
  have hd : (d : ℝ) ≤ η * n := Nat.floor_le (mul_nonneg hη.le (Nat.cast_nonneg n))
  have hdeg' : ∀ s, s.card = r - 1 → multiplicityDegree r univ l s ≤ d :=
    fun s hs => Nat.le_floor (hdeg s hs)
  apply exists_multiplicity_reserve_completion_of_budget univ r k ℓ C d hr hrk R Z hR
    (fun e he => hZ e (mem_powersetCard.mp he).2) l hl hdeg'
  intro e he
  have hh := (htoln d hd).trans_le (hcounts e he)
  simpa only [card_univ, Fintype.card_fin] using (show
    (2 * k.choose r - 3) * (ℓ * (2 ^ r * d * n ^ (k - r - 1))) + C <
      (cliqueReserveChoices univ r k R e).card by exact_mod_cast hh)

/-- Reserve resources are simple, even when demand roots have multiplicity and
may themselves belong to the reserve. Every selected block is distinct and
avoids the prescribed bounded-incidence family. -/
theorem has_multiplicity_sparse_reserves (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k)
    (ℓ C : ℕ) : HasMultiplicitySparseReserves r k ℓ C := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hmpos : (0 : ℝ) < m := (div_pos (by norm_num) hδ).trans hm
  have hmnat : 0 < m := by exact_mod_cast hmpos
  have hdensity : (2 : ℝ) / m ≤ δ := by
    apply (div_le_iff₀ hmpos).mpr
    have hh := (div_lt_iff₀ hδ).mp hm
    nlinarith
  obtain ⟨η, hη, hreserve⟩ := eventually_exists_multiplicity_reserve r k m ℓ C hr hrk hmnat
  refine ⟨η, hη, ?_⟩
  filter_upwards [hreserve] with n hn
  obtain ⟨R, hR, hdeg, hfinish⟩ := hn
  refine ⟨R, hR, ?_, hfinish⟩
  apply hdeg.mono_bound
  have hnsub : ((n - (r - 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (r - 1)
  calc
    _ = (2 / (m : ℝ)) * ((n - (r - 1) : ℕ) : ℝ) := by ring
    _ ≤ (2 / (m : ℝ)) * n := mul_le_mul_of_nonneg_left hnsub (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg n)

end ExistenceOfDesigns.Uniform
