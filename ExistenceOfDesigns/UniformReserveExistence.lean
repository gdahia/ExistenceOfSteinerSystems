/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformReserveAsymptotics
public import ExistenceOfDesigns.UniformReserveMatching
public import ExistenceOfDesigns.UniformProofObligations

/-! # Sparse uniform reserves completing every sufficiently sparse leftover -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

theorem eventually_exists_reserve_covering_all_sparse_leftovers
    (r k m : ℕ) (hr : 0 < r) (hrk : r < k) (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∃ R : Finset (Finset (Fin n)), R ⊆ univ.powersetCard r ∧
        HasCodegreeBound r R (2 * (((n - (r - 1) : ℕ) : ℝ) / m)) ∧
        ∀ L : Finset (Finset (Fin n)), L ⊆ univ.powersetCard r →
          Disjoint L R → HasCodegreeBound r L (η * n) →
          ∃ Q B, L ⊆ Q ∧ Q ⊆ L ∪ R ∧ IsDecomposition r k Q B := by
  let p : ℝ := (1 / (m : ℝ)) ^ (k.choose r - 1)
  have hp : 0 < p := by
    apply pow_pos
    exact div_pos zero_lt_one (by exact_mod_cast hm)
  obtain ⟨η, hη, htol⟩ := exists_reserve_covering_tolerance r k hrk p hp
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_exists_cliqueReserve r k m hr hrk hm, htol]
    with n hn htoln
  obtain ⟨R, hR, hRdeg, hcounts⟩ := hn
  refine ⟨R, hR, hRdeg, ?_⟩
  intro L hL hLR hdeg
  let d : ℕ := ⌊η * n⌋₊
  have hd : (d : ℝ) ≤ η * n := Nat.floor_le (mul_nonneg hη.le (Nat.cast_nonneg n))
  have hdeg' : ∀ s : Finset (Fin n), s.card = r - 1 → subsetDegree L s ≤ d :=
    fun s hs => Nat.le_floor (hdeg s hs)
  apply exists_cliquePacking_covering_sparse_leftover univ r k d hr hrk
    L R hL hR hLR hdeg'
  intro e he
  have hlt := (htoln d hd).trans_le (hcounts e (hL he))
  simpa only [card_univ, Fintype.card_fin] using (show
    (2 * k.choose r - 3) * (2 ^ r * d * n ^ (k - r - 1)) <
      (cliqueReserveChoices univ r k R e).card by exact_mod_cast hlt)

/-- A fixed sparse reserve completes all leftovers below a sufficiently
small codegree threshold, uniformly over all sufficiently large orders. -/
theorem has_sparse_reserves (r k : ℕ) (hr : 2 ≤ r) (hrk : r < k) :
    HasSparseReserves r k := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hmpos : (0 : ℝ) < m := (div_pos (by norm_num) hδ).trans hm
  have hmnat : 0 < m := by exact_mod_cast hmpos
  have hdensity : (2 : ℝ) / m ≤ δ := by
    apply (div_le_iff₀ hmpos).mpr
    have h := (div_lt_iff₀ hδ).mp hm
    nlinarith
  obtain ⟨η, hη, hreserve⟩ :=
    eventually_exists_reserve_covering_all_sparse_leftovers r k m (by omega) hrk hmnat
  refine ⟨η, hη, ?_⟩
  filter_upwards [hreserve] with n hn
  obtain ⟨R, hR, hdeg, hfinish⟩ := hn
  refine ⟨R, hR, ?_, hfinish⟩
  apply hdeg.mono_bound
  have hnsub : ((n - (r - 1) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.sub_le n (r - 1)
  calc
    _ = (2 / (m : ℝ)) * ((n - (r - 1) : ℕ) : ℝ) := by ring
    _ ≤ (2 / (m : ℝ)) * n := mul_le_mul_of_nonneg_left hnsub (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg n)

end ExistenceOfDesigns.Uniform
