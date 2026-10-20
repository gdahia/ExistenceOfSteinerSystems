/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformMultiplicityReserveCopies
public import ExistenceOfSteinerSystems.UniformMultiplicityReserveSelection

/-! # Completing sparse bounded multiplicities with distinct reserve blocks -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

theorem exists_multiplicity_reserve_completion_of_budget
    (V : Finset α) (r k ℓ C d : ℕ) (hr : 2 ≤ r) (hrk : r < k)
    (R Z : Finset (Finset α)) (hR : R ⊆ V.powersetCard r)
    (hZ : ∀ e ∈ V.powersetCard r, subsetDegree Z e ≤ C)
    (l : Finset α → ℕ) (hl : ∀ e ∈ V.powersetCard r, l e ≤ ℓ)
    (hdeg : ∀ s, s.card = r - 1 → multiplicityDegree r V l s ≤ d)
    (hmany : ∀ e ∈ V.powersetCard r,
      (2 * k.choose r - 3) * (ℓ * (2 ^ r * d * V.card ^ (k - r - 1))) + C <
        (cliqueReserveChoices V r k R e).card) :
    ∃ U B : Finset (Finset α), U ⊆ R ∧ B ⊆ V.powersetCard k ∧ Disjoint B Z ∧
      ∀ e ∈ V.powersetCard r, subsetDegree B e = l e + if e ∈ U then 1 else 0 := by
  classical
  have hchoose : 3 ≤ k.choose r := by
    have hh := Nat.choose_le_choose r (Nat.succ_le_of_lt hrk)
    rw [Nat.choose_succ_self_right] at hh
    omega
  let E := V.powersetCard r
  let choices : ReserveDemandCopies E l → Finset (Finset (Finset α)) :=
    fun a => avoidingReserveChoices V r k R Z a.1.val
  have hmany' (a : ReserveDemandCopies E l) :
      (2 * k.choose r - 3) * (ℓ * (2 ^ r * d * V.card ^ (k - r - 1))) < (choices a).card := by
    have hcount := avoidingReserveChoices_card_loss V r k R Z a.1.val
    have hZ' := hZ a.1.val a.1.property
    have hmany' := hmany a.1.val a.1.property
    change _ < (avoidingReserveChoices V r k R Z a.1.val).card
    omega
  obtain ⟨f, hf, hdisj⟩ := exists_disjoint_representatives_of_degree_bound
    (k.choose r) (ℓ * (2 ^ r * d * V.card ^ (k - r - 1))) (by omega) choices
    (fun a S hS => (cliqueReserveChoices_size ((mem_filter.mp hS).1)).le)
    hmany' (sum_multiplicity_reserve_resource_degree_le V r k ℓ d (by omega) hrk R Z hR l hl hdeg)
  obtain ⟨U, B, hU, hB, hBZ, hcount⟩ :=
    reserve_selection_exact_usage V r k hchoose R Z (fun a : ReserveDemandCopies E l => a.1.val)
      f hf hdisj
  refine ⟨U, B, hU, hB, hBZ, ?_⟩
  intro e he
  rw [hcount e (mem_powersetCard.mp he).2, reserveDemandCopies_root_count E l e he]

end SteinerSystems.Uniform
