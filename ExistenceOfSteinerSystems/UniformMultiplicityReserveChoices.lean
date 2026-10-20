/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformCliqueReserve
public import ExistenceOfSteinerSystems.UniformSparsity

/-! # Reserve completions avoiding forbidden blocks -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma cliqueReserveChoices_root_not_mem {V : Finset α} {r k : ℕ}
    {R : Finset (Finset α)} {e : Finset α} {S : Finset (Finset α)}
    (hS : S ∈ cliqueReserveChoices V r k R e) : e ∉ S := by
  obtain ⟨Q, _, _, _, rfl⟩ := mem_cliqueReserveChoices.mp hS
  exact notMem_erase _ _

/-- Forbidding an underlying block discards its corresponding completion. -/
def avoidingReserveChoices (V : Finset α) (r k : ℕ)
    (R Z : Finset (Finset α)) (e : Finset α) : Finset (Finset (Finset α)) :=
  (cliqueReserveChoices V r k R e).filter
    (fun S => insert e S ∉ Z.image (fun b => b.powersetCard r))

lemma avoidingReserveChoices_subset (V : Finset α) (r k : ℕ)
    (R Z : Finset (Finset α)) (e : Finset α) :
    avoidingReserveChoices V r k R Z e ⊆ cliqueReserveChoices V r k R e := filter_subset _ _

lemma avoidingReserveChoices_card_loss (V : Finset α) (r k : ℕ)
    (R Z : Finset (Finset α)) (e : Finset α) :
    (cliqueReserveChoices V r k R e).card ≤
      (avoidingReserveChoices V r k R Z e).card + subsetDegree Z e := by
  classical
  let bad := (cliqueReserveChoices V r k R e).filter
    (fun S => insert e S ∈ Z.image (fun b => b.powersetCard r))
  have hbad : bad ⊆ (Z.filter (e ⊆ ·)).image (fun b => (b.powersetCard r).erase e) := by
    intro S hS
    obtain ⟨hS, hbadS⟩ := mem_filter.mp hS
    obtain ⟨b, hb, hbS⟩ := mem_image.mp hbadS
    have heb : e ⊆ b := (mem_powersetCard.mp (hbS.symm ▸ mem_insert_self e S)).1
    refine mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, heb⟩, ?_⟩
    rw [hbS, erase_insert (cliqueReserveChoices_root_not_mem hS)]
  have hc : bad.card ≤ subsetDegree Z e := (card_le_card hbad).trans card_image_le
  have hsum : (cliqueReserveChoices V r k R e).card =
      (avoidingReserveChoices V r k R Z e).card + bad.card := by
    simpa only [avoidingReserveChoices, bad, not_not] using
      (card_filter_add_card_filter_not (s := cliqueReserveChoices V r k R e)
        (fun S => insert e S ∉ Z.image (fun b => b.powersetCard r))).symm
  omega

lemma avoidingReserveChoices_degree_le (V : Finset α) (r k : ℕ)
    (R Z : Finset (Finset α)) (e f : Finset α) :
    Pseudorandom.degree (avoidingReserveChoices V r k R Z e) f ≤
      Pseudorandom.degree (cliqueReserveChoices V r k R e) f := by
  exact card_le_card (filter_subset_filter _ (avoidingReserveChoices_subset V r k R Z e))

end SteinerSystems.Uniform
