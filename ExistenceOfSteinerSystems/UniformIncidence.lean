/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SignedCliqueAlgebra
public import ExistenceOfSteinerSystems.UniformDecomposition

/-! # Integer incidence for uniform clique decompositions -/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The integer clique-incidence map, with zero coordinates off the `r`-sets. -/
def integralCliqueIncidence (r k : ℕ) : (Finset α → ℤ) →ₗ[ℤ] (Finset α → ℤ) where
  toFun w e := ∑ b ∈ univ.powersetCard k, if e ∈ b.powersetCard r then w b else 0
  map_add' w z := by
    ext e
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    split_ifs <;> simp
  map_smul' c w := by
    ext e
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl
    intro b hb
    split_ifs <;> simp

lemma integralCliqueIncidence_single (r k : ℕ) {b : Finset α} (hb : b.card = k) :
    integralCliqueIncidence r k (Pi.single b 1) = ∑ e ∈ b.powersetCard r, Pi.single e 1 := by
  ext e
  change (∑ c ∈ univ.powersetCard k,
    if e ∈ c.powersetCard r then Pi.single b 1 c else 0) = _
  rw [sum_eq_single b]
  · simp [Pi.single_apply]
  · intro c hc hcb
    simp [hcb]
  · intro h
    exact False.elim (h (mem_powersetCard.mpr ⟨subset_univ _, hb⟩))

end SteinerSystems.Uniform
