/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformBooster

/-! # Orthogonal boosters with a prescribed root -/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {β : Type*} [DecidableEq β]

/-- Attach a finite orthogonal booster to any prescribed root, leaving all
other old vertices independent. -/
theorem exists_rooted_orthogonal_booster (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (t : Finset β) (ht : t.card = k) :
    ∃ p : ℕ, p.Prime ∧
      ∃ A : Finset (Finset (β ⊕ (Fin k × ZMod p))),
        IsOrthogonalBooster r k (t.map Function.Embedding.inl) A ∧
          ∀ e ∈ A, ∃ v, Sum.inr v ∈ e := by
  classical
  obtain ⟨p, hp, s, A, hA⟩ := exists_orthogonal_booster r k hr hrk
  let f : s ≃ t := Finset.equivOfCardEq (hA.root_card.trans ht.symm)
  exact ⟨p, hp, _, hA.attach t f⟩

end ExistenceOfDesigns.Uniform
