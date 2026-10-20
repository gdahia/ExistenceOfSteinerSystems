/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerMultiplicityGlobal

/-! # A common modulus for every uniform design divisibility condition -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- A product, rather than the least common multiple, simplifies restriction
from a design to a link while keeping a constant depending only on `r,k`. -/
def multiplicityPacketSize (r k : ℕ) : ℕ :=
  ∏ j ∈ range r, (k - j).choose (r - j)

lemma modulus_dvd_multiplicityPacketSize (r k j : ℕ) (hj : j < r) :
    (k - j).choose (r - j) ∣ multiplicityPacketSize r k := by
  exact dvd_prod_of_mem (fun i => (k - i).choose (r - i)) (mem_range.mpr hj)

lemma multiplicityPacketSize_pos (r k : ℕ) (hrk : r ≤ k) :
    0 < multiplicityPacketSize r k := by
  apply prod_pos
  intro i hi
  exact Nat.choose_pos (Nat.sub_le_sub_right hrk i)

end ExistenceOfDesigns.Uniform
