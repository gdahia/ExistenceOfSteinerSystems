/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Switch.Cancellation.Decompositions
import ExistenceOfSteinerSystems.Switch.Cancellation.Roots
import Mathlib.Tactic.Lemma

/-!
# Blocks of the cancellation switch against the two roots

The two roots of the switch share exactly two vertices. A block of either decomposition
contains a shared vertex only when it contains both of them, and the only such blocks are
the roots themselves.

## Main definitions

* `sharedVertex0`, `sharedVertex1`: the two vertices shared by the roots of the switch.

## Main statements

* `eq_Qplus_of_mem_both_shared_of_mem_Dplus`: the only block of the first decomposition containing
  both shared vertices is the positive root.
* `eq_Qminus_of_mem_both_shared_of_mem_Dminus`: the only block of the second decomposition
  containing both shared vertices is the negative root.
-/

public section

namespace SimpleGraph.CancellationSwitch

open SplittingSwitch

variable {q : ℕ}

/-- The first vertex shared by the two roots of the switch. -/
@[expose]
def sharedVertex0 (q : ℕ) (hq : 2 ≤ q) : Vertex q := left q (⟨0, by grind⟩, 0)

/-- The second vertex shared by the two roots of the switch. -/
@[expose]
def sharedVertex1 (q : ℕ) (hq : 2 ≤ q) : Vertex q := left q (⟨1, by grind⟩, 0)

/-- A vertex of the first copy lies in an affine block of that copy exactly when it is the
block's value at that coordinate. -/
private lemma mem_left_map_Q₀ (q : ℕ) (a d : ZMod (p q)) (i : Fin q) (v : ZMod (p q)) :
    left q (i, v) ∈ (Q₀ q a d).map (left q) ↔ v = a + d * coordinate q i := by
  constructor
  · intro h
    rw [Finset.mem_map] at h
    obtain ⟨w, hw, hwleft⟩ := h
    obtain ⟨j, y⟩ := w
    simp only [mem_Q₀] at hw
    have hij : (j, y) = (i, v) := (left q).injective hwleft
    grind
  · intro h
    refine Finset.mem_map.mpr ⟨(i, a + d * coordinate q i), ?_, ?_⟩
    · simp [mem_Q₀]
    · simp [h]

/-- A vertex of the first copy lies in a quadratic block of that copy exactly when it is the
block's value at that coordinate. -/
private lemma mem_left_map_Q₁ (q : ℕ) (a d : ZMod (p q)) (i : Fin q) (v : ZMod (p q)) :
    left q (i, v) ∈ (Q₁ q a d).map (left q) ↔
      v = coordinate q i ^ 2 + a + d * coordinate q i := by
  constructor
  · intro h
    rw [Finset.mem_map] at h
    obtain ⟨w, hw, hwleft⟩ := h
    obtain ⟨j, y⟩ := w
    simp only [mem_Q₁] at hw
    have hij : (j, y) = (i, v) := (left q).injective hwleft
    grind
  · intro h
    refine Finset.mem_map.mpr ⟨(i, coordinate q i ^ 2 + a + d * coordinate q i), ?_, ?_⟩
    · simp [mem_Q₁]
    · simp [h]

/-- A vertex of the first copy lies in an affine block of the second copy only when the
block vanishes at that coordinate. -/
private lemma mem_left_map_right_Q₀ (q : ℕ) (a d : ZMod (p q)) (i : Fin q) (v : ZMod (p q)) :
    left q (i, v) ∈ (Q₀ q a d).map (right q) ↔
      a + d * coordinate q i = 0 ∧ coordinate q i ^ 2 - coordinate q i = v := by
  constructor
  · intro h
    rw [Finset.mem_map] at h
    obtain ⟨w, hw, hwleft⟩ := h
    obtain ⟨j, y⟩ := w
    simp only [mem_Q₀] at hw
    obtain ⟨hy, hji, hval⟩ := (right_eq_left_iff q j i y v).mp hwleft
    grind
  · rintro ⟨hzero, hval⟩
    refine Finset.mem_map.mpr ⟨(i, a + d * coordinate q i), ?_, ?_⟩
    · simp [mem_Q₀]
    · rw [right_eq_left_iff q i i (a + d * coordinate q i) v]
      exact ⟨hzero, rfl, hval⟩

/-- A vertex of the first copy lies in a quadratic block of the second copy only when the
block vanishes at that coordinate. -/
private lemma mem_left_map_right_Q₁ (q : ℕ) (a d : ZMod (p q)) (i : Fin q) (v : ZMod (p q)) :
    left q (i, v) ∈ (Q₁ q a d).map (right q) ↔
      coordinate q i ^ 2 + a + d * coordinate q i = 0 ∧
        coordinate q i ^ 2 - coordinate q i = v := by
  constructor
  · intro h
    rw [Finset.mem_map] at h
    obtain ⟨w, hw, hwleft⟩ := h
    obtain ⟨j, y⟩ := w
    simp only [mem_Q₁] at hw
    obtain ⟨hy, hji, hval⟩ := (right_eq_left_iff q j i y v).mp hwleft
    grind
  · rintro ⟨hzero, hval⟩
    refine Finset.mem_map.mpr ⟨(i, coordinate q i ^ 2 + a + d * coordinate q i), ?_, ?_⟩
    · simp [mem_Q₁]
    · rw [right_eq_left_iff q i i (coordinate q i ^ 2 + a + d * coordinate q i) v]
      exact ⟨hzero, rfl, hval⟩

/-- The first shared vertex lies in an affine block of the first copy exactly when the
constant coefficient vanishes. -/
private lemma mem_sharedVertex0_map_Q₀_left (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex0 q hq ∈ (Q₀ q a d).map (left q) ↔ a = 0 := by
  rw [sharedVertex0, mem_left_map_Q₀]
  simp [coordinate, eq_comm]

/-- The second shared vertex lies in an affine block of the first copy exactly when the
two coefficients cancel at one. -/
private lemma mem_sharedVertex1_map_Q₀_left (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex1 q hq ∈ (Q₀ q a d).map (left q) ↔ a + d = 0 := by
  rw [sharedVertex1, mem_left_map_Q₀]
  simp [coordinate, eq_comm]

/-- The first shared vertex lies in an affine block of the second copy exactly when the
constant coefficient vanishes. -/
private lemma mem_sharedVertex0_map_Q₀_right (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex0 q hq ∈ (Q₀ q a d).map (right q) ↔ a = 0 := by
  rw [sharedVertex0, mem_left_map_right_Q₀]
  simp [coordinate, eq_comm]

/-- The second shared vertex lies in an affine block of the second copy exactly when the
two coefficients cancel at one. -/
private lemma mem_sharedVertex1_map_Q₀_right (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex1 q hq ∈ (Q₀ q a d).map (right q) ↔ a + d = 0 := by
  rw [sharedVertex1, mem_left_map_right_Q₀]
  simp [coordinate]

/-- The first shared vertex lies in a quadratic block of the first copy exactly when the
constant coefficient vanishes. -/
private lemma mem_sharedVertex0_map_Q₁_left (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex0 q hq ∈ (Q₁ q a d).map (left q) ↔ a = 0 := by
  rw [sharedVertex0, mem_left_map_Q₁]
  simp [coordinate, eq_comm]

/-- The second shared vertex lies in a quadratic block of the first copy exactly when the
quadratic vanishes at one. -/
private lemma mem_sharedVertex1_map_Q₁_left (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex1 q hq ∈ (Q₁ q a d).map (left q) ↔ 1 + a + d = 0 := by
  rw [sharedVertex1, mem_left_map_Q₁]
  simp [coordinate, eq_comm]

/-- The first shared vertex lies in a quadratic block of the second copy exactly when the
constant coefficient vanishes. -/
private lemma mem_sharedVertex0_map_Q₁_right (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex0 q hq ∈ (Q₁ q a d).map (right q) ↔ a = 0 := by
  rw [sharedVertex0, mem_left_map_right_Q₁]
  simp [coordinate, eq_comm]

/-- The second shared vertex lies in a quadratic block of the second copy exactly when the
quadratic vanishes at one. -/
private lemma mem_sharedVertex1_map_Q₁_right (q : ℕ) (hq : 2 ≤ q) (a d : ZMod (p q)) :
    sharedVertex1 q hq ∈ (Q₁ q a d).map (right q) ↔ 1 + a + d = 0 := by
  rw [sharedVertex1, mem_left_map_right_Q₁]
  simp [coordinate, eq_comm]

/-- The only block of the first decomposition containing both shared vertices is the
positive root. -/
lemma eq_Qplus_of_mem_both_shared_of_mem_Dplus (q : ℕ) (hq : 2 ≤ q) {b : Finset (Vertex q)}
    (hb : b ∈ Dplus q) (h0 : sharedVertex0 q hq ∈ b) (h1 : sharedVertex1 q hq ∈ b) :
    b = Qplus q := by
  simp only [Dplus] at hb
  rcases hb with hb | hb
  · obtain ⟨x, hx, hmap⟩ := (Set.mem_image (Finset.map (left q)) _ b).mp hb
    obtain ⟨a, d, hxd⟩ := Set.mem_ofPred_eq ▸ hx
    subst hxd
    have ha : a = 0 := (mem_sharedVertex0_map_Q₀_left q hq a d).mp (hmap ▸ h0)
    have had : a + d = 0 := (mem_sharedVertex1_map_Q₀_left q hq a d).mp (hmap ▸ h1)
    have hd : d = 0 := by grind
    rw [← hmap]
    simp [ha, hd, Qplus]
  · obtain ⟨hb, hne'⟩ := (Set.mem_sdiff b).mp hb
    obtain ⟨x, hx, hmap⟩ := (Set.mem_image (Finset.map (right q)) _ b).mp hb
    obtain ⟨a, d, hxd⟩ := Set.mem_ofPred_eq ▸ hx
    subst hxd
    have ha : a = 0 := (mem_sharedVertex0_map_Q₀_right q hq a d).mp (hmap ▸ h0)
    have had : a + d = 0 := (mem_sharedVertex1_map_Q₀_right q hq a d).mp (hmap ▸ h1)
    have hd : d = 0 := by grind
    exact (hne' (by rw [← hmap]; simp [ha, hd])).elim

/-- The only block of the second decomposition containing both shared vertices is the
negative root. -/
lemma eq_Qminus_of_mem_both_shared_of_mem_Dminus (q : ℕ) (hq : 2 ≤ q) {b : Finset (Vertex q)}
    (hb : b ∈ Dminus q) (h0 : sharedVertex0 q hq ∈ b) (h1 : sharedVertex1 q hq ∈ b) :
    b = Qminus q := by
  simp only [Dminus] at hb
  rcases hb with hb | hb
  · obtain ⟨hb, hne'⟩ := (Set.mem_sdiff b).mp hb
    obtain ⟨x, hx, hmap⟩ := (Set.mem_image (Finset.map (left q)) _ b).mp hb
    obtain ⟨a, d, hxd⟩ := Set.mem_ofPred_eq ▸ hx
    subst hxd
    have ha : a = 0 := (mem_sharedVertex0_map_Q₁_left q hq a d).mp (hmap ▸ h0)
    have had : 1 + a + d = 0 := (mem_sharedVertex1_map_Q₁_left q hq a d).mp (hmap ▸ h1)
    have hd : d = -1 := by grind
    exact (hne' (by rw [← hmap]; simp [ha, hd, map_zero_right_eq_map_C_left, C])).elim
  · obtain ⟨x, hx, hmap⟩ := (Set.mem_image (Finset.map (right q)) _ b).mp hb
    obtain ⟨a, d, hxd⟩ := Set.mem_ofPred_eq ▸ hx
    subst hxd
    have ha : a = 0 := (mem_sharedVertex0_map_Q₁_right q hq a d).mp (hmap ▸ h0)
    have had : 1 + a + d = 0 := (mem_sharedVertex1_map_Q₁_right q hq a d).mp (hmap ▸ h1)
    have hd : d = -1 := by grind
    rw [← hmap]
    simp [ha, hd, Qminus, C]

end SimpleGraph.CancellationSwitch
