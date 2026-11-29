/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# Affine blocks in a complete multipartite graph

An injective choice of field coordinates labels the parts. Translating all affine
functions by a fixed function gives a clique decomposition of the multipartite graph.
The splitting switch uses the zero function and the square function as translations.

## Main definitions

* `affineBlock`: one vertex in each part, given by a translated affine function.

## Main statements

* `isCliqueDecomposition_affineBlocks`: translated affine functions decompose the complete
  multipartite graph.
* `affineBlock_inter_zero`: the intersection with the zero block records the roots of the
  translated function.
-/

public section

namespace SimpleGraph

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [DecidableEq F]

/-- One vertex in each part, with its value given by a translated affine function. -/
@[expose] def affineBlock (x f : ι → F) (a d : F) : Finset (ι × F) :=
  Finset.univ.image (fun i ↦ (i, f i + a + d * x i))

@[simp] lemma mem_affineBlock (x f : ι → F) (a d : F) (i : ι) (y : F) :
    (i, y) ∈ affineBlock x f a d ↔ y = f i + a + d * x i := by
  simp [affineBlock, eq_comm]

lemma isNClique_affineBlock (x f : ι → F) (a d : F) :
    ((⊤ : SimpleGraph ι).comap Prod.fst).IsNClique (Fintype.card ι)
      (affineBlock x f a d) := by
  constructor
  · rintro ⟨i, y⟩ hi ⟨j, z⟩ hj hne
    simp only [Finset.mem_coe, mem_affineBlock] at hi hj
    simp only [comap_adj, top_adj]
    grind
  · rw [affineBlock, Finset.card_image_of_injective, Finset.card_univ]
    intro i j h
    exact congrArg Prod.fst h

omit [DecidableEq F] in
/-- Values at two distinct coordinates determine the two affine coefficients. -/
private lemma eq_and_eq_of_affine_eq {u v a d b e : F} (huv : u ≠ v)
    (hu : a + d * u = b + e * u) (hv : a + d * v = b + e * v) :
    a = b ∧ d = e := by
  have hd : d = e := by
    apply (mul_right_injective₀ (sub_ne_zero.mpr huv))
    linear_combination hu - hv
  exact ⟨by simpa [hd] using hu, hd⟩

omit [DecidableEq F] in
/-- Interpolation at two distinct coordinates gives an affine function. -/
private lemma exists_affine_eq (u v y z : F) (huv : u ≠ v) :
    ∃ a d : F, a + d * u = y ∧ a + d * v = z := by
  refine ⟨y - (z - y) / (v - u) * u, (z - y) / (v - u), ?_, ?_⟩
  · ring
  · field_simp [sub_ne_zero.mpr huv.symm]
    ring

/-- Translated affine functions decompose the complete multipartite graph. -/
lemma isCliqueDecomposition_affineBlocks {x : ι → F} (hx : Function.Injective x)
    (f : ι → F) :
    ((⊤ : SimpleGraph ι).comap Prod.fst).IsCliqueDecomposition (Fintype.card ι)
      {s | ∃ a d, affineBlock x f a d = s} := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨a, d, rfl⟩
    exact isNClique_affineBlock x f a d
  · rintro ⟨i, y⟩ ⟨j, z⟩ hij
    have hixj : x i ≠ x j := hx.ne hij
    obtain ⟨a, d, ha, hd⟩ := exists_affine_eq (x i) (x j) (y - f i) (z - f j) hixj
    refine ⟨affineBlock x f a d, ⟨⟨a, d, rfl⟩, ?_, ?_⟩, ?_⟩
    · rw [mem_affineBlock]
      linear_combination -ha
    · rw [mem_affineBlock]
      linear_combination -hd
    · rintro s ⟨⟨b, e, rfl⟩, hi, hj⟩
      rw [mem_affineBlock] at hi hj
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_affine_eq hixj
        (by linear_combination ha + hi : a + d * x i = b + e * x i)
        (by linear_combination hd + hj : a + d * x j = b + e * x j)
      rfl

/-- Intersection with the zero block records the roots of the translated function. -/
lemma affineBlock_inter_zero (x f : ι → F) (a d : F) :
    affineBlock x f a d ∩ affineBlock x 0 0 0 =
      (Finset.univ.filter (fun i ↦ f i + a + d * x i = 0)).image (fun i ↦ (i, 0)) := by
  ext ⟨i, y⟩
  simp only [Finset.mem_inter, mem_affineBlock, Pi.zero_apply, add_zero, zero_mul,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  grind

end SimpleGraph
