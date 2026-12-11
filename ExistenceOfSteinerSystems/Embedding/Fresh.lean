/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Embeddings with fresh vertices

A finite vertex set embeds into an infinite type with a prescribed embedding of a root set,
while all other vertices avoid any given finite set. This places finite gadgets on new
vertices.

## Main statements

* `exists_extend_fresh`: an embedding of a root set extends by vertices outside a prescribed
  finite set.
* `map_eq_of_equiv`: such an extension carries matching subsets of the roots onto each other.
-/

public section

namespace Function.Embedding

variable {W V : Type*}

/-- Extend an embedding of a root set by vertices outside a prescribed finite set. -/
lemma exists_extend_fresh [Finite W] [Infinite V] {r : Finset W} (g : r ↪ V)
    {U : Set V} (hU : U.Finite) :
    ∃ f : W ↪ V, (∀ w : r, f w = g w) ∧ ∀ w ∉ r, f w ∉ U := by
  classical
  have := Fintype.ofFinite W
  have : Infinite ↥(U ∪ Set.range g)ᶜ :=
    ((hU.union (Set.finite_range g)).infinite_compl).to_subtype
  let h : {w // w ∉ r} ↪ ↥(U ∪ Set.range g)ᶜ :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  have hfresh (x : {w // w ∉ r}) : (h x : V) ∉ U ∧ ∀ y, g y ≠ h x := by
    simpa using (h x).property
  let F (w : W) : V := if hw : w ∈ r then g ⟨w, hw⟩ else h ⟨w, hw⟩
  have hF : Injective F := by
    intro w w' hww'
    by_cases hw : w ∈ r <;> by_cases hw' : w' ∈ r <;> simp only [F, hw, hw', dite_true,
      dite_false] at hww'
    · simpa using g.injective hww'
    · exact ((hfresh ⟨w', hw'⟩).2 _ hww').elim
    · exact ((hfresh ⟨w, hw⟩).2 _ hww'.symm).elim
    · simpa using h.injective (Subtype.ext hww')
  refine ⟨⟨F, hF⟩, ?_, ?_⟩
  · intro w
    simp [F]
  · intro w hw
    simpa [F, hw] using (hfresh ⟨w, hw⟩).1

/-- An embedding extending a bijection of roots carries matching subsets onto each other. -/
lemma map_eq_of_equiv {f : W ↪ V} {r : Finset W} {s : Finset V} {e : r ≃ s}
    (hf : ∀ w : r, f w = e w) {r' : Finset W} {s' : Finset V} (hr' : r' ⊆ r) (hs' : s' ⊆ s)
    (hmem : ∀ w : r, (e w : V) ∈ s' ↔ (w : W) ∈ r') : r'.map f = s' := by
  ext v
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hf ⟨w, hr' hw⟩]
    exact (hmem ⟨w, hr' hw⟩).mpr hw
  · intro hv
    obtain ⟨w, hw⟩ := e.surjective ⟨v, hs' hv⟩
    refine ⟨w, (hmem w).mp (by simpa [hw] using hv), ?_⟩
    rw [hf w, hw]

/-- Vertices of an image lie in the image of the roots or avoid the prescribed set. -/
lemma mem_or_notMem_of_mem_map {f : W ↪ V} {r : Finset W} {U : Set V}
    (hU : ∀ w ∉ r, f w ∉ U) {b : Finset W} {v : V} (hv : v ∈ b.map f) :
    v ∈ r.map f ∨ v ∉ U := by
  obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hv
  by_cases hw : w ∈ r
  · exact Or.inl (Finset.mem_map_of_mem f hw)
  · exact Or.inr (hU w hw)

end Function.Embedding
