/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocal

/-! # Relabeling vertices by a bijection -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

omit [DecidableEq α] [DecidableEq β] in
lemma map_equiv_symm_cancel (f : α ≃ β) (s : Finset α) :
    (s.map f.toEmbedding).map f.symm.toEmbedding = s := by
  rw [map_map]
  have hf : f.toEmbedding.trans f.symm.toEmbedding = Function.Embedding.refl α := by
    ext a
    exact f.symm_apply_apply a
  rw [hf, map_refl]

omit [DecidableEq ι] in
lemma labeledSubsetDegree_map_vertices (p : ι → Finset α) (E : Finset ι)
    (f : α ↪ β) (s : Finset α) :
    labeledSubsetDegree (fun i => (p i).map f) E (s.map f) = labeledSubsetDegree p E s := by
  unfold labeledSubsetDegree
  congr 1
  apply filter_congr
  intro i hi
  exact map_subset_map

omit [DecidableEq ι] in
lemma IsLabeledDivisible.equiv_vertices {r k : ℕ} {p : ι → Finset α} {E : Finset ι}
    (h : IsLabeledDivisible r k p E) (f : α ≃ β) :
    IsLabeledDivisible r k (fun i => (p i).map f.toEmbedding) E := by
  intro s hs
  have heq : (s.map f.symm.toEmbedding).map f.toEmbedding = s :=
    map_equiv_symm_cancel f.symm s
  have hcard : (s.map f.symm.toEmbedding).card = s.card := card_map _
  have hd := h (s.map f.symm.toEmbedding) (by simpa using hs)
  have hdegree := labeledSubsetDegree_map_vertices p E f.toEmbedding (s.map f.symm.toEmbedding)
  rw [heq] at hdegree
  simpa only [hcard, hdegree] using hd

omit [DecidableEq ι] in
lemma labeledDivisible_equiv_vertices_iff (r k : ℕ) (p : ι → Finset α)
    (E : Finset ι) (f : α ≃ β) :
    IsLabeledDivisible r k (fun i => (p i).map f.toEmbedding) E ↔
      IsLabeledDivisible r k p E := by
  constructor
  · intro h
    simpa only [map_equiv_symm_cancel] using h.equiv_vertices f.symm
  · exact fun h => h.equiv_vertices f

lemma IsLabeledRefinerWithRemainder.equiv_vertices {r k : ℕ} {p : ι → Finset α}
    {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledRefinerWithRemainder r k p R X Y H) (f : α ≃ β) :
    IsLabeledRefinerWithRemainder r k (fun i => (p i).map f.toEmbedding) R X Y H := by
  refine ⟨h.disjoint, h.remainder_subset, h.reserve_divisible.equiv_vertices f,
    fun Q hQ => (h.divisible Q hQ).equiv_vertices f, h.subset, ?_⟩
  intro L hLX hL
  exact h.refine L hLX ((labeledDivisible_equiv_vertices_iff r k p L f).mp hL)

lemma IsLocalRefiner.equiv_vertices {r k : ℕ} {S : Finset α} {p : ι → Finset α}
    {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLocalRefiner r k S p R X Y H) (f : α ≃ β) :
    IsLocalRefiner r k (S.map f.toEmbedding) (fun i => (p i).map f.toEmbedding) R X Y H := by
  refine ⟨h.disjoint, h.remainder_subset, h.reserve_divisible.equiv_vertices f,
    fun Q hQ => (h.divisible Q hQ).equiv_vertices f, h.subset, ?_⟩
  intro L hLX hL
  simp only [card_map, ← Finset.map_sdiff] at hL
  exact h.refine L hLX
    ((labeledDivisible_equiv_vertices_iff (r - S.card) (k - S.card) (fun i => p i \ S) L f).mp hL)

end ExistenceOfDesigns.Uniform
