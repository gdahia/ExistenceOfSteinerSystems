/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Switch.Cancellation.Rooted
import ExistenceOfSteinerSystems.CliqueDecomposition.Map
import ExistenceOfSteinerSystems.Embedding.FinsetPairEquiv
import ExistenceOfSteinerSystems.Embedding.RootRelabeling
import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraphMap
import ExistenceOfSteinerSystems.Switch.Cancellation.Blocks
import ExistenceOfSteinerSystems.Switch.Cancellation.Roots
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A rooted cancellation switch against the shared vertices

A cancellation switch placed on two prescribed roots has no block, other than a root
itself, that contains both vertices shared by the two roots. Such a block would contain
the edge between the roots.

## Main statements

* `exists_rooted_cancellation_switch`: a cancellation switch on prescribed roots, with no block
  but the roots containing both shared vertices.
-/

public section

namespace SimpleGraph.CancellationSwitch

open SplittingSwitch

variable {α : Type*} [DecidableEq α] {q : ℕ}

/-- The vertices shared by the two roots of a rooted cancellation switch are the images of
the two shared vertices of the canonical switch. -/
private lemma rootedShared_eq (hq : 2 ≤ q) {s t : Finset α} {f : Vertex q ↪ RootedVertex α q}
    (hf : (Qplus q).map f = s.map (rootInclusion α q))
    (hf' : (Qminus q).map f = t.map (rootInclusion α q)) :
    (s ∩ t).map (rootInclusion α q) = {f (sharedVertex0 q hq), f (sharedVertex1 q hq)} := by
  have hmem0 : sharedVertex0 q hq ∈ Qplus q ∩ Qminus q := by
    rw [Qplus_inter_Qminus q hq]
    simp [sharedVertex0]
  have hmem1 : sharedVertex1 q hq ∈ Qplus q ∩ Qminus q := by
    rw [Qplus_inter_Qminus q hq]
    simp [sharedVertex1]
  calc (s ∩ t).map (rootInclusion α q)
      = (s.map (rootInclusion α q)) ∩ (t.map (rootInclusion α q)) := Finset.map_inter s t
    _ = ((Qplus q).map f) ∩ ((Qminus q).map f) := by rw [hf, hf']
    _ = (Qplus q ∩ Qminus q).map f := (Finset.map_inter (Qplus q) (Qminus q)).symm
    _ = {f (sharedVertex0 q hq), f (sharedVertex1 q hq)} := by
      rw [Qplus_inter_Qminus q hq]
      simp [sharedVertex0, sharedVertex1]

/-- A cancellation switch on prescribed roots, none of whose blocks but the roots contains
both shared vertices. -/
lemma exists_rooted_cancellation_switch (hq : 2 ≤ q) {s t : Finset α}
    (hs : s.card = q) (ht : t.card = q) (hst : (s ∩ t).card = 2) :
    ∃ (G : SimpleGraph (RootedVertex α q)) (D D' : Set (Finset (RootedVertex α q))),
      G.IsCliqueDecomposition q D ∧ G.IsCliqueDecomposition q D' ∧
      s.map (rootInclusion α q) ∈ D ∧ t.map (rootInclusion α q) ∈ D' ∧
      G ⊓ cliqueGraph (s.map (rootInclusion α q) ∪ t.map (rootInclusion α q) : Finset _) =
        cliqueGraph (s.map (rootInclusion α q)) ⊔ cliqueGraph (t.map (rootInclusion α q)) ∧
      (∀ b ∈ D, (∀ x ∈ s ∩ t, rootInclusion α q x ∈ b) →
        b = s.map (rootInclusion α q)) ∧
      (∀ b ∈ D', (∀ x ∈ s ∩ t, rootInclusion α q x ∈ b) →
        b = t.map (rootInclusion α q)) := by
  classical
  obtain ⟨e, he₁, he₂⟩ := Finset.exists_equiv_union_mem_iff (α := Vertex q) (β := α)
    ((isNClique_Qplus q).card_eq.trans hs.symm)
    ((isNClique_Qminus q).card_eq.trans ht.symm)
    ((card_Qplus_inter_Qminus q hq).trans hst.symm)
  let f : Vertex q ↪ RootedVertex α q :=
    VertexGluing.right (Qplus q ∪ Qminus q)
      (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s ∪ t)))
  have hQplus : (Qplus q).map f = s.map (rootInclusion α q) := by
    exact VertexGluing.map_right_eq_map_left_of_equiv e
      Finset.subset_union_left Finset.subset_union_left he₁
  have hQminus : (Qminus q).map f = t.map (rootInclusion α q) := by
    exact VertexGluing.map_right_eq_map_left_of_equiv e
      Finset.subset_union_right Finset.subset_union_right he₂
  have hshared : (s ∩ t).map (rootInclusion α q) =
      {f (sharedVertex0 q hq), f (sharedVertex1 q hq)} :=
    rootedShared_eq hq hQplus hQminus
  have hDplus : (T q).map f |>.IsCliqueDecomposition q ((Finset.map f) '' Dplus q) :=
    IsCliqueDecomposition.map (isCliqueDecomposition_Dplus q) f
  have hDminus : (T q).map f |>.IsCliqueDecomposition q ((Finset.map f) '' Dminus q) :=
    IsCliqueDecomposition.map (isCliqueDecomposition_Dminus q) f
  refine ⟨(T q).map f, (Finset.map f) '' Dplus q, (Finset.map f) '' Dminus q,
    hDplus, hDminus, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Qplus q, Qplus_mem_Dplus q, hQplus⟩
  · exact ⟨Qminus q, Qminus_mem_Dminus q, hQminus⟩
  · simpa [hQplus, hQminus] using
      map_inf_cliqueGraph_union_eq_sup (inf_cliqueGraph_union_roots q) f
  · intro b hb hboth
    obtain ⟨B, hB, hbm⟩ := (Set.mem_image (Finset.map f) (Dplus q) b).mp hb
    have hsub : (s ∩ t).map (rootInclusion α q) ⊆ b := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      exact hboth x hx
    have hmem : {f (sharedVertex0 q hq), f (sharedVertex1 q hq)} ⊆ b := by
      rw [← hshared]
      exact hsub
    have hsv0 : sharedVertex0 q hq ∈ B := by
      obtain ⟨w, hw, hweq⟩ :=
        Finset.mem_map.mp (hbm ▸ Finset.mem_of_subset hmem (Finset.mem_insert_self _ _))
      rw [f.injective hweq] at hw
      exact hw
    have hsv1 : sharedVertex1 q hq ∈ B := by
      obtain ⟨w, hw, hweq⟩ :=
        Finset.mem_map.mp (hbm ▸ Finset.mem_of_subset hmem
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))
      rw [f.injective hweq] at hw
      exact hw
    have hBQ : B = Qplus q := eq_Qplus_of_mem_both_shared_of_mem_Dplus q hq hB hsv0 hsv1
    subst hBQ
    exact hbm ▸ hQplus
  · intro b hb hboth
    obtain ⟨B, hB, hbm⟩ := (Set.mem_image (Finset.map f) (Dminus q) b).mp hb
    have hsub : (s ∩ t).map (rootInclusion α q) ⊆ b := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      exact hboth x hx
    have hmem : {f (sharedVertex0 q hq), f (sharedVertex1 q hq)} ⊆ b := by
      rw [← hshared]
      exact hsub
    have hsv0 : sharedVertex0 q hq ∈ B := by
      obtain ⟨w, hw, hweq⟩ :=
        Finset.mem_map.mp (hbm ▸ Finset.mem_of_subset hmem (Finset.mem_insert_self _ _))
      rw [f.injective hweq] at hw
      exact hw
    have hsv1 : sharedVertex1 q hq ∈ B := by
      obtain ⟨w, hw, hweq⟩ :=
        Finset.mem_map.mp (hbm ▸ Finset.mem_of_subset hmem
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))
      rw [f.injective hweq] at hw
      exact hw
    have hBQ : B = Qminus q := eq_Qminus_of_mem_both_shared_of_mem_Dminus q hq hB hsv0 hsv1
    subst hBQ
    exact hbm ▸ hQminus

end SimpleGraph.CancellationSwitch
