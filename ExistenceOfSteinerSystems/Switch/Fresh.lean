/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.CliqueDecomposition.Basic
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraph
import ExistenceOfSteinerSystems.CliqueDecomposition.Map
import ExistenceOfSteinerSystems.Embedding.FinsetPairEquiv
import ExistenceOfSteinerSystems.Embedding.Fresh
import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraphMap
import ExistenceOfSteinerSystems.Switch.Cancellation.Decompositions
import ExistenceOfSteinerSystems.Switch.Cancellation.Roots
import ExistenceOfSteinerSystems.Switch.Splitting.Intersections
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Switches on prescribed roots with fresh vertices

In an infinite vertex type, both switches of Lemma 2.2 can be placed on prescribed root
cliques so that every other vertex avoids a given finite set.

## Main statements

* `exists_splitting_switch`: Lemma 2.2(i) on a prescribed root, with fresh other vertices.
* `exists_cancellation_switch`: Lemma 2.2(ii) on prescribed roots, with fresh other vertices.
-/

public section

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] [Infinite V] {q : ℕ}

open Function.Embedding in
/-- Lemma 2.2(i) on a prescribed root: a splitting switch whose other vertices are fresh. -/
lemma exists_splitting_switch {s : Finset V} (hs : s.card = q) {U : Set V} (hU : U.Finite) :
    ∃ (S : SimpleGraph V) (D₀ D₁ : Finset (Finset V)),
      S.IsCliqueDecomposition q D₀ ∧ S.IsCliqueDecomposition q D₁ ∧ s ∈ D₀ ∧
      (∀ t ∈ D₁, (t ∩ s).card ≤ 2) ∧ (∀ t ∈ D₀, t ≠ s → (t ∩ s).card ≤ 1) ∧
      ∀ t ∈ D₀ ∪ D₁, ∀ v ∈ t, v ∈ s ∨ v ∉ U := by
  open SplittingSwitch in
  have hr := (isNClique_Q₀ q 0 0).card_eq.trans hs.symm
  let e := Finset.equivOfCardEq hr
  obtain ⟨f, hf, hfresh⟩ := exists_extend_fresh (Q₀ q 0 0)
    (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))) hU
  have hroot : (Q₀ q 0 0).map f = s :=
    map_eq_of_equiv e hf subset_rfl subset_rfl (by simp)
  have hinter (b : Finset (Fin q × ZMod (p q))) : (b.map f ∩ s).card = (b ∩ Q₀ q 0 0).card := by
    rw [← hroot, ← Finset.map_inter, Finset.card_map]
  refine ⟨(P q).map f, (D₀ q).image (Finset.map f), (D₁ q).image (Finset.map f),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (isCliqueDecomposition_D₀ q).map f
  · simpa using (isCliqueDecomposition_D₁ q).map f
  · exact Finset.mem_image.mpr ⟨Q₀ q 0 0, mem_D₀.mpr ⟨0, 0, rfl⟩, hroot⟩
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a, d, rfl⟩ := mem_D₁.mp hb
    simpa [hinter] using card_inter_Q₁_Q₀_le_two q a d
  · intro t ht hts
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a, d, rfl⟩ := mem_D₀.mp hb
    rw [hinter]
    exact card_inter_Q₀_le_one q a d (by grind)
  · intro t ht v hv
    obtain ⟨b, -, rfl⟩ : ∃ b, b ∈ D₀ q ∪ D₁ q ∧ b.map f = t := by
      rw [← Finset.image_union] at ht
      exact Finset.mem_image.mp ht
    simpa [hroot] using mem_or_notMem_of_mem_map hfresh b hv

open Function.Embedding CancellationSwitch in
/-- Lemma 2.2(ii) on prescribed roots: a cancellation switch whose other vertices are fresh. -/
lemma exists_cancellation_switch (hq : 2 ≤ q) {s t : Finset V} (hs : s.card = q)
    (ht : t.card = q) (hst : (s ∩ t).card = 2) {U : Set V} (hU : U.Finite) :
    ∃ (T : SimpleGraph V) (D D' : Finset (Finset V)),
      T.IsCliqueDecomposition q D ∧ T.IsCliqueDecomposition q D' ∧ s ∈ D ∧ t ∈ D' ∧
      T ⊓ cliqueGraph (s ∪ t : Finset V) = cliqueGraph s ⊔ cliqueGraph t ∧
      ∀ b ∈ D ∪ D', ∀ v ∈ b, v ∈ s ∪ t ∨ v ∉ U := by
  classical
  obtain ⟨e, he₁, he₂⟩ := Finset.exists_equiv_union_mem_iff
    ((isNClique_Qplus q).card_eq.trans hs.symm) ((isNClique_Qminus q).card_eq.trans ht.symm)
    ((card_Qplus_inter_Qminus q hq).trans hst.symm)
  obtain ⟨f, hf, hfresh⟩ := exists_extend_fresh (Qplus q ∪ Qminus q)
    (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s ∪ t))) hU
  have hplus : (Qplus q).map f = s :=
    map_eq_of_equiv e hf Finset.subset_union_left Finset.subset_union_left he₁
  have hminus : (Qminus q).map f = t :=
    map_eq_of_equiv e hf Finset.subset_union_right Finset.subset_union_right he₂
  refine ⟨(T q).map f, (Set.toFinite (Dplus q)).toFinset.image (Finset.map f),
    (Set.toFinite (Dminus q)).toFinset.image (Finset.map f), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (isCliqueDecomposition_Dplus q).map f
  · simpa using (isCliqueDecomposition_Dminus q).map f
  · exact Finset.mem_image.mpr ⟨Qplus q, by simpa using Qplus_mem_Dplus q, hplus⟩
  · exact Finset.mem_image.mpr ⟨Qminus q, by simpa using Qminus_mem_Dminus q, hminus⟩
  · simpa [hplus, hminus] using
      map_inf_cliqueGraph_union_eq_sup (inf_cliqueGraph_union_roots q) f
  · intro b hb v hv
    obtain ⟨c, -, rfl⟩ : ∃ c : Finset (Vertex q), c ∈ _ ∧ c.map f = b := by
      rw [← Finset.image_union] at hb
      exact Finset.mem_image.mp hb
    simpa [hplus, hminus, Finset.map_union] using mem_or_notMem_of_mem_map hfresh c hv

end SimpleGraph
