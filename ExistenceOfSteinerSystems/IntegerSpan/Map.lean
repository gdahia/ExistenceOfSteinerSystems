/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.IntegerSpan.GraphVector
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Transport of incidence vectors

An embedding transports integer coefficients on unordered pairs and assigns zero to
pairs outside its image. This operation preserves signed clique sums.

## Main definitions

* `mapEdgeVector`: the transport of an integer edge vector along a vertex embedding.

## Main statements

* `sum_cliqueVector_map_eq_add`: a signed clique representation remains valid after adjoining
  fresh vertices.
-/

public section

namespace SimpleGraph

variable {α β : Type*} [Fintype α]

/-- Transport an integer edge vector along a vertex embedding. -/
noncomputable def mapEdgeVector (f : α ↪ β) : (Sym2 α → ℤ) →ₗ[ℤ] (Sym2 β → ℤ) := by
  classical
  exact
    { toFun := fun w ↦ ∑ e, Pi.single (f.sym2Map e) (w e)
      map_add' := by intros; simp [Pi.single_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r w
        ext e
        simp [Finset.sum_apply, Pi.single_apply, Finset.mul_sum, mul_ite] }

@[simp] private lemma mapEdgeVector_apply_map (f : α ↪ β) (w : Sym2 α → ℤ) (e : Sym2 α) :
    mapEdgeVector f w (Sym2.map f e) = w e := by
  classical
  simp [mapEdgeVector, Finset.sum_apply, Pi.single_apply,
    (Sym2.map.injective f.injective).eq_iff]

private lemma mapEdgeVector_apply_of_not_mem_range (f : α ↪ β) (w : Sym2 α → ℤ)
    {e : Sym2 β} (he : e ∉ Set.range f.sym2Map) : mapEdgeVector f w e = 0 := by
  classical
  change (∑ d, (Pi.single (f.sym2Map d) (w d) : Sym2 β → ℤ)) e = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro d hd
  apply Pi.single_eq_of_ne
  exact fun h ↦ he ⟨d, h.symm⟩

variable [DecidableEq α] [DecidableEq β]

@[simp] lemma mapEdgeVector_cliqueVector (f : α ↪ β) (s : Finset α) :
    mapEdgeVector f (cliqueVector s) = cliqueVector (s.map f) := by
  classical
  ext e
  by_cases he : e ∈ Set.range f.sym2Map
  · obtain ⟨d, rfl⟩ := he
    simp only [Function.Embedding.sym2Map_apply, mapEdgeVector_apply_map]
    simp [cliqueVector, Finset.sym2_map, Sym2.isDiag_map, f.injective,
      (Sym2.map.injective f.injective).eq_iff]
  · rw [mapEdgeVector_apply_of_not_mem_range f _ he]
    have hnot : e ∉ (s.map f).sym2 := by
      rw [Finset.sym2_map]
      grind
    simp [cliqueVector, hnot]

omit [DecidableEq α] [DecidableEq β] in
@[simp] lemma mapEdgeVector_graphVector (f : α ↪ β) (G : SimpleGraph α)
    [DecidableRel G.Adj] [DecidableRel (G.map f).Adj] :
    mapEdgeVector f (graphVector G) = graphVector (G.map f) := by
  classical
  ext e
  by_cases he : e ∈ Set.range f.sym2Map
  · obtain ⟨d, rfl⟩ := he
    simp only [Function.Embedding.sym2Map_apply, mapEdgeVector_apply_map]
    simp [graphVector, edgeSet_map, (Sym2.map.injective f.injective).eq_iff]
  · rw [mapEdgeVector_apply_of_not_mem_range f _ he]
    have hnot : e ∉ (G.map f).edgeSet := by
      rw [edgeSet_map]
      grind
    simp [graphVector, hnot]

omit [Fintype α] in
/-- A signed clique representation remains valid after adjoining fresh vertices. -/
lemma sum_cliqueVector_map_eq_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Finite α] (f : α ↪ β) {G : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel (G.map f).Adj] {P : ι → Finset α} {N : κ → Finset α}
    (h : ∑ i, cliqueVector (P i) = graphVector G + ∑ j, cliqueVector (N j)) :
    ∑ i, cliqueVector ((P i).map f) =
      graphVector (G.map f) + ∑ j, cliqueVector ((N j).map f) := by
  let := Fintype.ofFinite α
  simpa using congrArg (mapEdgeVector f) h

end SimpleGraph
