/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Reserve
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Matching.Template
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# Private labels for simultaneously placed stars

Original labels are retained in the left summand. The right summand supplies
private reserve labels for each center, even when their vertex supports meet.

## Main definitions

* `StarPhaseInput`: input positions indexed by a component and a position within it.
* `StarPhaseNewLabel`: auxiliary local star labels tagged by their component.
* `starPhaseLabelMap`: the embedding of a component's local labels into the global label space.
* `starPhaseSupport`: the support of original and auxiliary star-phase labels.

## Main statements

* `starPhaseLabelMap_ranges_disjoint`: the local embeddings have disjoint ranges.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {s q M : ℕ} {m : Fin s → ℕ}

/-- Input positions indexed by a component and a position within that component. -/
abbrev StarPhaseInput (m : Fin s → ℕ) := Σ i, Fin (m i)

/-- The input labels belonging to the specified component. -/
@[expose]
noncomputable def starPhaseInputFiber (input : StarPhaseInput m ↪ ι) (i : Fin s) : Finset ι :=
  univ.image (fun j => input ⟨i, j⟩)

/-- Auxiliary local star labels tagged by their component. -/
abbrev StarPhaseNewLabel (m : Fin s → ℕ) (q M : ℕ) :=
  Σ i, LocalStarLabel (MatchingTemplateVertex (m i) q) M

/-- Embed a component's local star labels into the global star-phase label space. -/
@[expose] def starPhaseLabelMap (input : StarPhaseInput m ↪ ι) (i : Fin s) :
    LocalStarLabel (MatchingTemplateVertex (m i) q) M ↪ ι ⊕ StarPhaseNewLabel m q M where
  toFun x := match x with
    | Sum.inl (Sum.inl j) => Sum.inl (input ⟨i, j⟩)
    | x => Sum.inr ⟨i, x⟩
  inj' := by
    intro x y h
    rcases x with (x | x) | x <;> rcases y with (y | y) | y
    · have hxy := input.injective (Sum.inl.inj h)
      have : x = y := by simpa using hxy
      exact congrArg (Sum.inl ∘ Sum.inl) this
    · cases h
    · cases h
    · cases h
    · have hxy := Sum.inr.inj h
      simpa using hxy
    · have hxy := Sum.inr.inj h
      simp at hxy
    · cases h
    · have hxy := Sum.inr.inj h
      simp at hxy
    · have hxy := Sum.inr.inj h
      simpa using hxy

omit [DecidableEq ι] in
@[simp] private lemma starPhaseLabelMap_old (input : StarPhaseInput m ↪ ι)
    {i : Fin s} (j : Fin (m i)) :
    starPhaseLabelMap (q := q) (M := M) input i (Sum.inl (Sum.inl j)) =
      Sum.inl (input ⟨i, j⟩) := rfl

omit [DecidableEq ι] in
open Classical in
lemma starPhaseLabelMap_input (input : StarPhaseInput m ↪ ι) (i : Fin s) :
    ((matchingInput (m i) q).map Function.Embedding.inl).map
      (starPhaseLabelMap (M := M) input i) =
      (univ : Finset (Fin (m i))).image (fun j => Sum.inl (input ⟨i, j⟩)) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := mem_map.mp hb
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  · intro hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_map.mpr ⟨Sum.inl (Sum.inl j),
      mem_map.mpr ⟨Sum.inl j, mem_map.mpr ⟨j, mem_univ _, rfl⟩, rfl⟩, rfl⟩

omit [DecidableEq ι] in
/-- The local embeddings have disjoint ranges, including their original
labels, because the input enumeration itself is injective. -/
lemma starPhaseLabelMap_ranges_disjoint (input : StarPhaseInput m ↪ ι)
    {i j : Fin s} (hij : i ≠ j)
    (x : LocalStarLabel (MatchingTemplateVertex (m i) q) M)
    (y : LocalStarLabel (MatchingTemplateVertex (m j) q) M) :
    starPhaseLabelMap input i x ≠ starPhaseLabelMap input j y := by
  classical
  intro h
  rcases x with (x | x) | x <;> rcases y with (y | y) | y
  · have heq := input.injective (Sum.inl.inj h)
    exact hij (congrArg Sigma.fst heq)
  · cases h
  · cases h
  · cases h
  · exact hij (congrArg Sigma.fst (Sum.inr.inj h))
  · exact hij (congrArg Sigma.fst (Sum.inr.inj h))
  · cases h
  · exact hij (congrArg Sigma.fst (Sum.inr.inj h))
  · exact hij (congrArg Sigma.fst (Sum.inr.inj h))

omit [DecidableEq ι] in
lemma starPhaseLabelMap_private (input : StarPhaseInput m ↪ ι)
    (E : ∀ i, Finset (LocalStarLabel (MatchingTemplateVertex (m i) q) M)) :
    (Set.univ : Set (Fin s)).PairwiseDisjoint
      (fun i => (E i).map (starPhaseLabelMap input i)) := by
  classical
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro e hei hej
  obtain ⟨x, _, rfl⟩ := mem_map.mp hei
  obtain ⟨y, _, hxy⟩ := mem_map.mp hej
  exact starPhaseLabelMap_ranges_disjoint input hij x y hxy.symm

/-- The support of original and auxiliary star-phase labels. -/
@[expose] def starPhaseSupport (p : ι → Finset α)
    (f : ∀ i, Option (MatchingTemplateVertex (m i) q) → α) :
    ι ⊕ StarPhaseNewLabel m q M → Finset α
  | Sum.inl i => p i
  | Sum.inr ⟨i, x⟩ => (localStarSupport M x).image (f i)

omit [DecidableEq ι] in
lemma starPhaseSupport_labelMap {p : ι → Finset α}
    {f : ∀ i, Option (MatchingTemplateVertex (m i) q) → α}
    {input : StarPhaseInput m ↪ ι}
    (hp : ∀ i j, p (input ⟨i, j⟩) = {f i none, f i (some (Sum.inl j))})
    {i : Fin s} (x : LocalStarLabel (MatchingTemplateVertex (m i) q) M) :
    starPhaseSupport p f (starPhaseLabelMap input i x) =
      (localStarSupport M x).image (f i) := by
  classical
  rcases x with (x | x) | x
  · simpa [starPhaseLabelMap, starPhaseSupport, localStarSupport] using hp i x
  · rfl
  · rfl

omit [DecidableEq ι] in
lemma starPhaseReserve_disjoint_old (input : StarPhaseInput m ↪ ι)
    (H : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q)))
    {J : ∀ i, Finset (Finset (MatchingTemplateVertex (m i) q))}
    (hJ : ∀ i, (J i).biUnion id = matchingReserve (m i) q) (i : Fin s)
    (X : Finset ι) :
    Disjoint ((localStarReserve M (H i) (J i)).map (starPhaseLabelMap input i))
      (X.map Function.Embedding.inl) := by
  classical
  apply disjoint_left.mpr
  intro e heR heX
  obtain ⟨x, hxR, rfl⟩ := mem_map.mp heR
  obtain ⟨a, _, ha⟩ := mem_map.mp heX
  rcases x with (x | x) | x
  · have hx := (inl_mem_localStarReserve M (H i) (J i) (Sum.inl x)).mp hxR
    rw [hJ i] at hx
    simp [matchingReserve] at hx
  · cases ha
  · cases ha

end ExistenceOfSteinerSystems
