/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformDecomposition
public import ExistenceOfDesigns.PairDecomposition

/-! # Steiner systems of arbitrary positive strength

`H.IsSteinerSystemOf r k` requires each set of `r` vertices to lie in exactly
one block of size `k`. At strength two this is the existing pair predicate.
-/

@[expose] public section
namespace Hypergraph

/-- A Steiner system whose blocks have size `k` and cover every `r`-set uniquely. -/
def IsSteinerSystemOf {α : Type*} (H : Hypergraph α) (r k : ℕ) : Prop :=
  (∀ e ∈ E(H), e.ncard = k) ∧
    ∀ s : Finset α, (s : Set α) ⊆ V(H) → s.card = r →
      ∃! e, e ∈ E(H) ∧ (s : Set α) ⊆ e

theorem isSteinerSystemOf_two_iff {α : Type*} {H : Hypergraph α} {k : ℕ} :
    H.IsSteinerSystemOf 2 k ↔ H.IsSteinerSystem k := by
  classical
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨hu,?_⟩
    intro x hx y hy hxy
    obtain ⟨e,he,huniq⟩ := h {x,y} (by
      simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff] using And.intro hx hy) (by simp [hxy])
    refine ⟨e,⟨he.1,he.2 (by simp),he.2 (by simp)⟩,?_⟩
    rintro f ⟨hf,hxf,hyf⟩
    exact huniq f ⟨hf,by
      simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff] using And.intro hxf hyf⟩
  · rintro ⟨hu,h⟩
    refine ⟨hu,?_⟩
    intro s hs hcard
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨e,he,huniq⟩ := h x (hs (by simp)) y (hs (by simp)) hxy
    refine ⟨e,⟨he.1,by
      simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff] using And.intro he.2.1 he.2.2⟩,?_⟩
    rintro f ⟨hf,hsub⟩
    exact huniq f ⟨hf,hsub (by simp),hsub (by simp)⟩

end Hypergraph

namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma isDecomposition_two_iff {k : ℕ} {E B : Finset (Finset α)} :
    IsDecomposition 2 k E B ↔ ExistenceOfDesigns.IsPairDecomposition k E B := Iff.rfl

/-- An exact finite decomposition gives a Steiner system on the ambient vertices. -/
theorem IsDecomposition.isSteinerSystemOf [Fintype α] {r k : ℕ}
    {B : Finset (Finset α)} (h : IsDecomposition r k (univ.powersetCard r) B)
    (hr : 0 < r) (hrk : r ≤ k) :
    (blockHypergraph B).IsSteinerSystemOf r k := by
  constructor
  · rintro e ⟨b,hb,rfl⟩
    simpa using h.1 b hb
  · intro s _ hs
    obtain ⟨b,⟨hb,hsb⟩,hu⟩ := h.existsUnique_block hr hrk
      (mem_powersetCard.mpr ⟨subset_univ s,hs⟩)
    refine ⟨(b : Set α),⟨⟨b,hb,rfl⟩,hsb⟩,?_⟩
    rintro e ⟨⟨c,hc,rfl⟩,hsc⟩
    exact congrArg (fun t : Finset α => (t : Set α)) (hu c ⟨hc,hsc⟩)

end ExistenceOfDesigns.Uniform
