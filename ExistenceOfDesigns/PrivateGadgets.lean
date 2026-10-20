/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Simultaneously allocating private gadgets

Tag the fresh vertices of each gadget by its index. The original vertices
are identified, and any graphs whose edges contain fresh vertices become
pairwise edge-disjoint. This permits simultaneous booster and hinge choices.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset

variable {α ι : Type*} (β : ι → Type*)

/-- Keep the old vertices and tag each fresh vertex by its gadget index. -/
def privateEmbedding (i : ι) : α ⊕ β i ↪ α ⊕ (Σ j, β j) :=
  Function.Embedding.sumMap (Function.Embedding.refl α) (Function.Embedding.sigmaMk i)

@[simp] lemma privateEmbedding_old (i : ι) (a : α) :
    privateEmbedding β i (Sum.inl a) = Sum.inl a := rfl

@[simp] lemma privateEmbedding_fresh (i : ι) (b : β i) :
    privateEmbedding (α := α) β i (Sum.inr b) = Sum.inr ⟨i, b⟩ := rfl

lemma privateEmbedding_index {i j : ι} {x : α ⊕ β i} {b : β j}
    (h : privateEmbedding β i x = Sum.inr ⟨j, b⟩) : i = j := by
  cases x with
  | inl a => cases h
  | inr a => exact congrArg Sigma.fst (Sum.inr.inj h)

lemma map_old_privateEmbedding (i : ι) (s : Finset α) :
    (s.map Function.Embedding.inl).map (privateEmbedding β i) =
      s.map Function.Embedding.inl := by
  rw [map_map]
  rfl

lemma mem_map_privateEmbedding_old (i : ι) (S : Finset (α ⊕ β i)) (a : α) :
    Sum.inl a ∈ S.map (privateEmbedding β i) ↔ Sum.inl a ∈ S := by
  constructor
  · intro h
    obtain ⟨x, hx, hxa⟩ := mem_map.mp h
    cases x with
    | inl b =>
      have hba : b = a := Sum.inl.inj hxa
      simpa only [hba] using hx
    | inr b => cases hxa
  · intro h
    exact mem_map.mpr ⟨Sum.inl a, h, rfl⟩

/-- Distinct private tags force edge-disjointness. -/
theorem private_graphs_disjoint
    (G : ∀ i, Finset (Finset (α ⊕ β i)))
    (hfresh : ∀ i, ∀ q ∈ G i, ∃ b, Sum.inr b ∈ q)
    {i j : ι} (hij : i ≠ j) :
    Disjoint ((G i).map (mapEmbedding (privateEmbedding β i)).toEmbedding)
      ((G j).map (mapEmbedding (privateEmbedding β j)).toEmbedding) := by
  apply disjoint_left.mpr
  intro q hqi hqj
  obtain ⟨qi, hqiG, rfl⟩ := mem_map.mp hqi
  obtain ⟨qj, _, hqj⟩ := mem_map.mp hqj
  change qj.map (privateEmbedding β j) = qi.map (privateEmbedding β i) at hqj
  obtain ⟨b, hb⟩ := hfresh i qi hqiG
  have hb' : Sum.inr ⟨i, b⟩ ∈ qj.map (privateEmbedding β j) := by
    rw [hqj]
    exact mem_map.mpr ⟨Sum.inr b, hb, rfl⟩
  obtain ⟨x, _, hx⟩ := mem_map.mp hb'
  exact hij (privateEmbedding_index β hx).symm

/-- A private gadget shares no edge with any graph on the old vertices. -/
theorem private_graph_disjoint_old (i : ι)
    (G : Finset (Finset (α ⊕ β i))) (F : Finset (Finset α))
    (hfresh : ∀ q ∈ G, ∃ b, Sum.inr b ∈ q) :
    Disjoint (G.map (mapEmbedding (privateEmbedding β i)).toEmbedding)
      (F.map (mapEmbedding Function.Embedding.inl).toEmbedding) := by
  apply disjoint_left.mpr
  intro q hqG hqF
  obtain ⟨qG, hG, rfl⟩ := mem_map.mp hqG
  obtain ⟨qF, _, heq⟩ := mem_map.mp hqF
  change qF.map Function.Embedding.inl = qG.map (privateEmbedding β i) at heq
  obtain ⟨b, hb⟩ := hfresh qG hG
  have hb' : (Sum.inr ⟨i, b⟩ : α ⊕ Σ j, β j) ∈
      qF.map Function.Embedding.inl := by
    rw [heq]
    exact mem_map.mpr ⟨Sum.inr b, hb, rfl⟩
  obtain ⟨a, _, ha⟩ := mem_map.mp hb'
  cases ha

variable [Fintype α] [DecidableEq α] [DecidableEq ι] [∀ i, DecidableEq (β i)]

/-- Private blocks intersect only on their old vertices. -/
theorem private_sets_inter {i j : ι} (hij : i ≠ j)
    (S : Finset (α ⊕ β i)) (T : Finset (α ⊕ β j)) (e f : Finset α)
    (hS : S ∩ univ.map Function.Embedding.inl = e.map Function.Embedding.inl)
    (hT : T ∩ univ.map Function.Embedding.inl = f.map Function.Embedding.inl) :
    S.map (privateEmbedding β i) ∩ T.map (privateEmbedding β j) =
      (e ∩ f).map Function.Embedding.inl := by
  ext x
  cases x with
  | inl a =>
    have hSa : Sum.inl a ∈ S ↔ a ∈ e := by
      have h := Finset.ext_iff.mp hS (Sum.inl a)
      simpa using h
    have hTa : Sum.inl a ∈ T ↔ a ∈ f := by
      have h := Finset.ext_iff.mp hT (Sum.inl a)
      simpa using h
    simp [hSa, hTa]
  | inr x =>
    constructor
    · intro h
      obtain ⟨hs, ht⟩ := mem_inter.mp h
      obtain ⟨a, _, ha⟩ := mem_map.mp hs
      obtain ⟨b, _, hb⟩ := mem_map.mp ht
      exact False.elim (hij ((privateEmbedding_index β ha).trans
        (privateEmbedding_index β hb).symm))
    · intro h
      obtain ⟨a, _, ha⟩ := mem_map.mp h
      cases ha

end ExistenceOfDesigns
