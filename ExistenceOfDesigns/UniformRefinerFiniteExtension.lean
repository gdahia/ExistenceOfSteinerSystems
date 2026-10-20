/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLabelMap
public import ExistenceOfDesigns.UniformRefinerParticipation
public import ExistenceOfDesigns.RefinerStages
public import ExistenceOfDesigns.FiniteExtension
public import ExistenceOfDesigns.RefinerParticipationAssembly
public import ExistenceOfDesigns.UniformRefinerDegree

/-! # Composing finite uniform refinements with codegree budgets -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- A finite extension carrying the accumulated refinement certificate. -/
structure BoundedRefinement {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (r k C B : ℕ) (p : ι → Finset α) (X : Finset ι) (S : Finset α) (b : ℝ) where
  /-- The number of auxiliary labels. -/
  m : ℕ
  /-- The vertex set represented by each label. -/
  support : ι ⊕ Fin m → Finset α
  /-- The reserve labels used by the construction. -/
  reserve : Finset (ι ⊕ Fin m)
  /-- The labels left for a subsequent refinement step. -/
  remainder : Finset (ι ⊕ Fin m)
  /-- The family of labeled refinement pieces. -/
  family : Finset (Finset (ι ⊕ Fin m))
  old_support : ∀ i, support (Sum.inl i) = p i
  fresh : ∀ i ∈ reserve, ∃ j, i = Sum.inr j
  refiner : IsLabeledRefinerWithRemainder r k support reserve
    (X.map Function.Embedding.inl) remainder family
  participation : HasRefinementParticipation C reserve
    (X.map Function.Embedding.inl) remainder family
  supported : ∀ i ∈ X.map Function.Embedding.inl ∪ reserve,
    support i ∈ S.powersetCard r
  remainder_card : remainder.card ≤ B
  degree_bound : ∀ v : Finset α, v.card = r - 1 → (labeledSubsetDegree support reserve v : ℝ) ≤ b
  family_bound : ∀ v : Finset α, v.card = r - 1 →
    (refinementSubsetDegree support family v : ℝ) ≤ b

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
lemma IsLabeledRefinerWithRemainder.identity (r k : ℕ) (p : ι → Finset α)
    (X : Finset ι) : IsLabeledRefinerWithRemainder r k p ∅ X X ∅ := by
  refine ⟨by simp, by simp, ?_, by simp, by simp, ?_⟩
  · simp [IsLabeledDivisible, labeledSubsetDegree]
  · intro L hL _
    exact ⟨∅, by simp, by simp, by simp, by simpa using hL⟩

/-- The trivial bounded refinement with no auxiliary labels or refinement pieces. -/
noncomputable def BoundedRefinement.identity (r k C B : ℕ) (p : ι → Finset α)
    (X : Finset ι) (S : Finset α) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard r) (hX : X.card ≤ B) :
    BoundedRefinement r k C B p X S b := by
  let p' : ι ⊕ Fin 0 → Finset α := Sum.elim p Fin.elim0
  refine ⟨0, p', ∅, X.map Function.Embedding.inl, ∅, fun _ => rfl,
    by simp, IsLabeledRefinerWithRemainder.identity _ _ _ _,
    HasRefinementParticipation.identity _ _, ?_, by simpa using hX, ?_, ?_⟩
  · intro i hi
    rw [union_empty] at hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact hs j hj
  · intro v hv
    simpa [labeledSubsetDegree] using hb
  · intro v hv
    simpa [refinementSubsetDegree] using hb

/-- Prepend a refinement step and combine its bounds with the subsequent refinement. -/
noncomputable def BoundedRefinement.prepend {r k C B m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S Z : Finset α} {a b : ℝ}
    (p₁ : ι ⊕ Fin m → Finset α) (R₁ Y₁ : Finset (ι ⊕ Fin m))
    (H₁ : Finset (Finset (ι ⊕ Fin m)))
    (hp : ∀ i, p₁ (Sum.inl i) = p i)
    (hfresh : ∀ i ∈ R₁, ∃ j, i = Sum.inr j)
    (hr : IsLabeledRefinerWithRemainder r k p₁ R₁
      (X.map Function.Embedding.inl) Y₁ H₁)
    (hc : HasRefinementParticipation C R₁ (X.map Function.Embedding.inl) Y₁ H₁)
    (hs : ∀ i ∈ X.map Function.Embedding.inl ∪ R₁, p₁ i ∈ S.powersetCard r)
    (hZS : Z ⊆ S)
    (hd : ∀ v : Finset α, v.card = r - 1 → (labeledSubsetDegree p₁ R₁ v : ℝ) ≤ a)
    (hfamily : ∀ v : Finset α, v.card = r - 1 →
      (refinementSubsetDegree p₁ H₁ v : ℝ) ≤ a)
    (t : BoundedRefinement r k C B p₁ Y₁ Z b) :
    BoundedRefinement r k C B p X S (a+b) := by
  let f : (ι ⊕ Fin m) ↪ (ι ⊕ Fin m) ⊕ Fin t.m := Function.Embedding.inl
  let e := flattenExtension ι m t.m
  let R := R₁.map f ∪ t.reserve
  let H := H₁.map (mapEmbedding f).toEmbedding ∪ t.family
  have hnew : Disjoint t.reserve
      ((X.map Function.Embedding.inl).map f ∪ R₁.map f) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,rfl⟩ := t.fresh i hi
    rw [← map_union] at hj
    obtain ⟨x,_,hx⟩ := mem_map.mp hj
    change Sum.inl x = Sum.inr j at hx
    cases hx
  have hr₁ := hr.map_labels t.support f t.old_support
  have hr' := hr₁.trans t.refiner hnew
  have hc' := refinementParticipation_trans hr₁ t.refiner
    (hc.map_labels f) t.participation hnew
  have htransport : ∀ i, (t.support ∘ e.symm) (e i) = t.support i := by simp
  have hr'' := hr'.map_labels (t.support ∘ e.symm) e.toEmbedding htransport
  have hc'' := hc'.map_labels e.toEmbedding
  rw [flattenExtension_map_old] at hr'' hc''
  refine ⟨m+t.m, t.support ∘ e.symm, R.map e.toEmbedding,
    t.remainder.map e.toEmbedding, H.map (mapEmbedding e.toEmbedding).toEmbedding,
    ?_, ?_, hr'', hc'', ?_, by simpa using t.remainder_card, ?_, ?_⟩
  · intro i
    have he : e.symm (Sum.inl i) = Sum.inl (Sum.inl i) :=
      e.symm_apply_eq.mpr rfl
    simp only [Function.comp_apply, he, t.old_support, hp]
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    apply flattenExtension_fresh
    intro x hx
    subst j
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨j,hj,hjj⟩ := mem_map.mp hj
      have heq : j = Sum.inl x := Sum.inl.inj hjj
      obtain ⟨z,hz⟩ := hfresh j hj
      rw [heq] at hz
      cases hz
    · obtain ⟨z,hz⟩ := t.fresh _ hj
      cases hz
  · intro i hi
    have hmap : X.map Function.Embedding.inl ∪ R.map e.toEmbedding =
        (((X.map Function.Embedding.inl).map f) ∪ R).map e.toEmbedding := by
      conv_rhs => rw [map_union]
      congr 1
      exact (flattenExtension_map_old ι m t.m X).symm
    rw [hmap] at hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change (t.support ∘ e.symm) (e j) ∈ S.powersetCard r
    rw [htransport]
    rcases mem_union.mp hj with hi | hi
    · obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
      change t.support (Sum.inl i) ∈ S.powersetCard r
      rw [t.old_support]
      exact hs i (mem_union_left _ hi')
    · rcases mem_union.mp hi with hi | hi
      · obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
        change t.support (Sum.inl i) ∈ S.powersetCard r
        rw [t.old_support]
        exact hs i (mem_union_right _ hi')
      · obtain ⟨hz,hcard⟩ := mem_powersetCard.mp (t.supported j (mem_union_right _ hi))
        exact mem_powersetCard.mpr ⟨hz.trans hZS,hcard⟩
  · intro v hv
    rw [labeledSubsetDegree_map_preserving_support _ _ _ htransport]
    have hdis : Disjoint (R₁.map f) t.reserve :=
      (hnew.mono_right subset_union_right).symm
    rw [labeledSubsetDegree_union _ hdis,
      labeledSubsetDegree_map_preserving_support p₁ t.support f t.old_support,
      Nat.cast_add]
    exact add_le_add (hd v hv) (t.degree_bound v hv)
  · intro v hv
    rw [refinementSubsetDegree_map_labels _ _ _ htransport]
    have hh := refinementSubsetDegree_union_le t.support
      (H₁.map (mapEmbedding f).toEmbedding) t.family v
    rw [refinementSubsetDegree_map_labels p₁ t.support f t.old_support] at hh
    have hh' : (refinementSubsetDegree t.support H v : ℝ) ≤
        refinementSubsetDegree p₁ H₁ v + refinementSubsetDegree t.support t.family v := by
      exact_mod_cast hh
    exact hh'.trans (add_le_add (hfamily v hv) (t.family_bound v hv))

/-- Relax the numerical bound of a bounded refinement. -/
noncomputable def BoundedRefinement.enlarge {r k C B : ℕ} {p : ι → Finset α}
    {X : Finset ι} {S : Finset α} {a b : ℝ}
    (t : BoundedRefinement r k C B p X S a) (hab : a ≤ b) :
    BoundedRefinement r k C B p X S b :=
  { t with
    degree_bound := fun v hv => (t.degree_bound v hv).trans hab
    family_bound := fun v hv => (t.family_bound v hv).trans hab }

end ExistenceOfDesigns.Uniform
