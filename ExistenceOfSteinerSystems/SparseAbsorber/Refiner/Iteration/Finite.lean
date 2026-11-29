/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.Potential
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.WeakStep
-- The exposed definitions of this file unfold to declarations of the next four modules.
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabelMap -- shake: keep
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LabeledCounts -- shake: keep
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ParticipationComposition -- shake: keep
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Stages -- shake: keep
import ExistenceOfSteinerSystems.Embedding.FiniteExtension
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Finite iteration of the weak refinement step

## Main definitions

* `BoundedRefinement`: a finite extension carrying the accumulated refinement certificate.

## Main statements

* `exists_bounded_refinement`: iterating the weak step gives a bounded refinement whose load is
  controlled by `refinerPotential`.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

/-- A finite extension carrying the accumulated refinement certificate. -/
structure BoundedRefinement {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (k C B : ℕ) (p : ι → Finset α) (X : Finset ι) (S : Finset α) (b : ℝ) where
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
  refiner : IsLabeledPairRefinerWithRemainder k support reserve
    (X.map Function.Embedding.inl) remainder family
  participation : HasRefinementParticipation C reserve
    (X.map Function.Embedding.inl) remainder family
  supported : ∀ i ∈ X.map Function.Embedding.inl ∪ reserve,
    support i ∈ S.powersetCard 2
  remainder_card : remainder.card ≤ B
  degree_bound : ∀ v, (labeledPairDegree support reserve v : ℝ) ≤ b

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The trivial bounded refinement with no auxiliary labels or refinement pieces. -/
private noncomputable def BoundedRefinement.identity (k C B : ℕ) (p : ι → Finset α)
    (X : Finset ι) (S : Finset α) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2) (hX : X.card ≤ B) :
    BoundedRefinement k C B p X S b := by
  let p' : ι ⊕ Fin 0 → Finset α := Sum.elim p Fin.elim0
  refine ⟨0, p', ∅, X.map Function.Embedding.inl, ∅, fun _ => rfl,
    by simp, IsLabeledPairRefinerWithRemainder.identity _ _ _,
    HasRefinementParticipation.identity _ _, ?_, by simpa using hX, ?_⟩
  · intro i hi
    rw [union_empty] at hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact hs j hj
  · intro v
    simpa [labeledPairDegree] using hb

/-- Prepend a refinement step and combine its bounds with the subsequent refinement. -/
private noncomputable def BoundedRefinement.prepend {k C B m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S Z : Finset α} {a b : ℝ}
    (p₁ : ι ⊕ Fin m → Finset α) (R₁ Y₁ : Finset (ι ⊕ Fin m))
    (H₁ : Finset (Finset (ι ⊕ Fin m)))
    (hp : ∀ i, p₁ (Sum.inl i) = p i)
    (hfresh : ∀ i ∈ R₁, ∃ j, i = Sum.inr j)
    (hr : IsLabeledPairRefinerWithRemainder k p₁ R₁
      (X.map Function.Embedding.inl) Y₁ H₁)
    (hc : HasRefinementParticipation C R₁ (X.map Function.Embedding.inl) Y₁ H₁)
    (hs : ∀ i ∈ X.map Function.Embedding.inl ∪ R₁, p₁ i ∈ S.powersetCard 2)
    (hZS : Z ⊆ S)
    (hd : ∀ v, (labeledPairDegree p₁ R₁ v : ℝ) ≤ a)
    (r : BoundedRefinement k C B p₁ Y₁ Z b) :
    BoundedRefinement k C B p X S (a+b) := by
  let f : (ι ⊕ Fin m) ↪ (ι ⊕ Fin m) ⊕ Fin r.m := Function.Embedding.inl
  let e := flattenExtension ι m r.m
  let R := R₁.map f ∪ r.reserve
  let H := H₁.map (mapEmbedding f).toEmbedding ∪ r.family
  have hnew : Disjoint r.reserve
      ((X.map Function.Embedding.inl).map f ∪ R₁.map f) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,rfl⟩ := r.fresh i hi
    rw [← map_union] at hj
    obtain ⟨x,_,hx⟩ := mem_map.mp hj
    change Sum.inl x = Sum.inr j at hx
    cases hx
  have hr₁ := hr.map_labels r.support f r.old_support
  have hr' := hr₁.trans r.refiner hnew
  have hc' := HasRefinementParticipation.trans hr₁ r.refiner
    (hc.map_labels f) r.participation hnew
  have htransport : ∀ i, (r.support ∘ e.symm) (e i) = r.support i := by simp
  have hr'' := hr'.map_labels (r.support ∘ e.symm) e.toEmbedding htransport
  have hc'' := hc'.map_labels e.toEmbedding
  rw [flattenExtension_map_old] at hr'' hc''
  refine ⟨m+r.m, r.support ∘ e.symm, R.map e.toEmbedding,
    r.remainder.map e.toEmbedding, H.map (mapEmbedding e.toEmbedding).toEmbedding,
    ?_, ?_, hr'', hc'', ?_, by simpa using r.remainder_card, ?_⟩
  · intro i
    have he : e.symm (Sum.inl i) = Sum.inl (Sum.inl i) :=
      e.symm_apply_eq.mpr rfl
    simp only [Function.comp_apply, he, r.old_support, hp]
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
    · obtain ⟨z,hz⟩ := r.fresh _ hj
      cases hz
  · intro i hi
    have hmap : X.map Function.Embedding.inl ∪ R.map e.toEmbedding =
        (((X.map Function.Embedding.inl).map f) ∪ R).map e.toEmbedding := by
      conv_rhs => rw [map_union]
      congr 1
      exact (flattenExtension_map_old ι m r.m X).symm
    rw [hmap] at hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change (r.support ∘ e.symm) (e j) ∈ S.powersetCard 2
    rw [htransport]
    rcases mem_union.mp hj with hi | hi
    · obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
      change r.support (Sum.inl i) ∈ S.powersetCard 2
      rw [r.old_support]
      exact hs i (mem_union_left _ hi')
    · rcases mem_union.mp hi with hi | hi
      · obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
        change r.support (Sum.inl i) ∈ S.powersetCard 2
        rw [r.old_support]
        exact hs i (mem_union_right _ hi')
      · obtain ⟨hz,hcard⟩ := mem_powersetCard.mp (r.supported j (mem_union_right _ hi))
        exact mem_powersetCard.mpr ⟨hz.trans hZS,hcard⟩
  · intro v
    rw [labeledPairDegree_map_preserving_support _ _ _ htransport]
    have hdis : Disjoint (R₁.map f) r.reserve :=
      (hnew.mono_right subset_union_right).symm
    rw [labeledPairDegree_union _ hdis,
      labeledPairDegree_map_preserving_support p₁ r.support f r.old_support,
      Nat.cast_add]
    exact add_le_add (hd v) (r.degree_bound v)

/-- Relax the numerical bound of a bounded refinement. -/
private noncomputable def BoundedRefinement.enlarge {k C B : ℕ} {p : ι → Finset α}
    {X : Finset ι} {S : Finset α} {a b : ℝ}
    (r : BoundedRefinement k C B p X S a) (hab : a ≤ b) :
    BoundedRefinement k C B p X S b :=
  { r with degree_bound := fun v => (r.degree_bound v).trans hab }

theorem exists_bounded_refinement {k C s₀ : ℕ}
    (hC : 0 < C) (hs₀ : 0 < s₀) (hstep : WeakPairRefineDownStep k C s₀) :
    ∀ s : ℕ, ∀ (α ι : Type) [Finite α] [DecidableEq α] [Finite ι] [DecidableEq ι]
      (p : ι → Finset α) (X : Finset ι) (S : Finset α) (d : ℕ),
      S.card = s →
      (∀ i ∈ X, p i ∈ S.powersetCard 2) →
      (∀ e, (X.filter (p · = e)).card ≤ multiplicityPacketSize k) →
      (∀ v, labeledPairDegree p X v ≤ d) →
      Nonempty (BoundedRefinement k C (multiplicityPacketSize k * s₀.choose 2)
        p X S (refinerPotential C (multiplicityPacketSize k) s d)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro α ι _ _ _ _ p X S d hScard hs hq hd
    let := Fintype.ofFinite α
    let := Fintype.ofFinite ι
    classical
    let q := multiplicityPacketSize k
    by_cases hsmall : s < s₀
    · have hcard : X.card ≤ q*s₀.choose 2 :=
        (labeled_pair_card_le_multiplicity p X S q hs hq).trans
          (Nat.mul_le_mul_left q (Nat.choose_le_choose 2 (by omega)))
      exact ⟨BoundedRefinement.identity k C _ p X S _
        (refinerPotential_nonneg _ _ _ _) hs hcard⟩
    · let a := min d (q*(s-1))
      have hda (v : α) : labeledPairDegree p X v ≤ a := by
        apply le_min (hd v)
        simpa [hScard] using labeled_pair_degree_le_multiplicity p X S q hs hq v
      obtain ⟨m,p₁,R₁,Y₁,H₁,Z,hp,hfresh,hr,hc,hs₁,hZS,hZcard,hY,hYq,hRdeg⟩ :=
        hstep α ι p X S a (by omega) hs hq hda
      have hZlt : Z.card < s := by rw [hScard] at hZcard; omega
      have hYsupport : ∀ i ∈ Y₁, p₁ i ∈ Z.powersetCard 2 := by
        intro i hi
        exact mem_powersetCard.mpr ⟨hY i hi,
          (mem_powersetCard.mp (hs₁ i (hr.remainder_subset hi))).2⟩
      have hYdegree (v : α) : labeledPairDegree p₁ Y₁ v ≤ (C+1)*(a+1) := by
        have hmono : labeledPairDegree p₁ Y₁ v ≤
            labeledPairDegree p₁ (X.map Function.Embedding.inl ∪ R₁) v :=
          card_le_card (filter_subset_filter _ hr.remainder_subset)
        rw [labeledPairDegree_union p₁ hr.disjoint.symm,
          labeledPairDegree_map_preserving_support p p₁ Function.Embedding.inl hp] at hmono
        have hx := hda v
        have hR := hRdeg v
        nlinarith
      obtain ⟨r⟩ := ih Z.card hZlt α (ι ⊕ Fin m) p₁ Y₁ Z ((C+1)*(a+1))
        rfl hYsupport hYq hYdegree
      let r' := BoundedRefinement.prepend p₁ R₁ Y₁ H₁ hp hfresh hr hc hs₁ hZS
        (fun v => Nat.cast_le.mpr (hRdeg v)) r
      exact ⟨r'.enlarge (refinerPotential_step hC (by omega) (by simpa [hScard] using hZcard))⟩

end ExistenceOfSteinerSystems
