/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerAssembly
public import ExistenceOfDesigns.RefinerMultigraph
public import Mathlib.Algebra.BigOperators.ModEq

/-!
# Labeled multigraphs and replacement of parallel edges

Edges carry distinct labels while their vertex supports may coincide. Replacing
each label by a private simple graph with the same divisibility signature
preserves divisibility. This is the algebra behind the fake-edge step of the
refiner construction.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

/-- Count labels whose supports contain the given vertex set. -/
def labeledSubsetDegree (p : ι → Finset α) (E : Finset ι) (s : Finset α) : ℕ :=
  (E.filter (s ⊆ p ·)).card

/-- All design divisibility conditions, with parallel edges counted separately. -/
def IsLabeledDivisible (r k : ℕ) (p : ι → Finset α) (E : Finset ι) : Prop :=
  ∀ s : Finset α, s.card < r →
    (k - s.card).choose (r - s.card) ∣ labeledSubsetDegree p E s

/-- A replacement has the same residue contribution as its root edge. -/
structure HasEdgeSignature (r k : ℕ) (e : Finset α)
    (F : Finset (Finset α)) : Prop where
  degree : ∀ s : Finset α, s.card < r →
    Nat.ModEq ((k - s.card).choose (r - s.card)) (subsetDegree F s)
      (if s ⊆ e then 1 else 0)

lemma HasEdgeSignature.singleton (r k : ℕ) (e : Finset α) :
    HasEdgeSignature r k e {e} := by
  constructor
  intro s hs
  by_cases hse : s ⊆ e <;> simp [subsetDegree, filter_singleton, hse, Nat.ModEq]

omit [DecidableEq ι] in
/-- Private graphs have additive degrees at every set of vertices. -/
lemma subsetDegree_biUnion_eq (I : Finset ι) (G : ι → Finset (Finset α))
    (hG : (I : Set ι).PairwiseDisjoint G) (s : Finset α) :
    subsetDegree (I.biUnion G) s = ∑ i ∈ I, subsetDegree (G i) s := by
  unfold subsetDegree
  rw [filter_biUnion]
  exact card_biUnion (fun i hi j hj hij =>
    (hG hi hj hij).mono (filter_subset _ _) (filter_subset _ _))

omit [DecidableEq ι] in
/-- Replacing labels by private graphs preserves every divisibility condition. -/
theorem IsLabeledDivisible.replace {r k : ℕ} {p : ι → Finset α} {E : Finset ι}
    (h : IsLabeledDivisible r k p E) (G : ι → Finset (Finset α))
    (hG : (E : Set ι).PairwiseDisjoint G)
    (hsig : ∀ i ∈ E, HasEdgeSignature r k (p i) (G i)) :
    IsDivisible r k (E.biUnion G) := by
  intro s hs
  rw [subsetDegree_biUnion_eq E G hG s]
  have hm := Nat.ModEq.sum (fun i hi => (hsig i hi).degree s hs)
  apply Nat.modEq_zero_iff_dvd.mp
  exact hm.trans (by simpa only [← card_filter, labeledSubsetDegree] using
    (h s hs).modEq_zero_nat)

/-- A multigraph refiner has the same universal partition property as a simple
refiner, but divisibility and disjointness count edge labels. -/
structure IsLabeledRefiner (r k : ℕ) (p : ι → Finset α) (R X : Finset ι)
    (H : Finset (Finset ι)) : Prop where
  disjoint : Disjoint R X
  divisible : ∀ Q ∈ H, IsLabeledDivisible r k p Q
  subset : ∀ Q ∈ H, Q ⊆ X ∪ R
  refine : ∀ L ⊆ X, IsLabeledDivisible r k p L →
    ∃ J ⊆ H, (J : Set (Finset ι)).PairwiseDisjoint id ∧ J.biUnion id = R ∪ L

omit [DecidableEq ι] in
/-- Injective support maps identify labeled and ordinary divisibility. -/
lemma labeledDivisible_iff_image {r k : ℕ} (p : ι → Finset α) (E : Finset ι)
    (hp : Set.InjOn p E) : IsLabeledDivisible r k p E ↔ IsDivisible r k (E.image p) := by
  have hd (s : Finset α) : subsetDegree (E.image p) s = labeledSubsetDegree p E s := by
    unfold subsetDegree labeledSubsetDegree
    rw [filter_image]
    exact card_image_of_injOn (hp.mono (filter_subset _ _))
  simp only [IsLabeledDivisible, IsDivisible, hd]

/-- Replacing parallel edges by private graphs of the same signature turns a
labeled refiner into an ordinary pair refiner. Original input edges are kept. -/
theorem IsLabeledRefiner.replace {r k : ℕ} {p : ι → Finset α} {R X : Finset ι}
    {H : Finset (Finset ι)} (h : IsLabeledRefiner r k p R X H)
    (G : ι → Finset (Finset α)) (hG : ((X ∪ R : Finset ι) : Set ι).PairwiseDisjoint G)
    (hsig : ∀ i ∈ X ∪ R, HasEdgeSignature r k (p i) (G i))
    (hX : ∀ i ∈ X, G i = {p i}) (hp : Set.InjOn p X) :
    IsRefiner r k (R.biUnion G) (X.image p) (H.image (fun Q => Q.biUnion G)) := by
  have himage (Q : Finset ι) (hQ : Q ⊆ X) : Q.biUnion G = Q.image p := by
    ext e
    simp only [mem_biUnion, mem_image]
    constructor
    · rintro ⟨i, hi, hei⟩
      rw [hX i (hQ hi), mem_singleton] at hei
      exact ⟨i, hi, hei.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by rw [hX i (hQ hi)]; exact mem_singleton_self _⟩
  constructor
  · rw [← himage X Subset.rfl]
    exact biUnion_disjoint_of_label_disjoint (X ∪ R) G hG
      subset_union_right subset_union_left h.disjoint
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    exact (h.divisible Q hQH).replace G
      (fun i hi j hj hij => hG (h.subset Q hQH hi) (h.subset Q hQH hj) hij)
      (fun i hi => hsig i (h.subset Q hQH hi))
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    rcases mem_union.mp (h.subset Q hQH hi) with hiX | hiR
    · apply mem_union_left
      rw [hX i hiX, mem_singleton] at hei
      exact mem_image.mpr ⟨i, hiX, hei.symm⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hiR, hei⟩)
  · intro L hL hdiv
    obtain ⟨Q, hQ, hQL⟩ := exists_labeled_subgraph p X hL
    have hQdiv : IsLabeledDivisible r k p Q :=
      (labeledDivisible_iff_image p Q (hp.mono hQ)).mpr (hQL ▸ hdiv)
    obtain ⟨J, hJH, hJdisj, hJcover⟩ := h.refine Q hQ hQdiv
    refine ⟨J.image (fun P => P.biUnion G), image_subset_image hJH, ?_, ?_⟩
    · intro U hU V hV hUV
      obtain ⟨U, hUJ, rfl⟩ := mem_image.mp hU
      obtain ⟨V, hVJ, rfl⟩ := mem_image.mp hV
      have huv : U ≠ V := fun huv => hUV (congrArg (fun P => P.biUnion G) huv)
      exact biUnion_disjoint_of_label_disjoint (X ∪ R) G hG
        (h.subset U (hJH hUJ)) (h.subset V (hJH hVJ)) (hJdisj hUJ hVJ huv)
    · rw [biUnion_image_biUnion, hJcover, union_biUnion, himage Q hQ, hQL]

end ExistenceOfDesigns.Uniform
