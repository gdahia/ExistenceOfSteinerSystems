/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Basic
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Labeled multigraphs and replacement of parallel edges

Edges carry distinct labels while their vertex supports may coincide. Replacing
each label by a private simple graph with the same divisibility signature
preserves divisibility. This is the algebra behind the fake-edge step of the
refiner construction.

## Main definitions

* `labeledPairDegree`: the degree counting edge labels, so parallel edges count separately.
* `IsLabeledPairDivisible`: the divisibility conditions for a graph with labeled edges.
* `HasPairEdgeSignature`: a simple graph with the same residue contribution as one edge.
* `IsLabeledPairRefiner`: a refiner whose divisibility and disjointness count edge labels.

## Main statements

* `IsLabeledPairRefiner.replace`: replacing parallel edges by private graphs of the same signature
  turns a labeled refiner into a pair refiner.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

/-- Degree counts edge labels, including parallel edges separately. -/
@[expose]
def labeledPairDegree (p : ι → Finset α) (E : Finset ι) (v : α) : ℕ :=
  (E.filter (v ∈ p ·)).card

/-- The divisibility conditions for a graph whose edges have distinct labels. -/
@[expose] def IsLabeledPairDivisible (k : ℕ) (p : ι → Finset α) (E : Finset ι) : Prop :=
  k.choose 2 ∣ E.card ∧ ∀ v, k - 1 ∣ labeledPairDegree p E v

/-- A simple graph has the same residue contribution as the labeled edge `e`. -/
structure HasPairEdgeSignature (k : ℕ) (e : Finset α) (F : Finset (Finset α)) : Prop where
  card : Nat.ModEq (k.choose 2) F.card 1
  degree : ∀ v, Nat.ModEq (k - 1) (Pseudorandom.degree F v) (if v ∈ e then 1 else 0)

lemma HasPairEdgeSignature.singleton (k : ℕ) (e : Finset α) :
    HasPairEdgeSignature k e {e} := by
  constructor
  · simp [Nat.ModEq]
  · intro v
    by_cases hv : v ∈ e <;> simp [Pseudorandom.degree, filter_singleton, hv, Nat.ModEq]

omit [DecidableEq ι] in
/-- Pairwise private graphs have exactly additive degrees. -/
private lemma degree_biUnion_eq (I : Finset ι) (G : ι → Finset (Finset α))
    (hG : (I : Set ι).PairwiseDisjoint G) (v : α) :
    Pseudorandom.degree (I.biUnion G) v = ∑ i ∈ I, Pseudorandom.degree (G i) v := by
  unfold Pseudorandom.degree
  have hfilter : (I.biUnion G).filter (v ∈ ·) = I.biUnion (fun i => (G i).filter (v ∈ ·)) := by
    ext e
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [hfilter]
  exact card_biUnion (fun i hi j hj hij => (hG hi hj hij).mono (filter_subset _ _)
    (filter_subset _ _))

omit [DecidableEq ι] in
/-- Replacement preserves the two divisibility conditions. -/
private theorem IsLabeledPairDivisible.replace {k : ℕ} {p : ι → Finset α} {E : Finset ι}
    (h : IsLabeledPairDivisible k p E) (G : ι → Finset (Finset α))
    (hG : (E : Set ι).PairwiseDisjoint G)
    (hsig : ∀ i ∈ E, HasPairEdgeSignature k (p i) (G i)) :
    IsPairDivisible k (E.biUnion G) := by
  constructor
  · have hm := Nat.ModEq.sum (fun i hi => (hsig i hi).card)
    have hc : (E.biUnion G).card = ∑ i ∈ E, (G i).card := card_biUnion hG
    rw [hc]
    apply Nat.modEq_zero_iff_dvd.mp
    exact hm.trans (by simpa using h.1.modEq_zero_nat)
  · intro v
    rw [degree_biUnion_eq E G hG v]
    have hm := Nat.ModEq.sum (fun i hi => (hsig i hi).degree v)
    apply Nat.modEq_zero_iff_dvd.mp
    exact hm.trans (by simpa only [← card_filter, labeledPairDegree] using (h.2 v).modEq_zero_nat)

omit [DecidableEq ι] in
/-- Disjoint sets of labels give disjoint graphs when all replacements are private. -/
private lemma biUnion_disjoint_of_label_disjoint (E : Finset ι) (G : ι → Finset κ)
    (hG : (E : Set ι).PairwiseDisjoint G) {Q T : Finset ι}
    (hQ : Q ⊆ E) (hT : T ⊆ E) (hQT : Disjoint Q T) :
    Disjoint (Q.biUnion G) (T.biUnion G) := by
  apply disjoint_left.mpr
  intro e heQ heT
  obtain ⟨i, hi, hei⟩ := mem_biUnion.mp heQ
  obtain ⟨j, hj, hej⟩ := mem_biUnion.mp heT
  have hij : i ≠ j := fun hij => disjoint_left.mp hQT (hij ▸ hi) hj
  exact disjoint_left.mp (hG (hQ hi) (hT hj) hij) hei hej

/-- A multigraph refiner has the same universal partition property as a simple
refiner, but divisibility and disjointness count edge labels. -/
structure IsLabeledPairRefiner (k : ℕ) (p : ι → Finset α) (R X : Finset ι)
    (H : Finset (Finset ι)) : Prop where
  disjoint : Disjoint R X
  divisible : ∀ Q ∈ H, IsLabeledPairDivisible k p Q
  subset : ∀ Q ∈ H, Q ⊆ X ∪ R
  refine : ∀ L ⊆ X, IsLabeledPairDivisible k p L →
    ∃ J ⊆ H, (J : Set (Finset ι)).PairwiseDisjoint id ∧ J.biUnion id = R ∪ L

/-- Finite unions of replaced label sets commute with taking a family union. -/
private lemma biUnion_image_biUnion (J : Finset (Finset ι)) (G : ι → Finset κ) :
    (J.image (fun Q => Q.biUnion G)).biUnion id = (J.biUnion id).biUnion G := by
  ext e
  simp only [mem_biUnion, mem_image, id_eq]
  aesop

omit [DecidableEq ι] in
/-- Injective support maps identify labeled and ordinary divisibility. -/
lemma labeledPairDivisible_iff_image {k : ℕ} (p : ι → Finset α) (E : Finset ι)
    (hp : Set.InjOn p E) : IsLabeledPairDivisible k p E ↔ IsPairDivisible k (E.image p) := by
  have hc : (E.image p).card = E.card := card_image_of_injOn hp
  have hd (v : α) : Pseudorandom.degree (E.image p) v = labeledPairDegree p E v := by
    unfold Pseudorandom.degree labeledPairDegree
    rw [filter_image]
    exact card_image_of_injOn (hp.mono (filter_subset _ _))
  simp only [IsLabeledPairDivisible, IsPairDivisible, hc, hd]

omit [DecidableEq ι] in
/-- Every simple subgraph of the supported input graph is the image of a
unique corresponding subset of input labels. -/
private lemma exists_labeled_subgraph (p : ι → Finset α) (X : Finset ι)
    {L : Finset (Finset α)} (hL : L ⊆ X.image p) :
    ∃ Q ⊆ X, Q.image p = L := by
  refine ⟨X.filter (p · ∈ L), filter_subset _ _, ?_⟩
  ext e
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hiL⟩, rfl⟩
    exact hiL
  · intro he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hL he)
    exact ⟨i, ⟨hi, he⟩, rfl⟩

/-- Replacing parallel edges by private graphs of the same signature turns a
labeled refiner into an ordinary pair refiner. Original input edges are kept. -/
theorem IsLabeledPairRefiner.replace {k : ℕ} {p : ι → Finset α} {R X : Finset ι}
    {H : Finset (Finset ι)} (h : IsLabeledPairRefiner k p R X H)
    (G : ι → Finset (Finset α)) (hG : ((X ∪ R : Finset ι) : Set ι).PairwiseDisjoint G)
    (hsig : ∀ i ∈ X ∪ R, HasPairEdgeSignature k (p i) (G i))
    (hX : ∀ i ∈ X, G i = {p i}) (hp : Set.InjOn p X) :
    IsPairRefiner k (R.biUnion G) (X.image p) (H.image (fun Q => Q.biUnion G)) := by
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
    have hQdiv : IsLabeledPairDivisible k p Q :=
      (labeledPairDivisible_iff_image p Q (hp.mono hQ)).mpr (hQL ▸ hdiv)
    obtain ⟨J, hJH, hJdisj, hJcover⟩ := h.refine Q hQ hQdiv
    refine ⟨J.image (fun P => P.biUnion G), image_subset_image hJH, ?_, ?_⟩
    · intro U hU V hV hUV
      obtain ⟨U, hUJ, rfl⟩ := mem_image.mp hU
      obtain ⟨V, hVJ, rfl⟩ := mem_image.mp hV
      have huv : U ≠ V := fun huv => hUV (congrArg (fun P => P.biUnion G) huv)
      exact biUnion_disjoint_of_label_disjoint (X ∪ R) G hG
        (h.subset U (hJH hUJ)) (h.subset V (hJH hVJ)) (hJdisj hUJ hVJ huv)
    · rw [biUnion_image_biUnion, hJcover, union_biUnion, himage Q hQ, hQL]

end ExistenceOfSteinerSystems
