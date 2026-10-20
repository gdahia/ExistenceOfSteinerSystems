/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerCap
public import ExistenceOfDesigns.UniformRefinerDegree

/-! # Degree, multiplicity, and pool bounds for the final cap -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma HasSupportMultiplicity.subgraph {p : ι → Finset α} {E F : Finset ι} {M : ℕ}
    (h : HasSupportMultiplicity p F M) (hEF : E ⊆ F) : HasSupportMultiplicity p E M := by
  intro e
  exact (card_le_card (filter_subset_filter _ hEF)).trans (h e)

omit [DecidableEq ι] in
lemma multiplicityReserve_multiplicity {p : ι → Finset α} {X : Finset ι} {M : ℕ}
    (h : HasSupportMultiplicity p X M) (q : ℕ) :
    HasSupportMultiplicity (multiplicitySupport p q) (multiplicityReserve X q) (q * M) := by
  classical
  intro e
  unfold multiplicityReserve
  rw [filter_map, card_map, product_eq_sprod]
  have hf : (X ×ˢ (univ : Finset (Fin q))).filter
      ((fun a => multiplicitySupport p q a = e) ∘ Function.Embedding.inr) =
      (X.filter (p · = e)) ×ˢ (univ : Finset (Fin q)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, hp⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp ha).1, hp⟩,
        (mem_product.mp ha).2⟩
    · intro ha
      obtain ⟨ha, hb⟩ := mem_product.mp ha
      obtain ⟨ha, hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hp⟩
  rw [hf, card_product, card_univ, Fintype.card_fin]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_left q (h e)

lemma capped_reserve_multiplicity {p : ι → Finset α} {R X Y : Finset ι} {μ M : ℕ}
    (hX : HasSupportMultiplicity p X μ) (hR : HasSupportMultiplicity p R M)
    (hY : Y ⊆ X ∪ R) (q : ℕ) :
    HasSupportMultiplicity (multiplicitySupport p q)
      (R.map Function.Embedding.inl ∪ multiplicityReserve Y q) (M + q * (μ + M)) :=
  (hR.map_labels (multiplicitySupport p q) Function.Embedding.inl (fun _ => rfl)).union
    (multiplicityReserve_multiplicity ((hX.union hR).subgraph hY) q)

lemma capped_reserve_degree (p : ι → Finset α) (R Y : Finset ι) (q : ℕ) (s : Finset α) :
    labeledSubsetDegree (multiplicitySupport p q)
      (R.map Function.Embedding.inl ∪ multiplicityReserve Y q) s =
        labeledSubsetDegree p R s + q * labeledSubsetDegree p Y s := by
  rw [labeledSubsetDegree_union _ (multiplicityReserve_disjoint_old Y R q).symm,
    labeledSubsetDegree_map_preserving_support p (multiplicitySupport p q)
      Function.Embedding.inl (fun _ => rfl), degree_multiplicityReserve]

lemma capped_reserve_degree_le {p : ι → Finset α} {R X Y : Finset ι}
    (hRX : Disjoint R X) (hY : Y ⊆ X ∪ R) (q : ℕ) (s : Finset α) :
    labeledSubsetDegree (multiplicitySupport p q)
      (R.map Function.Embedding.inl ∪ multiplicityReserve Y q) s ≤
        (q + 1) * labeledSubsetDegree p R s + q * labeledSubsetDegree p X s := by
  rw [capped_reserve_degree]
  have hle := labeledSubsetDegree_mono p hY s
  rw [labeledSubsetDegree_union p hRX.symm] at hle
  calc
    _ ≤ labeledSubsetDegree p R s + q *
        (labeledSubsetDegree p X s + labeledSubsetDegree p R s) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left q hle) _
    _ = _ := by ring

lemma capped_family_degree_le {p : ι → Finset α} {R X Y : Finset ι}
    (hRX : Disjoint R X) (hY : Y ⊆ X ∪ R) (q B : ℕ)
    (H : Finset (Finset ι)) (J : Finset (Finset (MultiplicityLabel ι q)))
    (hJ : ∀ s, refinementSubsetDegree (multiplicitySupport p q) J s ≤
      B * labeledSubsetDegree p Y s) (s : Finset α) :
    refinementSubsetDegree (multiplicitySupport p q)
      (H.map (mapEmbedding Function.Embedding.inl).toEmbedding ∪ J) s ≤
      refinementSubsetDegree p H s + B *
        (labeledSubsetDegree p X s + labeledSubsetDegree p R s) := by
  apply (refinementSubsetDegree_union_le _ _ _ _).trans
  rw [refinementSubsetDegree_map_labels p (multiplicitySupport p q)
    Function.Embedding.inl (fun _ => rfl)]
  have hle := labeledSubsetDegree_mono p hY s
  rw [labeledSubsetDegree_union p hRX.symm] at hle
  exact Nat.add_le_add_left ((hJ s).trans (Nat.mul_le_mul_left _ hle)) _

lemma flat_edge_meets_pool {r i : ℕ} (hi : i < r) {e Z : Finset α}
    (he : e.card = r) (hflat : (e \ Z).card ≤ i) : (e ∩ Z).Nonempty := by
  by_contra hnone
  have hdis : Disjoint e Z := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp hnone)
  rw [sdiff_eq_left.mpr hdis, he] at hflat
  omega

end ExistenceOfDesigns.Uniform
