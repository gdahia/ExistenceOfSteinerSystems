/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.RefinerMultiplicityGlobalLabels
public import ExistenceOfDesigns.UniformRefinerLabelMap

/-! # Private reserve labels for global multiplicity reduction -/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma degree_multiplicityInput (p : ι → Finset α) (X : Finset ι) (q : ℕ) (v : Finset α) :
    labeledSubsetDegree (multiplicitySupport p q) (multiplicityInput X q) v =
      labeledSubsetDegree p X v := by
  exact labeledSubsetDegree_map_preserving_support p (multiplicitySupport p q)
    Function.Embedding.inl (fun _ => rfl) X v

omit [DecidableEq ι] in
lemma degree_multiplicityReserve (p : ι → Finset α) (X : Finset ι) (q : ℕ) (v : Finset α) :
    labeledSubsetDegree (multiplicitySupport p q) (multiplicityReserve X q) v =
      q * labeledSubsetDegree p X v := by
  unfold labeledSubsetDegree multiplicityReserve
  rw [filter_map, card_map]
  simp only [Function.comp_apply, Function.Embedding.inr_apply]
  have hf : (X.product (univ : Finset (Fin q))).filter
      (fun j => v ⊆ multiplicitySupport p q (Sum.inr j)) =
        (X.filter (fun i => v ⊆ p i)).product univ := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjX, hjv⟩ := mem_filter.mp hj
      apply mem_product.mpr
      exact ⟨mem_filter.mpr ⟨(mem_product.mp hjX).1, hjv⟩, mem_univ _⟩
    · intro hj
      obtain ⟨hjX, _⟩ := mem_product.mp hj
      obtain ⟨hiX, hiv⟩ := mem_filter.mp hjX
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hiX, mem_univ _⟩, hiv⟩
  rw [hf, product_eq_sprod, card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_comm _ _

lemma degree_multiplicityTotal (p : ι → Finset α) (X : Finset ι) (q : ℕ) (v : Finset α) :
    labeledSubsetDegree (multiplicitySupport p q)
      (multiplicityInput X q ∪ multiplicityReserve X q) v =
        (q + 1) * labeledSubsetDegree p X v := by
  rw [labeledSubsetDegree_union _ (multiplicityInput_disjoint_reserve X q),
    degree_multiplicityInput, degree_multiplicityReserve]
  ring

end ExistenceOfDesigns.Uniform

namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- For packets of parallel edges, support incidence is controlled by label
participation times the original subset degree. -/
lemma parallel_family_subset_incidence_le (p : ι → Finset α)
    (H : Finset (Finset ι)) (E : Finset ι) (B : ℕ)
    (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hpart : ∀ i ∈ E, (H.filter (i ∈ ·)).card ≤ B)
    (hne : ∀ Q ∈ H, Q.Nonempty)
    (hparallel : ∀ Q ∈ H, ∀ i ∈ Q, ∀ j ∈ Q, p i = p j)
    (s : Finset α) :
    (H.filter (fun Q => s ⊆ Q.biUnion p)).card ≤ B * labeledSubsetDegree p E s := by
  have hcover : H.filter (fun Q => s ⊆ Q.biUnion p) ⊆
      (E.filter (fun i => s ⊆ p i)).biUnion (fun i => H.filter (i ∈ ·)) := by
    intro Q hQ
    obtain ⟨hQH, hsQ⟩ := mem_filter.mp hQ
    obtain ⟨i, hiQ⟩ := hne Q hQH
    have hs : s ⊆ p i := by
      intro v hv
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp (hsQ hv)
      rw [hparallel Q hQH j hj i hiQ] at hvj
      exact hvj
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hsub Q hQH hiQ, hs⟩,
      mem_filter.mpr ⟨hQH, hiQ⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ i ∈ E.filter (fun i => s ⊆ p i), (H.filter (i ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ E.filter (fun i => s ⊆ p i), B :=
      sum_le_sum (fun i hi => hpart i (mem_filter.mp hi).1)
    _ = _ := by simp [labeledSubsetDegree, Nat.mul_comm]

end ExistenceOfDesigns.Uniform
