/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerComponentMap
public import ExistenceOfDesigns.UniformRefinerDegree

/-! # Degree bounds after independent component permutations -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

omit [DecidableEq ι] in
lemma labeledSubsetDegree_congr_on {p q : ι → Finset α} (E : Finset ι)
    (hp : ∀ a ∈ E, p a = q a) (s : Finset α) :
    labeledSubsetDegree p E s = labeledSubsetDegree q E s := by
  unfold labeledSubsetDegree
  congr 1
  exact filter_congr (fun a ha => by rw [hp a ha])

omit [DecidableEq α] in
lemma subset_map_equiv_iff (s t : Finset α) (f : Equiv.Perm α) :
    s ⊆ t.map f.toEmbedding ↔ s.map f.symm.toEmbedding ⊆ t := by
  constructor
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    exact mem_map_equiv.mp (h hu)
  · intro h v hv
    rw [mem_map_equiv]
    exact h (mem_map.mpr ⟨v, hv, rfl⟩)

omit [DecidableEq τ] in
lemma component_reserve_degree_le (p : ι → Finset α) (I : Finset τ)
    (R : τ → Finset ι) (f : τ → Equiv.Perm α)
    (H : τ → Finset (Finset ι)) (root : τ → Finset ι → Finset α) (K : ℕ)
    (hprivate : (I : Set τ).PairwiseDisjoint R)
    (hbound : ∀ i ∈ I, ∀ s, labeledSubsetDegree p (R i) s ≤
      K * ((H i).filter (fun Q => s ⊆ root i Q)).card) (s : Finset α) :
    labeledSubsetDegree (componentVertexSupport p I R f) (I.biUnion R) s ≤
      K * ∑ i ∈ I, ((H i).filter (fun Q => s ⊆ (root i Q).map (f i).toEmbedding)).card := by
  classical
  apply (labeledSubsetDegree_biUnion_le _ _ _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [labeledSubsetDegree_congr_on (R i)
    (fun a ha => componentVertexSupport_reserve p I R f hprivate hi ha) s]
  have hdeg := labeledSubsetDegree_map_vertices p (R i) (f i).toEmbedding
    (s.map (f i).symm.toEmbedding)
  have hcancel : (s.map (f i).symm.toEmbedding).map (f i).toEmbedding = s := by
    simpa using map_equiv_symm_cancel (f i).symm s
  rw [hcancel] at hdeg
  rw [hdeg]
  have hb := hbound i hi (s.map (f i).symm.toEmbedding)
  convert hb using 2
  congr 1
  exact filter_congr (fun Q _ => subset_map_equiv_iff s (root i Q) (f i))

omit [DecidableEq τ] in
lemma component_family_degree_le (p : ι → Finset α) (I : Finset τ)
    (R : τ → Finset ι) (f : τ → Equiv.Perm α) (X : Finset ι) (inputs : τ → Finset ι)
    (H : τ → Finset (Finset ι))
    (hnew : Disjoint (I.biUnion R) X) (hprivate : (I : Set τ).PairwiseDisjoint R)
    (hinput : ∀ i ∈ I, inputs i ⊆ X)
    (hfix : ∀ i ∈ I, ∀ a ∈ inputs i, (p a).map (f i).toEmbedding = p a)
    (hsub : ∀ i ∈ I, ∀ Q ∈ H i, Q ⊆ inputs i ∪ R i) (s : Finset α) :
    refinementSubsetDegree (componentVertexSupport p I R f) (I.biUnion H) s ≤
      ∑ i ∈ I, ((H i).filter (fun Q => s ⊆ (Q.biUnion p).map (f i).toEmbedding)).card := by
  classical
  unfold refinementSubsetDegree
  rw [filter_biUnion]
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i hi
  apply le_of_eq
  congr 1
  apply filter_congr
  intro Q hQ
  rw [componentVertexSupport_piece p I R f X inputs hnew hprivate hinput hfix hi (hsub i hi Q hQ)]

end ExistenceOfDesigns.Uniform
