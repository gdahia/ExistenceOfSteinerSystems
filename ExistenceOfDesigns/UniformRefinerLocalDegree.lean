/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerDegree
public import ExistenceOfDesigns.UniformRefinerLocalBounds

/-! # Codegree cost of a local refiner reserve -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma localRefinerReserve_subset_all_pieces (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (H J₀ : Finset (Finset ι)) (hJ : J₀ ⊆ H) :
    localRefinerReserve r M S t H J₀ ⊆
      H.biUnion (fun Q => univ.biUnion (fun j : Fin (M + 1) => localRefinerPiece r M S t Q j)) := by
  intro a ha
  rcases mem_union.mp ha with hbase | hlast
  · cases a with
    | inl i => exact False.elim (inl_notMem_localRefinerBase _ _ _ hbase)
    | inr a =>
      obtain ⟨haux, hj⟩ := (inr_mem_localRefinerBase _ _ _ _).mp hbase
      obtain ⟨hQ, he⟩ := (mem_localRefinerAuxiliary _ _ _ _ _ _).mp haux
      exact mem_biUnion.mpr ⟨a.1.1, hQ, mem_biUnion.mpr ⟨a.2, mem_univ _,
        (inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mpr ⟨he, rfl, rfl⟩⟩⟩
  · obtain ⟨Q, hQ, haQ⟩ := mem_biUnion.mp hlast
    exact mem_biUnion.mpr ⟨Q, hJ hQ, mem_biUnion.mpr ⟨Fin.last M, mem_univ _, haQ⟩⟩

/-- Every reserve codegree is at most a fixed factor times the incidence of
its lower clique family on the corresponding extended roots. -/
lemma localRefinerReserve_degree_le {r k M : ℕ} (S : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (hSr : S.card ≤ r) (hSk : S.card ≤ k)
    (hclique : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (hSt : ∀ Q ∈ H, Disjoint S (t Q)) (hJ : J₀ ⊆ H) (s : Finset α) :
    labeledSubsetDegree (localRefinerSupport S p M) (localRefinerReserve r M S t H J₀) s ≤
      ((M + 1) * k.choose r) * (H.filter (fun Q => s ⊆ S ∪ t Q)).card := by
  apply (labeledSubsetDegree_mono _ (localRefinerReserve_subset_all_pieces r M S t H J₀ hJ) s).trans
  apply labeledSubsetDegree_biUnion_root_bound _ H _ (fun Q => S ∪ t Q) _
  · intro Q hQ
    calc
      _ ≤ ∑ j : Fin (M + 1), (localRefinerPiece r M S t Q j).card := card_biUnion_le
      _ = (M + 1) * k.choose r := by
        have hcard (j : Fin (M + 1)) : (localRefinerPiece r M S t Q j).card = k.choose r :=
          (localRefinerPiece_clique S p t Q hSr hSk (hSt Q hQ) (hclique Q hQ) j).card_labels
        simp only [hcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro Q hQ a ha
    obtain ⟨j, hj, haj⟩ := mem_biUnion.mp ha
    exact (localRefinerPiece_clique S p t Q hSr hSk (hSt Q hQ) (hclique Q hQ) j).support_subset
      a haj

lemma localRefinerRemainder_center_degree_zero (r M : ℕ) (S : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (s : Finset α) (hSs : S ⊆ s) :
    labeledSubsetDegree (localRefinerSupport S p M) (localRefinerRemainder r M S p t H J₀) s =
      0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro a ha hsa
  exact (mem_filter.mp ha).2 (hSs.trans hsa)

end ExistenceOfDesigns.Uniform
