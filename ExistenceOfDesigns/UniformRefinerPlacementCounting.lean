/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformSubsetCounting

/-! # Center and compatible-piece counts for shared-pool placement -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

lemma placement_center_count_le (V : Finset α) (I : Finset (Finset α)) (i : ℕ)
    (hI : I ⊆ V.powersetCard i) (J : Finset α) (hJV : J ⊆ V) (hJi : J.card ≤ i) :
    (I.filter (J ⊆ ·)).card ≤ V.card ^ (i - J.card) := by
  have h := labeled_subset_degree_le_pow V I id i 1
    (fun S hS => (mem_powersetCard.mp (hI hS)).1)
    (fun S hS => (mem_powersetCard.mp (hI hS)).2.ge)
    (fun T hTV hTi => ?_) J hJV hJi
  · simpa using h
  · apply (card_le_card (show I.filter (fun S => T ⊆ id S) ⊆ {T} from ?_)).trans
      (by simp)
    intro S hS
    obtain ⟨hSI, hTS⟩ := mem_filter.mp hS
    exact mem_singleton.mpr (eq_of_subset_of_card_le hTS
      (by simp only [id_eq, (mem_powersetCard.mp (hI hSI)).2, hTi, le_refl])).symm

omit [DecidableEq κ] in
/-- In the extremal old-vertex case, each eligible center is determined by
an input support. Hence the input codegree controls the number of centers. -/
lemma placement_input_center_count_le (V : Finset α) (I : Finset (Finset α))
    (X : Finset κ) (p : κ → Finset α) (d D : ℕ)
    (hpV : ∀ e ∈ X, p e ⊆ V) (hsize : ∀ e ∈ X, d ≤ (p e).card)
    (hD : ∀ T ⊆ V, T.card = d → (X.filter (fun e => T ⊆ p e)).card ≤ D)
    (A J : Finset α) (hAJV : A ∪ J ⊆ V) (hAJ : (A ∪ J).card ≤ d)
    (hdisj : ∀ S ∈ I, Disjoint S A) :
    (I.filter (fun S => J ⊆ S ∧ ∃ e ∈ X, p e = S ∪ A)).card ≤
      V.card ^ (d - (A ∪ J).card) * D := by
  classical
  have hcover : I.filter (fun S => J ⊆ S ∧ ∃ e ∈ X, p e = S ∪ A) ⊆
      (X.filter (fun e => A ∪ J ⊆ p e)).image (fun e => p e \ A) := by
    intro S hS
    obtain ⟨hSI, hJS, e, heX, he⟩ := mem_filter.mp hS
    apply mem_image.mpr
    refine ⟨e, mem_filter.mpr ⟨heX, ?_⟩, ?_⟩
    · rw [he]
      exact union_subset subset_union_right (hJS.trans subset_union_left)
    · rw [he, union_sdiff_right]
      exact sdiff_eq_self_of_disjoint (hdisj S hSI)
  exact (card_le_card hcover).trans (card_image_le.trans
    (labeled_subset_degree_le_pow V X p d D hpV hsize hD (A ∪ J) hAJV hAJ))

omit [DecidableEq κ] in
lemma placement_compatible_piece_count_le (V S A J : Finset α) (E : Finset κ)
    (t : κ → Finset α) (d D : ℕ)
    (htV : ∀ q ∈ E, t q ⊆ V) (hsize : ∀ q ∈ E, d ≤ (t q).card)
    (hD : ∀ U ⊆ V, U.card = d → (E.filter (fun q => U ⊆ t q)).card ≤ D)
    (hAS : Disjoint A S) (hAV : A ⊆ V) (hAd : A.card ≤ d) :
    (E.filter (fun q => J ∪ A ⊆ S ∪ t q)).card ≤ V.card ^ (d - A.card) * D := by
  classical
  have hsub : E.filter (fun q => J ∪ A ⊆ S ∪ t q) ⊆
      E.filter (fun q => A ⊆ t q) := by
    intro q hq
    obtain ⟨hqE, hq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqE, fun x hx => ?_⟩
    rcases mem_union.mp (hq (mem_union_right J hx)) with hxS | hxt
    · exact False.elim (disjoint_left.mp hAS hx hxS)
    · exact hxt
  exact (card_le_card hsub).trans
    (labeled_subset_degree_le_pow V E t d D htV hsize hD A hAV hAd)

end ExistenceOfDesigns.Uniform
