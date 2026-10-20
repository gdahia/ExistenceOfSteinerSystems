/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliqueLoad
public import ExistenceOfDesigns.UniformSubsetCounting

/-! # Obstructions to adding a rooted partial clique -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- The new vertices of forbidden edges, grouped by the number of new vertices. -/
def edgeExtensions (E : Finset (Finset α)) (root : Finset α) (l : ℕ) : Finset (Finset α) :=
  (E.filter (fun e => (e \ root).card = l)).image (· \ root)

lemma edgeExtensions_subset {V root : Finset α} {r l : ℕ}
    {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard r) :
    edgeExtensions E root l ⊆ (V \ root).powersetCard l := by
  intro U hU
  obtain ⟨e, he, rfl⟩ := mem_image.mp hU
  obtain ⟨heE, hecard⟩ := mem_filter.mp he
  exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left root (mem_powersetCard.mp (hE heE)).1, hecard⟩

lemma card_edgeExtensions_le (V root : Finset α) (r l D : ℕ)
    (E : Finset (Finset α)) (hE : E ⊆ V.powersetCard r) (hroot : root ⊆ V)
    (hl : 1 ≤ l) (hlr : l ≤ r)
    (hD : ∀ s ⊆ V, s.card = r - 1 → subsetDegree E s ≤ D) :
    (edgeExtensions E root l).card ≤
      root.card.choose (r-l) * (V.card^(l-1) * D) := by
  have hcover : E.filter (fun e => (e \ root).card = l) ⊆
      (root.powersetCard (r-l)).biUnion (fun J => E.filter (J ⊆ ·)) := by
    intro e he
    obtain ⟨heE, hecard⟩ := mem_filter.mp he
    have hec := (mem_powersetCard.mp (hE heE)).2
    have hsum := card_inter_add_card_sdiff e root
    refine mem_biUnion.mpr ⟨e ∩ root,
      mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩,
      mem_filter.mpr ⟨heE, inter_subset_left⟩⟩
  calc
    _ ≤ (E.filter (fun e => (e \ root).card = l)).card := card_image_le
    _ ≤ ((root.powersetCard (r-l)).biUnion (fun J => E.filter (J ⊆ ·))).card :=
      card_le_card hcover
    _ ≤ ∑ J ∈ root.powersetCard (r-l), (E.filter (J ⊆ ·)).card := card_biUnion_le
    _ ≤ ∑ _J ∈ root.powersetCard (r-l), V.card^(l-1) * D := by
      apply sum_le_sum
      intro J hJ
      obtain ⟨hJroot, hJcard⟩ := mem_powersetCard.mp hJ
      have hb := labeled_subset_degree_le_pow V E id (r-1) D
        (fun e he => (mem_powersetCard.mp (hE he)).1)
        (fun e he => by simpa only [id_eq, (mem_powersetCard.mp (hE he)).2] using Nat.sub_le r 1)
        (fun s hs hsc => hD s hs hsc) J (hJroot.trans hroot) (by omega)
      simpa only [id_eq, hJcard, show r - 1 - (r-l) = l-1 by omega] using hb
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard]

/-- Candidate fresh subsets that would exceed a mixed-incidence capacity. -/
def saturatedExtensions (V root : Finset α) (I : Finset ι)
    (roots fresh : ι → Finset α) (d l T : ℕ) : Finset (Finset α) :=
  ((V \ root).powersetCard l).filter (fun U =>
    ∃ J ∈ root.powersetCard (d-l), T ≤ mixedDegree I roots fresh J U)

omit [DecidableEq ι] in
lemma card_saturatedExtensions_mul_le (V root : Finset α) (I : Finset ι)
    (roots fresh : ι → Finset α) (d l N T D : ℕ)
    (hroot : root ⊆ V) (hl : l ≤ d)
    (hroots : ∀ i ∈ I, roots i ⊆ V) (hrootsize : ∀ i ∈ I, d ≤ (roots i).card)
    (hfresh : ∀ i ∈ I, fresh i ⊆ V) (hfreshsize : ∀ i ∈ I, (fresh i).card ≤ N)
    (hD : ∀ s ⊆ V, s.card = d → (I.filter (fun i => s ⊆ roots i)).card ≤ D) :
    (saturatedExtensions V root I roots fresh d l T).card * T ≤
      root.card.choose (d-l) * ((V.card^l * D) * N.choose l) := by
  classical
  let bad := fun J => (V.powersetCard l).filter (fun U => T ≤ mixedDegree I roots fresh J U)
  have hcover : saturatedExtensions V root I roots fresh d l T ⊆
      (root.powersetCard (d-l)).biUnion bad := by
    intro U hU
    obtain ⟨hUV, J, hJ, hsat⟩ := mem_filter.mp hU
    obtain ⟨hUV, hUl⟩ := mem_powersetCard.mp hUV
    exact mem_biUnion.mpr ⟨J, hJ, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hUV.trans sdiff_subset, hUl⟩, hsat⟩⟩
  calc
    _ ≤ ((root.powersetCard (d-l)).biUnion bad).card * T :=
      Nat.mul_le_mul_right T (card_le_card hcover)
    _ ≤ (∑ J ∈ root.powersetCard (d-l), (bad J).card) * T :=
      Nat.mul_le_mul_right T card_biUnion_le
    _ = ∑ J ∈ root.powersetCard (d-l), (bad J).card * T := sum_mul ..
    _ ≤ ∑ _J ∈ root.powersetCard (d-l), (V.card^l * D) * N.choose l := by
      apply sum_le_sum
      intro J hJ
      obtain ⟨hJroot, hJcard⟩ := mem_powersetCard.mp hJ
      have hb := labeled_subset_degree_le_pow V I roots d D hroots hrootsize hD
        J (hJroot.trans hroot) (by omega)
      have hb' : (I.filter (fun i => J ⊆ roots i)).card ≤ V.card^l * D := by
        simpa only [hJcard, show d - (d-l) = l by omega] using hb
      exact (card_saturated_mixedDegree_mul_le V I roots fresh l N T hfresh hfreshsize J).trans
        (Nat.mul_le_mul_right _ hb')
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard]

end ExistenceOfDesigns.Uniform
