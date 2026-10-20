/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFractionalCorrection
public import ExistenceOfDesigns.UniformCliqueDeletion
public import ExistenceOfDesigns.ReserveCovering

/-!
# Fractional clique decompositions indexed by larger templates

Keep each occurrence of a `k`-clique inside a `(k + r)`-clique as a separate
index. This allows the exact local corrections to be applied directly, without
regrouping repeated underlying cliques.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset Pseudorandom

variable {α : Type} [DecidableEq α]

/-- Pairs of a template and a distinguished edge in that template. -/
abbrev TemplateIndices (r : ℕ) (𝒯 : Finset (Finset α)) :=
  (T : 𝒯) × ↥(T.val.powersetCard r)

/-- The template edges remaining after removing the distinguished pair of vertices. -/
def templateLabel (r : ℕ) (𝒯 : Finset (Finset α)) (i : TemplateIndices r 𝒯) :
    Finset (Finset α) := (i.1.val \ i.2.val).powersetCard r

lemma templateLabel_uniform {𝒯 : Finset (Finset α)} {r k : ℕ}
    (h𝒯 : ∀ T ∈ 𝒯, T.card = k + r) (i : TemplateIndices r 𝒯) :
    (templateLabel r 𝒯 i).card = k.choose r := by
  have hsub := (mem_powersetCard.mp i.2.property).1
  have hcard := (mem_powersetCard.mp i.2.property).2
  unfold templateLabel
  rw [card_powersetCard, card_sdiff_of_subset hsub, h𝒯 _ i.1.property, hcard, Nat.add_sub_cancel]

lemma r_filter_complement (r : ℕ) (T g : Finset α) :
    (T.powersetCard r).filter (fun f => g ⊆ T \ f) =
      if g ⊆ T then (T \ g).powersetCard r else ∅ := by
  by_cases hg : g ⊆ T
  · rw [ite_eq_left hg]
    ext f
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    constructor
    · exact fun h => ⟨⟨h.1.1, h.2.2.symm⟩, h.1.2⟩
    · exact fun h => ⟨⟨h.1.1, h.2⟩, hg, h.1.2.symm⟩
  · rw [ite_eq_right hg]
    apply filter_eq_empty_iff.mpr
    intro f _ hgf
    exact hg (hgf.trans sdiff_subset)

/-- Rewrite an indexed incidence sum as a sum over containing templates and
the omitted `r`-sets disjoint from the prescribed `r`-set. -/
lemma sum_template_incidence (r : ℕ) (𝒯 : Finset (Finset α))
    (w : Finset α → Finset α → ℝ) {g : Finset α} (hg : g.card = r) :
    (∑ i : TemplateIndices r 𝒯, if g ∈ templateLabel r 𝒯 i then w i.1.val i.2.val else 0) =
      ∑ T ∈ 𝒯.filter (g ⊆ ·), ∑ f ∈ (T \ g).powersetCard r, w T f := by
  rw [Fintype.sum_sigma]
  change (∑ T : 𝒯, ∑ f : ↥(T.val.powersetCard r),
    if g ∈ (T.val \ f.val).powersetCard r then w T.val f.val else 0) = _
  have hinner (T : 𝒯) :
      (∑ f : ↥(T.val.powersetCard r),
        if g ∈ (T.val \ f.val).powersetCard r then w T.val f.val else 0) =
      ∑ f ∈ T.val.powersetCard r, if g ∈ (T.val \ f).powersetCard r then w T.val f else 0 :=
    Finset.sum_coe_sort (T.val.powersetCard r)
      (fun f => if g ∈ (T.val \ f).powersetCard r then w T.val f else 0)
  simp_rw [hinner]
  rw [Finset.sum_coe_sort 𝒯
    (fun T => ∑ f ∈ T.powersetCard r, if g ∈ (T \ f).powersetCard r then w T f else 0)]
  rw [sum_filter]
  apply sum_congr rfl
  intro T _
  simp only [mem_powersetCard, hg, and_true]
  rw [← sum_filter, r_filter_complement]
  split_ifs <;> simp

lemma templateLabel_degree (𝒯 : Finset (Finset α)) {r k : ℕ}
    (h𝒯 : ∀ T ∈ 𝒯, T.card = k + r) {g : Finset α} (hg : g.card = r) :
    (univ.filter (fun i : TemplateIndices r 𝒯 => g ∈ templateLabel r 𝒯 i)).card =
      templateDegree 𝒯 g * k.choose r := by
  have h := sum_template_incidence r 𝒯 (fun _ _ => 1) hg
  rw [sum_boole] at h
  have hrhs : (∑ T ∈ 𝒯.filter (g ⊆ ·), ∑ _f ∈ (T \ g).powersetCard r, (1 : ℝ)) =
      (templateDegree 𝒯 g : ℝ) * k.choose r := by
    calc
      _ = ∑ _T ∈ 𝒯.filter (g ⊆ ·), (k.choose r : ℝ) := by
        apply sum_congr rfl
        intro T hT
        have hcard : (T \ g).card = k := by
          rw [card_sdiff_of_subset (mem_filter.mp hT).2,
            h𝒯 _ (mem_filter.mp hT).1, hg]
          omega
        simp [card_powersetCard, hcard]
      _ = _ := by simp [templateDegree]
  rw [hrhs] at h
  exact_mod_cast h

omit [DecidableEq α] in
lemma templateIndices_card (𝒯 : Finset (Finset α)) {r k : ℕ}
    (h𝒯 : ∀ T ∈ 𝒯, T.card = k + r) :
    Fintype.card (TemplateIndices r 𝒯) = 𝒯.card * (k + r).choose r := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _T : 𝒯, (k + r).choose r := by
      apply sum_congr rfl
      intro T _
      simp [card_powersetCard, h𝒯 _ T.property]
    _ = _ := by simp

lemma templateLabel_codegree_le (𝒯 : Finset (Finset α)) {r k : ℕ}
    (h𝒯 : ∀ T ∈ 𝒯, T.card = k + r) (e g : Finset α) :
    (univ.filter (fun i : TemplateIndices r 𝒯 =>
      e ∈ templateLabel r 𝒯 i ∧ g ∈ templateLabel r 𝒯 i)).card ≤
        templateDegree 𝒯 (e ∪ g) * (k + r).choose r := by
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma]
  calc
    _ ≤ ∑ T : 𝒯, if e ∪ g ⊆ T.val then (k + r).choose r else 0 := by
      apply sum_le_sum
      intro T _
      by_cases hT : e ∪ g ⊆ T.val
      · rw [ite_eq_left hT]
        calc
          _ ≤ ∑ _f : ↥(T.val.powersetCard r), (1 : ℕ) := by
            apply sum_le_sum
            intro f _
            split_ifs <;> omega
          _ = _ := by simp [card_powersetCard, h𝒯 _ T.property]
      · rw [ite_eq_right hT]
        apply le_of_eq
        apply sum_eq_zero
        intro f _
        apply ite_eq_right
        intro h
        apply hT
        exact union_subset
          ((mem_powersetCard.mp h.1).1.trans sdiff_subset)
          ((mem_powersetCard.mp h.2).1.trans sdiff_subset)
    _ = _ := by
      rw [Finset.sum_coe_sort 𝒯
        (fun T => if e ∪ g ⊆ T then (k + r).choose r else 0),
        ← sum_filter, sum_const, nsmul_eq_mul]
      rfl

/-- The corrected indexed family has fractional degree exactly one. -/
theorem templateLabel_fractional_degree {𝒯 : Finset (Finset α)} {r k : ℕ}
    (hk : r ≤ k) (h𝒯 : ∀ T ∈ 𝒯, T.card = k + r) {D : ℝ} (hD : 0 < D)
    {g : Finset α} (hg : g.card = r) (hdegree : 0 < templateDegree 𝒯 g) :
    (∑ i : TemplateIndices r 𝒯, if g ∈ templateLabel r 𝒯 i then
      correctedTemplateWeight 𝒯 r k D i.1.val i.2.val else 0) = 1 := by
  rw [sum_template_incidence r 𝒯 _ hg]
  exact correctedTemplateWeight_incidence hk 𝒯 h𝒯 hD hg hdegree

/-- All surviving `(k + r)`-cliques used as templates. -/
def cliqueTemplates (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) :
    Finset (Finset α) :=
  (V.powersetCard (k + r)).filter (fun T => Disjoint (T.powersetCard r) F)

lemma cliqueTemplates_uniform (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) :
    ∀ T ∈ cliqueTemplates V r k F, T.card = k + r :=
  fun _ hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2

lemma cliqueTemplates_degree (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) (hr : 0 < r)
    {e : Finset α} (he : e.card = r) :
    templateDegree (cliqueTemplates V r k F) e =
      degree (survivingCliques V r (k + r) F) e := by
  unfold degree survivingCliques
  rw [filter_filter, cliqueHypergraph_filter_card V hr (by omega)]
  unfold templateDegree cliqueTemplates
  rw [filter_filter]
  congr 1
  ext T
  simp [he]

lemma cliqueTemplates_union_degree (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) (hr : 0 < r)
    {e g : Finset α} (he : e.card = r) (hg : g.card = r) :
    templateDegree (cliqueTemplates V r k F) (e ∪ g) =
      codegree (survivingCliques V r (k + r) F) e g := by
  unfold codegree survivingCliques
  rw [filter_filter, cliqueHypergraph_filter_card V hr (by omega)]
  unfold templateDegree cliqueTemplates
  rw [filter_filter]
  congr 1
  ext T
  simp [he, hg, union_subset_iff, and_assoc]

lemma cliqueTemplates_card_le (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) :
    (cliqueTemplates V r k F).card ≤ V.card.choose (k + r) :=
  (card_le_card (filter_subset _ _)).trans_eq (card_powersetCard _ _)

lemma templateLabel_clique_degree_le {V : Finset α} {r k : ℕ} (hr : 0 < r) {F : Finset (Finset α)}
    (e : Finset α) :
    (univ.filter (fun i : TemplateIndices r (cliqueTemplates V r k F) =>
      e ∈ templateLabel r (cliqueTemplates V r k F) i)).card ≤
        (V.card - r).choose k * k.choose r := by
  by_cases he : e.card = r
  · rw [templateLabel_degree _ (cliqueTemplates_uniform V r k F) he,
      cliqueTemplates_degree _ _ _ _ hr he]
    have h := survivingCliques_degree_le (V := V) (r := r) (k := k + r) hr (by omega) F e
    simp only [Nat.add_sub_cancel] at h
    exact Nat.mul_le_mul_right _ h
  · have hz : (univ.filter (fun i : TemplateIndices r (cliqueTemplates V r k F) =>
        e ∈ templateLabel r (cliqueTemplates V r k F) i)).card = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro i _ hi
      exact he (mem_powersetCard.mp hi).2
    rw [hz]
    exact Nat.zero_le _

lemma templateLabel_clique_codegree_le {V : Finset α} {r k : ℕ} (hr : 0 < r) (hk : 1 ≤ k)
    {F : Finset (Finset α)} (e g : Finset α) (heg : e ≠ g) :
    (univ.filter (fun i : TemplateIndices r (cliqueTemplates V r k F) =>
      e ∈ templateLabel r (cliqueTemplates V r k F) i ∧
        g ∈ templateLabel r (cliqueTemplates V r k F) i)).card ≤
      (V.card - (r + 1)).choose (k - 1) * (k + r).choose r := by
  by_cases he : e.card = r
  · by_cases hg : g.card = r
    · apply (templateLabel_codegree_le _ (cliqueTemplates_uniform V r k F) e g).trans
      rw [cliqueTemplates_union_degree _ _ _ _ hr he hg]
      have h := survivingCliques_codegree_le (V := V) (r := r) (k := k + r) hr (by omega) F e g heg
      rw [show k + r - (r + 1) = k - 1 by omega] at h
      exact Nat.mul_le_mul_right _ h
    · have hz : (univ.filter (fun i : TemplateIndices r (cliqueTemplates V r k F) =>
          e ∈ templateLabel r (cliqueTemplates V r k F) i ∧
            g ∈ templateLabel r (cliqueTemplates V r k F) i)).card = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro i _ hi
        exact hg (mem_powersetCard.mp hi.2).2
      rw [hz]
      exact Nat.zero_le _
  · have hz : (univ.filter (fun i : TemplateIndices r (cliqueTemplates V r k F) =>
        e ∈ templateLabel r (cliqueTemplates V r k F) i ∧
          g ∈ templateLabel r (cliqueTemplates V r k F) i)).card = 0 := by
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro i _ hi
      exact he (mem_powersetCard.mp hi.1).2
    rw [hz]
    exact Nat.zero_le _

lemma templateLabel_clique {V : Finset α} {r k : ℕ} {F : Finset (Finset α)}
    (i : TemplateIndices r (cliqueTemplates V r k F)) :
    templateLabel r (cliqueTemplates V r k F) i ∈ cliqueHypergraph V r k := by
  apply mem_image.mpr
  refine ⟨i.1.val \ i.2.val, mem_powersetCard.mpr ⟨?_, ?_⟩, rfl⟩
  · exact sdiff_subset.trans (mem_powersetCard.mp (mem_filter.mp i.1.property).1).1
  · rw [card_sdiff_of_subset (mem_powersetCard.mp i.2.property).1,
      cliqueTemplates_uniform V r k F _ i.1.property, (mem_powersetCard.mp i.2.property).2]
    omega

lemma templateLabel_vertex {V : Finset α} {r k : ℕ} {F : Finset (Finset α)}
    (i : TemplateIndices r (cliqueTemplates V r k F)) {e : Finset α}
    (he : e ∈ templateLabel r (cliqueTemplates V r k F) i) :
    e ∈ V.powersetCard r \ F := by
  have heT : e ∈ i.1.val.powersetCard r :=
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans sdiff_subset,
      (mem_powersetCard.mp he).2⟩
  refine mem_sdiff.mpr ⟨?_, ?_⟩
  · exact mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp heT).1.trans
        (mem_powersetCard.mp (mem_filter.mp i.1.property).1).1,
        (mem_powersetCard.mp heT).2⟩
  · exact fun heF => disjoint_left.mp (mem_filter.mp i.1.property).2 heT heF

end ExistenceOfDesigns.Uniform
