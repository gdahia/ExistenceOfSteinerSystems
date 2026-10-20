/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliqueLoad
public import ExistenceOfDesigns.UniformSparsity

/-! # Partial cliques and their codegrees -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- All clique edges except those wholly contained in the old root. -/
def partialClique (r : ℕ) (root fresh : Finset α) : Finset (Finset α) :=
  (root ∪ fresh).powersetCard r \ root.powersetCard r

lemma partialClique_uniform (r : ℕ) (root fresh : Finset α) :
    Pseudorandom.IsUniform (partialClique r root fresh) r := by
  intro e he
  exact (mem_powersetCard.mp (mem_sdiff.mp he).1).2

lemma partialClique_fresh {r : ℕ} {root fresh e : Finset α}
    (he : e ∈ partialClique r root fresh) : ∃ x ∈ e, x ∈ fresh ∧ x ∉ root := by
  have h := mem_sdiff.mp he
  have heq := mem_powersetCard.mp h.1
  have hnot : ¬ e ⊆ root := fun hs => h.2 (mem_powersetCard.mpr ⟨hs, heq.2⟩)
  obtain ⟨x, hx, hxroot⟩ := not_subset.mp hnot
  exact ⟨x, hx, (mem_union.mp (heq.1 hx)).resolve_left hxroot, hxroot⟩

omit [DecidableEq ι] in
lemma subsetDegree_biUnion_le (I : Finset ι) (E : ι → Finset (Finset α))
    (s : Finset α) : subsetDegree (I.biUnion E) s ≤ ∑ i ∈ I, subsetDegree (E i) s := by
  unfold subsetDegree
  rw [filter_biUnion]
  exact card_biUnion_le

omit [DecidableEq ι] in
lemma card_filter_union_support_le (I : Finset ι) (root fresh : ι → Finset α)
    (s : Finset α) :
    (I.filter (fun i => s ⊆ root i ∪ fresh i)).card ≤
      ∑ J ∈ s.powerset, mixedDegree I root fresh J (s \ J) := by
  classical
  have hcover : I.filter (fun i => s ⊆ root i ∪ fresh i) ⊆
      s.powerset.biUnion (fun J => I.filter (fun i => J ⊆ root i ∧ s \ J ⊆ fresh i)) := by
    intro i hi
    obtain ⟨hi, hsi⟩ := mem_filter.mp hi
    refine mem_biUnion.mpr ⟨s ∩ root i, mem_powerset.mpr inter_subset_left,
      mem_filter.mpr ⟨hi, inter_subset_right, ?_⟩⟩
    intro x hx
    obtain ⟨hxs, hxnot⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hsi hxs)).resolve_left (fun hxr => hxnot (mem_inter.mpr ⟨hxs, hxr⟩))
  exact (card_le_card hcover).trans card_biUnion_le

/-- Joint bounds on old and new vertices control all incidences of embedded supports. -/
def HasMixedDegreeBound (r : ℕ) (I : Finset ι) (root fresh : ι → Finset α) (T : ℕ) : Prop :=
  ∀ J U : Finset α, Disjoint J U → J.card + U.card = r - 1 →
    mixedDegree I root fresh J U ≤ T

omit [DecidableEq ι] in
lemma HasMixedDegreeBound.support_degree_le {r T : ℕ} {I : Finset ι}
    {root fresh : ι → Finset α} (h : HasMixedDegreeBound r I root fresh T)
    (s : Finset α) (hs : s.card = r - 1) :
    (I.filter (fun i => s ⊆ root i ∪ fresh i)).card ≤ 2^(r-1) * T := by
  classical
  calc
    _ ≤ ∑ J ∈ s.powerset, mixedDegree I root fresh J (s \ J) :=
      card_filter_union_support_le I root fresh s
    _ ≤ ∑ _J ∈ s.powerset, T := by
      apply sum_le_sum
      intro J hJ
      apply h J (s \ J) disjoint_sdiff_self_right
      rw [card_sdiff_of_subset (mem_powerset.mp hJ)]
      have := card_le_card (mem_powerset.mp hJ)
      omega
    _ = _ := by simp [hs]

lemma subsetDegree_powersetCard_le_card {r : ℕ} (hr : 0 < r)
    (b s : Finset α) (hs : s.card = r - 1) :
    subsetDegree (b.powersetCard r) s ≤ b.card := by
  by_cases hsb : s ⊆ b
  · rw [subsetDegree_powersetCard r b s hsb (by omega), hs,
      show r - (r - 1) = 1 by omega, Nat.choose_one_right]
    exact Nat.sub_le _ _
  · have hz : (b.powersetCard r).filter (s ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hse
      exact hsb (hse.trans (mem_powersetCard.mp he).1)
    simp [subsetDegree, hz]

omit [DecidableEq ι] in
/-- A family of bounded-size partial cliques has bounded codegree if its mixed loads do. -/
lemma HasMixedDegreeBound.partialClique_degree_le {r T M : ℕ} {I : Finset ι}
    {root fresh : ι → Finset α} (h : HasMixedDegreeBound r I root fresh T)
    (hr : 0 < r) (hsize : ∀ i ∈ I, (root i ∪ fresh i).card ≤ M)
    (s : Finset α) (hs : s.card = r - 1) :
    subsetDegree (I.biUnion (fun i => partialClique r (root i) (fresh i))) s ≤
      (2^(r-1) * T) * M := by
  classical
  calc
    _ ≤ ∑ i ∈ I, subsetDegree (partialClique r (root i) (fresh i)) s :=
      subsetDegree_biUnion_le I _ s
    _ ≤ ∑ i ∈ I, if s ⊆ root i ∪ fresh i then M else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases hsi : s ⊆ root i ∪ fresh i
      · rw [ite_eq_left hsi]
        exact (subsetDegree_mono sdiff_subset s).trans
          ((subsetDegree_powersetCard_le_card hr _ s hs).trans (hsize i hi))
      · rw [ite_eq_right hsi]
        have hz : (partialClique r (root i) (fresh i)).filter (s ⊆ ·) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro e he hse
          exact hsi (hse.trans (mem_powersetCard.mp (mem_sdiff.mp he).1).1)
        simp [subsetDegree, hz]
    _ = (I.filter (fun i => s ⊆ root i ∪ fresh i)).card * M := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right M (h.support_degree_le s hs)

end ExistenceOfDesigns.Uniform
