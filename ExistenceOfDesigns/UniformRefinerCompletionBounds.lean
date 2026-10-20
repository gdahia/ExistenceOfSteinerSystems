/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialClique
public import ExistenceOfDesigns.UniformRefinerDegree
public import ExistenceOfDesigns.UniformSubsetCounting
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Incidence bounds for completed cliques with bounded overlap -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma sum_subsetDegree_le_overlap (I : Finset ι) (E : ι → Finset (Finset α))
    (q : ℕ) (hq : ∀ e, (I.filter (fun i => e ∈ E i)).card ≤ q) (s : Finset α) :
    (∑ i ∈ I, subsetDegree (E i) s) ≤ q * subsetDegree (I.biUnion E) s := by
  let F := (I.biUnion E).filter (s ⊆ ·)
  have heq : (∑ i ∈ I, subsetDegree (E i) s) =
      ∑ e ∈ F, (I.filter (fun i => e ∈ E i)).card := by
    change _ = ∑ e ∈ F, (I.bipartiteBelow (fun i e => e ∈ E i) e).card
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := I) (t := F)
      (fun i e => e ∈ E i)]
    apply sum_congr rfl
    intro i hi
    unfold subsetDegree
    congr 1
    ext e
    simp only [subsetDegree, bipartiteAbove, F, mem_filter, mem_biUnion]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ _e ∈ F, q := sum_le_sum (fun e he => hq e)
    _ = _ := by simp [F, subsetDegree, Nat.mul_comm]

omit [DecidableEq ι] in
/-- A target not already contained in a root extends to a partial clique
edge. Counting those witnesses bounds completed-clique incidence. -/
lemma completion_incidence_le (r : ℕ) (I : Finset ι) (root fresh : ι → Finset α)
    (hsize : ∀ i ∈ I, r ≤ (root i ∪ fresh i).card)
    (q : ℕ) (hq : ∀ e,
      (I.filter (fun i => e ∈ partialClique r (root i) (fresh i))).card ≤ q)
    (s : Finset α) (hs : s.card ≤ r) :
    (I.filter (fun i => s ⊆ root i ∪ fresh i)).card ≤
      (I.filter (fun i => s ⊆ root i)).card +
        q * subsetDegree (I.biUnion (fun i => partialClique r (root i) (fresh i))) s := by
  have hlocal (i : ι) (hi : i ∈ I) :
      (if s ⊆ root i ∪ fresh i then 1 else 0) ≤
        (if s ⊆ root i then 1 else 0) + subsetDegree (partialClique r (root i) (fresh i)) s := by
    by_cases hwhole : s ⊆ root i ∪ fresh i
    · rw [if_pos hwhole]
      by_cases hroot : s ⊆ root i
      · rw [if_pos hroot]
        omega
      · rw [if_neg hroot, zero_add]
        obtain ⟨e, hse, hewhole, her⟩ := exists_subsuperset_card_eq hwhole hs (hsize i hi)
        apply card_pos.mpr
        refine ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr
          ⟨mem_powersetCard.mpr ⟨hewhole, her⟩, ?_⟩, hse⟩⟩
        intro he
        exact hroot (hse.trans (mem_powersetCard.mp he).1)
    · rw [if_neg hwhole]
      exact Nat.zero_le _
  have hsum := sum_le_sum hlocal
  simp only [← sum_filter, sum_const, smul_eq_mul, mul_one, sum_add_distrib] at hsum
  exact hsum.trans (Nat.add_le_add_left
    (sum_subsetDegree_le_overlap I (fun i => partialClique r (root i) (fresh i)) q hq s) _)

lemma uniform_top_subsetDegree_le_one (r : ℕ) (E : Finset (Finset α))
    (hE : Pseudorandom.IsUniform E r) (s : Finset α) (hs : s.card = r) :
    subsetDegree E s ≤ 1 := by
  apply (card_le_card (show E.filter (s ⊆ ·) ⊆ {s} from ?_)).trans (by simp)
  intro e he
  obtain ⟨heE, hse⟩ := mem_filter.mp he
  exact mem_singleton.mpr (eq_of_subset_of_card_le hse (by rw [hE e heE, hs])).symm

omit [DecidableEq ι] in
lemma completion_full_rank_incidence_le (r : ℕ) (I : Finset ι) (root fresh : ι → Finset α)
    (hsize : ∀ i ∈ I, r ≤ (root i ∪ fresh i).card)
    (q : ℕ) (hq : ∀ e,
      (I.filter (fun i => e ∈ partialClique r (root i) (fresh i))).card ≤ q)
    (s : Finset α) (hs : s.card = r) :
    (I.filter (fun i => s ⊆ root i ∪ fresh i)).card ≤
      (I.filter (fun i => s ⊆ root i)).card + q := by
  apply (completion_incidence_le r I root fresh hsize q hq s hs.le).trans
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_left q (uniform_top_subsetDegree_le_one r _ ?_ s hs)).trans_eq (Nat.mul_one q)
  intro e he
  obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
  exact partialClique_uniform r (root i) (fresh i) e hei

lemma root_codegree_le_multiplicity_order (V : Finset α) (I : Finset ι)
    (root : ι → Finset α) (r μ : ℕ) (hr : 0 < r)
    (hV : ∀ i ∈ I, root i ⊆ V) (hcard : ∀ i ∈ I, (root i).card = r)
    (hmult : HasSupportMultiplicity root I μ) (s : Finset α) (hs : s.card = r - 1) :
    (I.filter (fun i => s ⊆ root i)).card ≤ μ * V.card := by
  by_cases hsV : s ⊆ V
  · have h := labeled_subset_degree_le_pow V I root r μ hV
      (fun i hi => (hcard i hi).ge) (fun u huV hur => ?_) s hsV (by omega)
    · simpa only [hs, show r - (r - 1) = 1 by omega, pow_one, Nat.mul_comm] using h
    · have heq : I.filter (fun i => u ⊆ root i) = I.filter (fun i => root i = u) := by
        apply filter_congr
        intro i hi
        constructor
        · intro hui
          exact (eq_of_subset_of_card_le hui (by rw [hcard i hi, hur])).symm
        · intro heq
          rw [heq]
      rw [heq]
      exact hmult u
  · have heq : I.filter (fun i => s ⊆ root i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi hsi
      exact hsV (hsi.trans (hV i hi))
    rw [heq, card_empty]
    exact Nat.zero_le _

end ExistenceOfDesigns.Uniform
