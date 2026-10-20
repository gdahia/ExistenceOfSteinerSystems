/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.CliqueHypergraph
public import PseudorandomLib.Counting

/-!
# Clique overlaps with a locally sparse graph

For a fixed pair, at most twice the maximum degree of a graph's edges meet
that pair. Disjoint edges have smaller clique codegree. Together these facts
bound the total number of clique completions competing for a reserve edge.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset

variable {α : Type*} [DecidableEq α]

lemma cliqueHypergraph_codegree_eq_zero_of_card_lt {V : Finset α} {k : ℕ}
    {e f : Finset α} (hlarge : k < (e ∪ f).card) :
    Pseudorandom.codegree (cliqueHypergraph V k) e f = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro Q hQ ⟨heQ, hfQ⟩
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
  have hsub := union_subset (mem_powersetCard.mp heQ).1 (mem_powersetCard.mp hfQ).1
  have hle := card_le_card hsub
  rw [(mem_powersetCard.mp hb).2] at hle
  omega

/-- Disjoint pairs determine four vertices of every common clique. -/
lemma cliqueHypergraph_codegree_disjoint {V : Finset α} {k : ℕ}
    {e f : Finset α} (he : e ∈ V.powersetCard 2) (hf : f ∈ V.powersetCard 2)
    (hef : Disjoint e f) :
    Pseudorandom.codegree (cliqueHypergraph V k) e f =
      if 4 ≤ k then (V.card - 4).choose (k - 4) else 0 := by
  have hcard : (e ∪ f).card = 4 := by
    rw [card_union_of_disjoint hef, (mem_powersetCard.mp he).2, (mem_powersetCard.mp hf).2]
  split_ifs with hk
  · rw [cliqueHypergraph_codegree (by omega) he hf (by omega), hcard]
  · exact cliqueHypergraph_codegree_eq_zero_of_card_lt (by omega)

/-- The handshake identity for a graph represented by a finite set of pairs. -/
lemma sum_pair_degrees {V : Finset α} {L : Finset (Finset α)}
    (hL : L ⊆ V.powersetCard 2) :
    ∑ v ∈ V, Pseudorandom.degree L v = L.card * 2 := by
  rw [Pseudorandom.sum_degree_eq]
  have hf : ∀ e ∈ L, V.filter (· ∈ e) = e := by
    intro e he
    ext v
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hv => (mem_powersetCard.mp (hL he)).1 hv)
  calc
    _ = ∑ e ∈ L, e.card := sum_congr rfl (fun e he => congrArg card (hf e he))
    _ = ∑ _e ∈ L, 2 := sum_congr rfl (fun e he => (mem_powersetCard.mp (hL he)).2)
    _ = _ := by simp

lemma pair_card_le_of_degree_le {V : Finset α} {L : Finset (Finset α)} {d : ℕ}
    (hL : L ⊆ V.powersetCard 2) (hdeg : ∀ v ∈ V, Pseudorandom.degree L v ≤ d) :
    L.card ≤ V.card * d := by
  have hsum : L.card * 2 ≤ V.card * d := by
    rw [← sum_pair_degrees hL]
    calc
      _ ≤ ∑ _v ∈ V, d := sum_le_sum (fun v hv => hdeg v hv)
      _ = _ := by simp
  omega

/-- Total clique codegree with a graph of maximum degree `d`.
The first term counts edges meeting the fixed pair, and the second term disjoint edges. -/
theorem sum_cliqueHypergraph_codegree_le {V : Finset α} {k d : ℕ} (hk : 3 ≤ k)
    {L : Finset (Finset α)} (hL : L ⊆ V.powersetCard 2)
    (hdeg : ∀ v ∈ V, Pseudorandom.degree L v ≤ d)
    {f : Finset α} (hf : f ∈ V.powersetCard 2) (hfL : f ∉ L) :
    ∑ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V k) e f ≤
      (2 * d) * (V.card - 3).choose (k - 3) +
        L.card * (if 4 ≤ k then (V.card - 4).choose (k - 4) else 0) := by
  classical
  let c3 := (V.card - 3).choose (k - 3)
  let c4 := if 4 ≤ k then (V.card - 4).choose (k - 4) else 0
  have hmeet : (Pseudorandom.meet L f).card ≤ 2 * d := by
    calc
      _ ≤ ∑ v ∈ f, Pseudorandom.degree L v := Pseudorandom.card_meet_le L f
      _ ≤ ∑ _v ∈ f, d := sum_le_sum
        (fun v hv => hdeg v ((mem_powersetCard.mp hf).1 hv))
      _ = _ := by simp [(mem_powersetCard.mp hf).2]
  have hpoint : ∀ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V k) e f ≤
      if Disjoint e f then c4 else c3 := by
    intro e he
    split_ifs with hef
    · exact (cliqueHypergraph_codegree_disjoint (hL he) hf hef).le
    · exact cliqueHypergraph_codegree_le V hk e f (by
        intro heq
        exact hfL (heq ▸ he))
  calc
    _ ≤ ∑ e ∈ L, if Disjoint e f then c4 else c3 := sum_le_sum hpoint
    _ = (L.filter (fun e => Disjoint e f)).card * c4 +
        (Pseudorandom.meet L f).card * c3 := by
      rw [sum_ite]
      simp [Pseudorandom.meet]
    _ ≤ L.card * c4 + (2 * d) * c3 :=
      Nat.add_le_add (Nat.mul_le_mul_right c4 (card_filter_le L _))
        (Nat.mul_le_mul_right c3 hmeet)
    _ = _ := Nat.add_comm _ _

end ExistenceOfDesigns
