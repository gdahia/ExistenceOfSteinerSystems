/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformCliqueHypergraph
public import ExistenceOfSteinerSystems.ReserveMatching

/-!
# Completing uncovered edges inside a reserve

For an uncovered edge `e`, a candidate consists of the other edges of a
`k`-clique, all lying in the reserve. Haxell's theorem selects disjoint
candidates, so every uncovered edge is covered without reusing any reserve edge.
-/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {α : Type*} [DecidableEq α]

/-- Reserve edges that complete `e` to one of the available cliques. -/
def cliqueReserveChoices (V : Finset α) (r k : ℕ) (R : Finset (Finset α)) (e : Finset α) :
    Finset (Finset (Finset α)) :=
  ((cliqueHypergraph V r k).filter (fun Q => e ∈ Q ∧ Q.erase e ⊆ R)).image (·.erase e)

lemma mem_cliqueReserveChoices {V : Finset α} {r k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} :
    C ∈ cliqueReserveChoices V r k R e ↔
      ∃ Q ∈ cliqueHypergraph V r k, e ∈ Q ∧ Q.erase e ⊆ R ∧ Q.erase e = C := by
  simp only [cliqueReserveChoices, mem_image, mem_filter]
  aesop

lemma cliqueReserveChoices_subset {V : Finset α} {r k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} (hC : C ∈ cliqueReserveChoices V r k R e) :
    C ⊆ R := by
  obtain ⟨Q, _, _, hQR, rfl⟩ := mem_cliqueReserveChoices.mp hC
  exact hQR

lemma cliqueReserveChoices_size {V : Finset α} {r k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} (hC : C ∈ cliqueReserveChoices V r k R e) :
    C.card = k.choose r - 1 := by
  obtain ⟨Q, hQ, heQ, _, rfl⟩ := mem_cliqueReserveChoices.mp hC
  rw [card_erase_of_mem heQ, cliqueHypergraph_uniform V r k Q hQ]

lemma cliqueReserveChoices_insert {V : Finset α} {r k : ℕ} {R : Finset (Finset α)}
    {e : Finset α} {C : Finset (Finset α)} (hC : C ∈ cliqueReserveChoices V r k R e) :
    insert e C ∈ cliqueHypergraph V r k := by
  obtain ⟨Q, hQ, heQ, _, rfl⟩ := mem_cliqueReserveChoices.mp hC
  simpa only [insert_erase heQ] using hQ

/-- Erasing the distinguished edge does not identify two candidate cliques. -/
lemma cliqueReserveChoices_card (V : Finset α) (r k : ℕ) (R : Finset (Finset α))
    (e : Finset α) :
    (cliqueReserveChoices V r k R e).card =
      ((cliqueHypergraph V r k).filter (fun Q => e ∈ Q ∧ Q.erase e ⊆ R)).card := by
  apply card_image_of_injOn
  intro Q hQ Q' hQ' heq
  have heQ := (mem_filter.mp hQ).2.1
  have heQ' := (mem_filter.mp hQ').2.1
  simpa only [insert_erase heQ, insert_erase heQ'] using congrArg (insert e) heq

/-- Resource usage is bounded by the complete clique hypergraph's codegrees. -/
lemma cliqueReserveChoices_degree_le (V : Finset α) (r k : ℕ) (R : Finset (Finset α))
    (e f : Finset α) :
    Pseudorandom.degree (cliqueReserveChoices V r k R e) f ≤
      Pseudorandom.codegree (cliqueHypergraph V r k) e f := by
  unfold Pseudorandom.degree cliqueReserveChoices
  rw [filter_image]
  apply (card_image_le).trans
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ, hfQ⟩ := mem_filter.mp hQ
  obtain ⟨hQ, heQ, _⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨hQ, heQ, mem_of_mem_erase hfQ⟩

/-- An edge outside the reserve never appears as a resource. -/
lemma cliqueReserveChoices_degree_eq_zero {V : Finset α} {r k : ℕ}
    {R : Finset (Finset α)} {e f : Finset α} (hf : f ∉ R) :
    Pseudorandom.degree (cliqueReserveChoices V r k R e) f = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro C hC hfC
  exact hf (cliqueReserveChoices_subset hC hfC)

lemma cliqueReserveChoices_root_degree (V : Finset α) (r k : ℕ)
    (R : Finset (Finset α)) (e : Finset α) :
    Pseudorandom.degree (cliqueReserveChoices V r k R e) e = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro C hC heC
  obtain ⟨Q, _, _, _, rfl⟩ := mem_cliqueReserveChoices.mp hC
  exact (mem_erase.mp heC).1 rfl

/-- All possible completions through a fixed edge, before choosing the reserve. -/
lemma cliqueReserveChoices_full_card {V : Finset α} {r k : ℕ} (hr : 0 < r) (hk : r ≤ k)
    {e : Finset α} (he : e ∈ V.powersetCard r) :
    (cliqueReserveChoices V r k (V.powersetCard r) e).card =
      (V.card - r).choose (k - r) := by
  rw [cliqueReserveChoices_card]
  have hfilter : (cliqueHypergraph V r k).filter
      (fun Q => e ∈ Q ∧ Q.erase e ⊆ V.powersetCard r) =
      (cliqueHypergraph V r k).filter (e ∈ ·) := by
    apply filter_congr
    intro Q hQ
    exact and_iff_left (fun f hf => cliqueHypergraph_vertex hQ (mem_of_mem_erase hf))
  rw [hfilter]
  exact cliqueHypergraph_degree hr hk he

/-- Restricting the reserve just filters the family of all possible completions. -/
lemma cliqueReserveChoices_filter (V : Finset α) (r k : ℕ) (R : Finset (Finset α))
    (e : Finset α) :
    (cliqueReserveChoices V r k (V.powersetCard r) e).filter (· ⊆ R) =
      cliqueReserveChoices V r k R e := by
  ext C
  simp only [mem_filter, mem_cliqueReserveChoices]
  constructor
  · rintro ⟨⟨Q, hQ, heQ, _, rfl⟩, hQR⟩
    exact ⟨Q, hQ, heQ, hQR, rfl⟩
  · rintro ⟨Q, hQ, heQ, hQR, rfl⟩
    exact ⟨⟨Q, hQ, heQ,
      fun f hf => cliqueHypergraph_vertex hQ (mem_of_mem_erase hf), rfl⟩, hQR⟩

/-- The family of completions has maximum degree bounded by clique codegrees. -/
lemma cliqueReserveChoices_max_degree (V : Finset α) {r k : ℕ} (hr : 0 < r) (hk : r < k)
    (R : Finset (Finset α)) (e f : Finset α) :
    Pseudorandom.degree (cliqueReserveChoices V r k R e) f ≤
      (V.card - (r + 1)).choose (k - (r + 1)) := by
  by_cases hef : e = f
  · subst f
    rw [cliqueReserveChoices_root_degree]
    exact Nat.zero_le _
  · exact (cliqueReserveChoices_degree_le V r k R e f).trans
      (cliqueHypergraph_codegree_le V hr hk e f hef)

/-- Cover all leftover edges using reserve completions, under candidate and usage bounds. -/
theorem exists_cliquePacking_covering_leftover
    (V : Finset α) (r k D : ℕ) (hr : 0 < r) (hk : r < k) (L R : Finset (Finset α))
    (hLR : Disjoint L R)
    (hmany : ∀ e ∈ L, (2 * k.choose r - 3) * D < (cliqueReserveChoices V r k R e).card)
    (hdegree : ∀ f ∈ R, ∑ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V r k) e f ≤ D) :
    ∃ P B, L ⊆ P ∧ P ⊆ L ∪ R ∧ IsDecomposition r k P B := by
  have hchoose : 2 ≤ k.choose r := by
    have h := Nat.choose_le_choose r (Nat.succ_le_of_lt hk)
    rw [Nat.choose_succ_self_right] at h
    omega
  have huse : ∀ f, ∑ e : {e // e ∈ L},
      Pseudorandom.degree (cliqueReserveChoices V r k R e.val) f ≤ D := by
    intro f
    by_cases hf : f ∈ R
    · calc
        _ ≤ ∑ e : {e // e ∈ L}, Pseudorandom.codegree (cliqueHypergraph V r k) e.val f :=
          sum_le_sum (fun e _ => cliqueReserveChoices_degree_le V r k R e.val f)
        _ = ∑ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V r k) e f := by
          exact Finset.sum_coe_sort L
            (fun e => Pseudorandom.codegree (cliqueHypergraph V r k) e f)
        _ ≤ D := hdegree f hf
    · simp only [cliqueReserveChoices_degree_eq_zero hf, sum_const_zero]
      exact Nat.zero_le D
  obtain ⟨M, hM, hLM, hMR, hchoices⟩ :=
    exists_matching_covering_demands L R hLR (k.choose r) D hchoose
      (fun e => cliqueReserveChoices V r k R e.val)
      (fun _ _ hC => (cliqueReserveChoices_size hC).le)
      (fun _ _ hC => cliqueReserveChoices_subset hC)
      (fun e => hmany e.val e.property) huse
  have hMH : M ⊆ cliqueHypergraph V r k := by
    intro Q hQ
    obtain ⟨e, C, hC, rfl⟩ := hchoices Q hQ
    exact cliqueReserveChoices_insert hC
  obtain ⟨B, _, hB⟩ := cliqueHypergraph_matching_decomposition hMH hM
  exact ⟨M.biUnion id, B, hLM, hMR, hB⟩

end SteinerSystems.Uniform
