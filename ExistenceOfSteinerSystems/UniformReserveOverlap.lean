/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformCliqueHypergraph
public import ExistenceOfSteinerSystems.UniformSubsetCounting

/-! # Clique overlaps with a hypergraph of bounded codegree -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma cliqueHypergraph_codegree_eq_zero_of_card_lt {V : Finset α} {r k : ℕ}
    {e f : Finset α} (hlarge : k < (e ∪ f).card) :
    Pseudorandom.codegree (cliqueHypergraph V r k) e f = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro Q hQ ⟨heQ, hfQ⟩
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hQ
  have hsub := union_subset (mem_powersetCard.mp heQ).1 (mem_powersetCard.mp hfQ).1
  have hle := card_le_card hsub
  rw [(mem_powersetCard.mp hb).2] at hle
  omega

lemma reserve_intersection_fiber_card_le {V : Finset α} {r d : ℕ}
    {L : Finset (Finset α)} (hL : L ⊆ V.powersetCard r)
    (hdeg : ∀ s : Finset α, s.card = r - 1 → subsetDegree L s ≤ d)
    (f t : Finset α) (htV : t ⊆ V) (ht : t.card < r) :
    (L.filter (fun e => e ∩ f = t)).card ≤ V.card ^ (r - 1 - t.card) * d := by
  calc
    _ ≤ (L.filter (t ⊆ ·)).card := by
      apply card_le_card
      intro e he
      obtain ⟨he, het⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he, het ▸ inter_subset_left⟩
    _ ≤ _ := labeled_subset_degree_le_pow V L id (r - 1) d
      (fun e he => (mem_powersetCard.mp (hL he)).1)
      (fun e he => by simp only [id_eq, (mem_powersetCard.mp (hL he)).2]; omega)
      (fun s _ hs => hdeg s hs) t htV (by omega)

lemma reserve_intersection_fiber_codegree_le {V : Finset α} {r k d : ℕ}
    (hr : 0 < r) (hrk : r < k)
    {L : Finset (Finset α)} (hL : L ⊆ V.powersetCard r)
    (hdeg : ∀ s : Finset α, s.card = r - 1 → subsetDegree L s ≤ d)
    {f : Finset α} (hf : f ∈ V.powersetCard r)
    (t : Finset α) (htf : t ⊆ f) (ht : t.card < r) :
    (∑ e ∈ L.filter (fun e => e ∩ f = t),
      Pseudorandom.codegree (cliqueHypergraph V r k) e f) ≤
      d * V.card ^ (k - r - 1) := by
  have hcard (e : Finset α) (he : e ∈ L.filter (fun e => e ∩ f = t)) :
      (e ∪ f).card = 2 * r - t.card := by
    have h := card_union_add_card_inter e f
    rw [(mem_powersetCard.mp (hL (mem_filter.mp he).1)).2,
      (mem_powersetCard.mp hf).2, (mem_filter.mp he).2] at h
    omega
  by_cases hk : 2 * r - t.card ≤ k
  · have hpoint (e : Finset α) (he : e ∈ L.filter (fun e => e ∩ f = t)) :
        Pseudorandom.codegree (cliqueHypergraph V r k) e f ≤
          V.card ^ (k - (2 * r - t.card)) := by
      rw [cliqueHypergraph_codegree hr hrk.le (hL (mem_filter.mp he).1) hf
        (by rw [hcard e he]; exact hk), hcard e he]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    calc
      _ ≤ ∑ _e ∈ L.filter (fun e => e ∩ f = t), V.card ^ (k - (2 * r - t.card)) :=
        sum_le_sum hpoint
      _ = (L.filter (fun e => e ∩ f = t)).card * V.card ^ (k - (2 * r - t.card)) := by
        simp
      _ ≤ (V.card ^ (r - 1 - t.card) * d) * V.card ^ (k - (2 * r - t.card)) :=
        Nat.mul_le_mul_right _
          (reserve_intersection_fiber_card_le hL hdeg f t
            (htf.trans (mem_powersetCard.mp hf).1) ht)
      _ = d * V.card ^ ((r - 1 - t.card) + (k - (2 * r - t.card))) := by
        rw [pow_add]
        ring
      _ = _ := by
        congr 2
        omega
  · have hz : (∑ e ∈ L.filter (fun e => e ∩ f = t),
        Pseudorandom.codegree (cliqueHypergraph V r k) e f) = 0 := by
      apply sum_eq_zero
      intro e he
      exact cliqueHypergraph_codegree_eq_zero_of_card_lt (by rw [hcard e he]; omega)
    rw [hz]
    exact Nat.zero_le _

/-- Grouping by the intersection with the fixed edge gives a bound of the
correct polynomial degree, with a constant depending only on uniformity. -/
theorem sum_cliqueHypergraph_codegree_le {V : Finset α} {r k d : ℕ}
    (hr : 0 < r) (hrk : r < k)
    {L : Finset (Finset α)} (hL : L ⊆ V.powersetCard r)
    (hdeg : ∀ s : Finset α, s.card = r - 1 → subsetDegree L s ≤ d)
    {f : Finset α} (hf : f ∈ V.powersetCard r) (hfL : f ∉ L) :
    (∑ e ∈ L, Pseudorandom.codegree (cliqueHypergraph V r k) e f) ≤
      2 ^ r * d * V.card ^ (k - r - 1) := by
  have hmap : ∀ e ∈ L, e ∩ f ∈ f.powerset := by
    intro e he
    exact mem_powerset.mpr inter_subset_right
  rw [← sum_fiberwise_of_maps_to hmap]
  have hbound (t : Finset α) (ht : t ∈ f.powerset) :
      (∑ e ∈ L.filter (fun e => e ∩ f = t),
        Pseudorandom.codegree (cliqueHypergraph V r k) e f) ≤
        d * V.card ^ (k - r - 1) := by
    by_cases htr : t.card < r
    · exact reserve_intersection_fiber_codegree_le hr hrk hL hdeg hf t
        (mem_powerset.mp ht) htr
    · have htf : t = f := eq_of_subset_of_card_le (mem_powerset.mp ht) (by
        rw [(mem_powersetCard.mp hf).2]; omega)
      have hempty : L.filter (fun e => e ∩ f = t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he, het⟩ := mem_filter.mp he
        have hfe : f ⊆ e := (het.trans htf) ▸ inter_subset_left
        have hef : e = f := (eq_of_subset_of_card_le hfe (by
          rw [(mem_powersetCard.mp (hL he)).2, (mem_powersetCard.mp hf).2])).symm
        exact hfL (hef ▸ he)
      simp [hempty]
  calc
    _ ≤ ∑ _t ∈ f.powerset, d * V.card ^ (k - r - 1) := sum_le_sum hbound
    _ = _ := by rw [sum_const, card_powerset, (mem_powersetCard.mp hf).2]; simp; ring

end SteinerSystems.Uniform
