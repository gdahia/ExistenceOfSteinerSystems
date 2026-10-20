/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformIncidence
public import ExistenceOfDesigns.SignedCliqueAlgebra
public import ExistenceOfDesigns.UniformDecomposition

/-! # Nonnegative integral decompositions of uniform hypergraphs -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

variable [Fintype α]

/-- A nonnegative integral clique decomposition is an ordinary decomposition. -/
theorem exists_decomposition_of_nonnegative_incidence {r k : ℕ}
    {E : Finset (Finset α)} (hE : Pseudorandom.IsUniform E r)
    (w : Finset α → ℤ) (hw : ∀ b ∈ univ.powersetCard k, 0 ≤ w b)
    (hinc : integralCliqueIncidence r k w = integerIndicator E) :
    ∃ B, IsDecomposition r k E B := by
  let K := (univ : Finset α).powersetCard k
  let B := K.filter (fun b => 0 < w b)
  have hsum (e : Finset α) :
      (∑ b ∈ K, if e ∈ b.powersetCard r then w b else 0) = if e ∈ E then 1 else 0 :=
    congrFun hinc e
  have hnonneg (e b : Finset α) (hb : b ∈ K) :
      0 ≤ if e ∈ b.powersetCard r then w b else 0 := by
    split_ifs
    · exact hw b hb
    · omega
  refine ⟨B, IsDecomposition.of_unique_cover hE ?_ ?_ ?_⟩
  · intro b hb
    exact (mem_powersetCard.mp (mem_filter.mp hb).1).2
  · intro b hb e heb
    obtain ⟨hbK, hwb⟩ := mem_filter.mp hb
    have hle := single_le_sum (hnonneg e) hbK
    rw [ite_eq_left heb, hsum] at hle
    by_contra heE
    rw [ite_eq_right heE] at hle
    omega
  · intro e he
    obtain ⟨b, hb, hu⟩ := existsUnique_positive_of_sum_eq_one K
      (fun b => if e ∈ b.powersetCard r then w b else 0) (hnonneg e)
      (by rw [hsum, ite_eq_left he])
    have hmem (b : Finset α) :
        (b ∈ K ∧ 0 < if e ∈ b.powersetCard r then w b else 0) ↔
          b ∈ B ∧ e ⊆ b := by
      simp only [B, mem_filter, mem_powersetCard, hE e he, and_true]
      by_cases heb : e ⊆ b <;> simp [heb]
    exact ⟨b, (hmem b).mp hb, fun c hc => hu c ((hmem c).mpr hc)⟩

/-- The indicator of a genuine block decomposition has the expected incidence. -/
lemma IsDecomposition.integral_incidence {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    {E B : Finset (Finset α)} (h : IsDecomposition r k E B) :
    integralCliqueIncidence r k (integerIndicator B) = integerIndicator E := by
  ext e
  change (∑ b ∈ univ.powersetCard k,
    if e ∈ b.powersetCard r then integerIndicator B b else 0) = _
  have hBK : B ⊆ (univ : Finset α).powersetCard k := fun b hb =>
    mem_powersetCard.mpr ⟨subset_univ _, h.1 b hb⟩
  have hreduce : (∑ b ∈ univ.powersetCard k,
      if e ∈ b.powersetCard r then integerIndicator B b else 0) =
        ∑ b ∈ B, if e ∈ b.powersetCard r then (1 : ℤ) else 0 := by
    calc
      _ = ∑ b ∈ B, if e ∈ b.powersetCard r then integerIndicator B b else 0 := by
        symm
        apply sum_subset hBK
        intro b hb hbB
        simp [hbB]
      _ = _ := sum_congr rfl (fun b hb => by simp [hb])
  rw [hreduce]
  by_cases he : e ∈ E
  · obtain ⟨b, ⟨hb, heb⟩, hu⟩ := h.existsUnique_block hr hrk he
    rw [sum_eq_single b]
    · simp [he, mem_powersetCard, heb, h.uniform_edges e he]
    · intro c hc hcb
      have hne : e ∉ c.powersetCard r := fun hec =>
        hcb (hu c ⟨hc, (mem_powersetCard.mp hec).1⟩)
      simp [hne]
    · exact fun hnb => False.elim (hnb hb)
  · rw [show integerIndicator E e = 0 by simp [he]]
    apply sum_eq_zero
    intro b hb
    have hne : e ∉ b.powersetCard r := fun heb => he (h.edges_subset hb heb)
    simp [hne]

end ExistenceOfDesigns.Uniform
