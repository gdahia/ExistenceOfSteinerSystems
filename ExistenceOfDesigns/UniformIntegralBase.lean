/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformIntegralAlgebra

/-! # An integral inverse of the inclusion matrix on `k + r` vertices -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma sum_complement_cliques (V : Finset α) (r k : ℕ)
    (hn : V.card = k + r) {e : Finset α} (he : e ∈ V.powersetCard r)
    (g : Finset α → ℤ) :
    (∑ b ∈ V.powersetCard k, if e ⊆ b then g (V \ b) else 0) =
      ∑ t ∈ (V \ e).powersetCard r, g t := by
  rw [← sum_filter]
  apply sum_bij (fun b _ => V \ b)
  · intro b hb
    obtain ⟨hb, heb⟩ := mem_filter.mp hb
    obtain ⟨hbV, hbk⟩ := mem_powersetCard.mp hb
    apply mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxV, hxb⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hxV, fun hxe => hxb (heb hxe)⟩
    · rw [card_sdiff_of_subset hbV, hn, hbk]
      omega
  · intro b hb c hc hbc
    have hbV := (mem_powersetCard.mp (mem_filter.mp hb).1).1
    have hcV := (mem_powersetCard.mp (mem_filter.mp hc).1).1
    have := congrArg (V \ ·) hbc
    simpa only [Finset.sdiff_sdiff_eq_self hbV, Finset.sdiff_sdiff_eq_self hcV] using this
  · intro t ht
    obtain ⟨htVe, htr⟩ := mem_powersetCard.mp ht
    have htV : t ⊆ V := htVe.trans sdiff_subset
    refine ⟨V \ t, ?_, Finset.sdiff_sdiff_eq_self htV⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset htV, hn, htr]
      omega
    · intro x hx
      refine mem_sdiff.mpr ⟨(mem_powersetCard.mp he).1 hx, ?_⟩
      intro hxt
      exact (mem_sdiff.mp (htVe hxt)).2 hx
  · intros
    rfl

/-- The square inclusion matrix at `|V| = k + r` has an integral inverse on
the lattice specified by all subset-degree divisibility conditions. -/
theorem exists_integral_clique_decomposition_base (V : Finset α) (r k : ℕ)
    (hn : V.card = k + r) (f : Finset α → ℤ)
    (hdiv : IsIntegrallyDivisible V r k f) :
    ∃ w : Finset α → ℤ, ∀ e ∈ V.powersetCard r,
      (∑ b ∈ V.powersetCard k, if e ⊆ b then w b else 0) = f e := by
  let d := integralDegree V r f
  let p := fun s : Finset α => d s / ((k - s.card).choose (r - s.card) : ℤ)
  refine ⟨fun b => ∑ s ∈ (V \ b).powerset, (-1 : ℤ) ^ s.card * p s, ?_⟩
  intro e he
  change (∑ b ∈ V.powersetCard k,
    if e ⊆ b then (fun t => ∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card * p s) (V \ b)
    else 0) = f e
  rw [sum_complement_cliques V r k hn he
    (fun t => ∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card * p s),
    sum_powersetCard_sum_powerset]
  have hVe : (V \ e).card = k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp he).1, hn,
      (mem_powersetCard.mp he).2]
    omega
  rw [hVe]
  calc
    _ = ∑ s ∈ (V \ e).powerset, (-1 : ℤ) ^ s.card * d s := by
      apply sum_congr rfl
      intro s hs
      by_cases hsr : s.card ≤ r
      · rw [ite_eq_left hsr]
        have hp : ((k - s.card).choose (r - s.card) : ℤ) * p s = d s := by
          dsimp [p, d]
          exact Int.mul_ediv_cancel' (hdiv s hsr)
        calc
          _ = (-1 : ℤ) ^ s.card * (((k - s.card).choose (r - s.card) : ℤ) * p s) := by ring
          _ = _ := by rw [hp]
      · have hd : d s = 0 :=
          integralDegree_eq_zero_of_card_lt V r f (by omega)
        simp [hsr, hd]
    _ = f e := integralDegree_inclusion_exclusion V r f he

end ExistenceOfDesigns.Uniform
