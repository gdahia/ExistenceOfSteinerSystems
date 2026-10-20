/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformCliqueReserve
public import ExistenceOfDesigns.RandomSubset
public import ExistenceOfDesigns.UniformDivisibility

/-!
# Choosing a clique reserve

A random colour class of edges simultaneously has small codegrees and
many completions of every edge to a clique. The finite theorem records the
explicit union-bound condition needed for this conclusion.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset Pseudorandom

lemma complete_uniform_star_card (n r : ℕ) (hr : 0 < r)
    {s : Finset (Fin n)} (hs : s ∈ (univ : Finset (Fin n)).powersetCard (r - 1)) :
    (((univ : Finset (Fin n)).powersetCard r).filter (s ⊆ ·)).card = n - (r - 1) := by
  rw [card_filter_powersetCard_subset s univ r (subset_univ _) (by
    rw [(mem_powersetCard.mp hs).2]; omega), (mem_powersetCard.mp hs).2]
  simp only [card_univ, Fintype.card_fin, show r - (r - 1) = 1 by omega,
    Nat.choose_one_right]

lemma fullCliqueReserve_card_fin {n r k : ℕ} (hr : 0 < r) (hk : r ≤ k) {e : Finset (Fin n)}
    (he : e ∈ (univ : Finset (Fin n)).powersetCard r) :
    (cliqueReserveChoices univ r k (univ.powersetCard r) e).card =
      (n - r).choose (k - r) := by
  simpa only [card_univ, Fintype.card_fin] using cliqueReserveChoices_full_card hr hk he

lemma fullCliqueReserve_degree_fin {n r k : ℕ} (hr : 0 < r) (hk : r < k) (e f : Finset (Fin n)) :
    (degree (cliqueReserveChoices univ r k (univ.powersetCard r) e) f : ℝ) ≤
      ((n - (r + 1)).choose (k - (r + 1)) : ℝ) := by
  exact_mod_cast (by
    simpa only [card_univ, Fintype.card_fin] using
      cliqueReserveChoices_max_degree (univ : Finset (Fin n)) hr hk
        (univ.powersetCard r) e f)

/-- A reserve with many completions through every edge and controlled maximum degree.
`μ` is the expected number of completions and `τ` the expected reserve degree.
The hypothesis bounds the probability that any of their concentration estimates fails. -/
theorem exists_cliqueReserve_of_probability_bound
    (n r k m : ℕ) (hr : 0 < r) (hk : r < k) (hn : k ≤ n) (hm : 0 < m) :
    let D : ℝ := (n - r).choose (k - r)
    let C : ℝ := (n - (r + 1)).choose (k - (r + 1))
    let t : ℕ := k.choose r - 1
    let s : ℝ := (n - (r - 1) : ℕ)
    let μ : ℝ := D * (1 / (m : ℝ)) ^ t
    let τ : ℝ := s / m
    (n.choose r : ℝ) * (2 * Real.exp (-((μ / 2) ^ 2 /
      (2 * (C * (D * t) / m + C * (μ / 2)))))) +
      (n.choose (r - 1) : ℝ) * (2 * Real.exp (-(τ ^ 2 / (2 * (s / m + τ))))) < 1 →
    ∃ R : Finset (Finset (Fin n)), R ⊆ univ.powersetCard r ∧
      (∀ v : Finset (Fin n), v.card = r - 1 → (subsetDegree R v : ℝ) ≤ 2 * τ) ∧
      ∀ e ∈ univ.powersetCard r, μ / 2 ≤ (cliqueReserveChoices univ r k R e).card := by
  classical
  intro D C t s μ τ hprob
  let E := (univ : Finset (Fin n)).powersetCard r
  let J := (univ : Finset (Fin n)).powersetCard (r - 1)
  let S : {v // v ∈ J} → Finset (Finset (Fin n)) := fun v => E.filter (v.val ⊆ ·)
  let A : {e // e ∈ E} → Finset (Finset (Finset (Fin n))) :=
    fun e => cliqueReserveChoices univ r k E e.val
  let B : {v // v ∈ J} → Finset (Finset (Finset (Fin n))) := fun v => singletonFamily (S v)
  have hDpos : 0 < D := by
    dsimp [D]
    exact_mod_cast (Nat.choose_pos (show k - r ≤ n - r by omega))
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast (Nat.choose_pos (show k - (r + 1) ≤ n - (r + 1) by omega))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hμpos : 0 < μ := mul_pos hDpos (pow_pos (div_pos zero_lt_one hmpos) t)
  have hτpos : 0 < τ := div_pos (by
    dsimp [s]
    exact_mod_cast (show 0 < n - (r - 1) by omega)) hmpos
  have hcardA : ∀ e, (A e).card = (n - r).choose (k - r) :=
    fun e => fullCliqueReserve_card_fin hr (by omega) e.property
  have hcardB : ∀ v, (B v).card = n - (r - 1) := by
    intro v
    exact (singletonFamily_card (S v)).trans (complete_uniform_star_card n r hr v.property)
  have hdegB : ∀ v f, (degree (B v) f : ℝ) ≤ 1 := by
    intro v f
    change (degree (singletonFamily (S v)) f : ℝ) ≤ 1
    rw [singletonFamily_degree]
    split_ifs <;> norm_num
  obtain ⟨R, hRE, hA, hB⟩ :=
    exists_subset_preserving_two_uniform_counts E m hm A B t 1
      ((n - r).choose (k - r)) (n - (r - 1)) C 1 (μ / 2) τ
      (fun _ _ hQ => cliqueReserveChoices_subset hQ)
      (fun v _ hQ => singletonFamily_subset (filter_subset _ _) hQ)
      (fun _ _ hQ => cliqueReserveChoices_size hQ)
      (fun v => singletonFamily_uniform (S v))
      hcardA hcardB hCpos zero_lt_one
      (fun e f => fullCliqueReserve_degree_fin hr hk e.val f) hdegB
      (div_pos hμpos (by norm_num)) hτpos (by
        simpa only [Fintype.card_coe, E, J, card_powersetCard, card_univ, Fintype.card_fin,
          Nat.cast_one, mul_one, one_mul] using hprob)
  refine ⟨R, hRE, ?_, ?_⟩
  · intro v hv
    let v' : {v // v ∈ J} := ⟨v, mem_powersetCard.mpr ⟨subset_univ _, hv⟩⟩
    have h := (abs_lt.mp (hB v')).2
    change (((singletonFamily (S v')).filter (· ⊆ R)).card : ℝ) -
      s * (1 / (m : ℝ)) ^ 1 < τ at h
    rw [singletonFamily_filter_card, pow_one] at h
    have heq : S v' ∩ R = R.filter (v ⊆ ·) := by
      ext e
      simp only [S, v', mem_inter, mem_filter]
      have he : e ∈ R → e ∈ E := fun he => hRE he
      tauto
    rw [heq] at h
    change (subsetDegree R v : ℝ) - s * (1 / (m : ℝ)) < τ at h
    have hτ : s * (1 / (m : ℝ)) = τ := by dsimp [τ]; ring
    rw [hτ] at h
    linarith
  · intro e he
    have h := (abs_lt.mp (hA ⟨e, he⟩)).1
    change -(μ / 2) < (((cliqueReserveChoices univ r k E e).filter (· ⊆ R)).card : ℝ) -
      D * (1 / (m : ℝ)) ^ t at h
    rw [cliqueReserveChoices_filter] at h
    change -(μ / 2) < (cliqueReserveChoices univ r k R e).card - μ at h
    linarith

end ExistenceOfDesigns.Uniform
