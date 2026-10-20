/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerFlatBudgets
public import ExistenceOfSteinerSystems.UniformRefinerCounts

/-! # Finite iteration through decreasing flatness ranks -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset

/-- A chain starts with flatness rank `t` at the innermost pool and ends with
all remainder supports in the outermost pool. -/
def FlatChainStep (r k t C μ b n₀ : ℕ) (M : ℕ → ℕ)
    (input output : ℕ → ℝ) : Prop :=
  ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι],
    ∀ (p : ι → Finset α) (X : Finset ι) (V : Finset α) (pool : ℕ → Finset α),
      n₀ ≤ V.card → Antitone pool → pool 0 ⊆ V →
      (∀ j < t, V.card ≤ b * (pool j \ pool (j + 1)).card ∧
        (pool j).card ≤ 3 * (pool j \ pool (j + 1)).card) →
      (∀ e ∈ X, (p e).card = r ∧ p e ⊆ V) →
      IsFlat p X (pool t) t → HasSupportMultiplicity p X μ →
      (∀ s, s.card = r - 1 → (labeledSubsetDegree p X s : ℝ) ≤ input V.card) →
      ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R T H,
        FlatRefinementCertificate r k 1 C μ (M V.card)
          p X V (pool 0) (output V.card) m p' R T H

theorem dense_flat_chain {r k q C μ b n₀ : ℕ} {M : ℕ → ℕ} {A : ℝ}
    (hr : 0 < r)
    (hphase : ∀ i, 0 < i → i ≤ q →
      FlatRefinementStep r k i C μ b n₀ M (fun n => μ * n) (fun n => A * n)) :
    ∀ t, 0 < t → t ≤ q →
      FlatChainStep r k t C μ b n₀ (fun n => t * M n)
        (fun n => μ * n) (fun n => t * A * n) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht htq α ι _ _ _ _ p X V pool hn hanti hpV hp hs hflat hμ hd
    classical
    obtain ⟨m₁, p₁, R₁, T₁, H₁, h₁⟩ := hphase (t + 1) (by omega) htq α ι
      p X V (pool (t + 1)) (pool t) hn (hanti (Nat.le_succ t))
      ((hanti (Nat.zero_le t)).trans hpV) (hp t (by omega)).1 (hp t (by omega)).2
      hs hflat hμ hd
    by_cases ht0 : t = 0
    · subst t
      exact ⟨m₁, p₁, R₁, T₁, H₁, by simpa using h₁⟩
    · have hT : ∀ e ∈ T₁, (p₁ e).card = r ∧ p₁ e ⊆ V :=
        fun e he => ⟨h₁.uniform e (h₁.refiner.remainder_subset he),
          h₁.ambient e (h₁.refiner.remainder_subset he)⟩
      have hTdegree : ∀ s, s.card = r - 1 →
          (labeledSubsetDegree p₁ T₁ s : ℝ) ≤ (μ : ℝ) * V.card := by
        intro s hsc
        have hh := labeled_codegree_le_multiplicity r μ hr p₁ T₁ V
          (fun e he => mem_powersetCard.mpr ⟨(hT e he).2, (hT e he).1⟩)
          h₁.remainder_multiplicity s hsc
        exact_mod_cast hh.trans_eq (Nat.mul_comm _ _)
      obtain ⟨m₂, p₂, R₂, T₂, H₂, h₂⟩ := ih (by omega) (by omega) α (ι ⊕ Fin m₁)
        p₁ T₁ V pool hn hanti hpV (fun j hj => hp j (by omega)) hT
        (by simpa using h₁.remainder_flat) h₁.remainder_multiplicity hTdegree
      obtain ⟨m, p', R, T, H, hc⟩ := h₁.trans h₂ (hanti (Nat.zero_le t))
      refine ⟨m, p', R, T, H, hc.enlarge ?_ ?_⟩
      · exact le_of_eq (by ring)
      · simp only [Nat.cast_add, Nat.cast_one]
        ring_nf
        exact le_rfl

theorem sparse_flat_chain {r k q C μ b : ℕ} {M : ℕ → ℕ}
    (hphase : ∀ i, 0 < i → i ≤ q → ∀ ε : ℝ, 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀,
        FlatRefinementStep r k i C μ b n₀ M
          (fun n => ρ * n) (fun n => ε * n)) :
    ∀ t, 0 < t → t ≤ q → ∀ ε : ℝ, 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀,
        FlatChainStep r k t C μ b n₀ (fun n => t * M n)
          (fun n => ρ * n) (fun n => ε * n) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht htq ε hε
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨ρ, hρ, n₀, h⟩ := hphase 1 (by omega) htq ε hε
      refine ⟨ρ, hρ, n₀, ?_⟩
      intro α ι _ _ _ _ p X V pool hn hanti hpV hp hs hflat hμ hd
      obtain ⟨m, p', R, T, H, hc⟩ := h α ι p X V (pool 1) (pool 0) hn
        (hanti (by omega)) hpV (hp 0 (by omega)).1 (hp 0 (by omega)).2
        hs hflat hμ hd
      exact ⟨m, p', R, T, H, by simpa using hc⟩
    · obtain ⟨ρ₀, hρ₀, n₀, htail⟩ := ih (by omega) (by omega) (ε / 2) (half_pos hε)
      let δ := min (ε / 2) (ρ₀ / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hρ₀)
      obtain ⟨ρ₁, hρ₁, n₁, hfirst⟩ := hphase (t + 1) (by omega) htq δ hδ
      let ρ := min ρ₁ (ρ₀ / 2)
      refine ⟨ρ, lt_min hρ₁ (half_pos hρ₀), max n₁ n₀, ?_⟩
      intro α ι _ _ _ _ p X V pool hn hanti hpV hp hs hflat hμ hd
      classical
      have hn₁ : n₁ ≤ V.card := (le_max_left _ _).trans hn
      have hn₀ : n₀ ≤ V.card := (le_max_right _ _).trans hn
      have hρfirst : ρ ≤ ρ₁ := min_le_left _ _
      have hρsmall : ρ ≤ ρ₀ / 2 := min_le_right _ _
      have hδsmall : δ ≤ ρ₀ / 2 := min_le_right _ _
      have hδε : δ ≤ ε / 2 := min_le_left _ _
      obtain ⟨m₁, p₁, R₁, T₁, H₁, h₁⟩ := hfirst α ι p X V
        (pool (t + 1)) (pool t) hn₁ (hanti (Nat.le_succ t))
        ((hanti (Nat.zero_le t)).trans hpV) (hp t (by omega)).1 (hp t (by omega)).2
        hs hflat hμ (fun s hsc => (hd s hsc).trans
          (mul_le_mul_of_nonneg_right hρfirst (Nat.cast_nonneg _)))
      have hT : ∀ e ∈ T₁, (p₁ e).card = r ∧ p₁ e ⊆ V :=
        fun e he => ⟨h₁.uniform e (h₁.refiner.remainder_subset he),
          h₁.ambient e (h₁.refiner.remainder_subset he)⟩
      have hTdegree : ∀ s, s.card = r - 1 →
          (labeledSubsetDegree p₁ T₁ s : ℝ) ≤ ρ₀ * V.card := by
        intro s hsc
        have hh := labeledSubsetDegree_mono p₁ h₁.refiner.remainder_subset s
        rw [labeledSubsetDegree_union p₁ h₁.refiner.disjoint.symm,
          labeledSubsetDegree_map_preserving_support p p₁ Function.Embedding.inl h₁.roots] at hh
        have hh' : (labeledSubsetDegree p₁ T₁ s : ℝ) ≤
            labeledSubsetDegree p X s + labeledSubsetDegree p₁ R₁ s := by exact_mod_cast hh
        have hd₁ := hd s hsc
        have hd₂ := h₁.reserve_degree s hsc
        have h1 := mul_le_mul_of_nonneg_right hρsmall (Nat.cast_nonneg (α := ℝ) V.card)
        have h2 := mul_le_mul_of_nonneg_right hδsmall (Nat.cast_nonneg (α := ℝ) V.card)
        linarith
      obtain ⟨m₂, p₂, R₂, T₂, H₂, h₂⟩ := htail α (ι ⊕ Fin m₁) p₁ T₁ V pool
        hn₀ hanti hpV (fun j hj => hp j (by omega)) hT
        (by simpa using h₁.remainder_flat) h₁.remainder_multiplicity hTdegree
      obtain ⟨m, p', R, T, H, hc⟩ := h₁.trans h₂ (hanti (Nat.zero_le t))
      refine ⟨m, p', R, T, H, hc.enlarge ?_ ?_⟩
      · exact le_of_eq (by ring)
      · have := mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg (α := ℝ) V.card)
        linarith

end SteinerSystems.Uniform
