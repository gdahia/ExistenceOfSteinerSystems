/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerEdgePushCap
public import ExistenceOfDesigns.UniformRefinerFlatBudgets
public import ExistenceOfDesigns.UniformRefinerPacket

/-! # The first dense and sparse flatness step -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- The first flatness step has constant reserve multiplicity and linear
codegree cost for every integer input degree bound. -/
theorem exists_first_flat_constants (r k μ b : ℕ) (hb : 0 < b)
    (hr : 0 < r) (hk : r < k) (hpacket : multiplicityPacketSize r k ≤ μ) :
    ∃ C K : ℕ, 0 < C ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
        (p : ι → Finset α) (X : Finset ι) (V U Z : Finset α) (D : ℕ),
        V.card = n → U ⊆ V → U ⊆ Z → n ≤ b*U.card → 0 < D →
        (∀ e ∈ X, (p e).card = r ∧ p e ⊆ V) → HasSupportMultiplicity p X μ →
        (∀ s, s.card = r-1 → labeledSubsetDegree p X s ≤ D) →
        ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R T H,
          FlatRefinementCertificate r k r C μ C p X V Z ((K*D:ℕ):ℝ) m p' R T H := by
  let M := multiplicityPacketSize r k
  have hM : 0 < M := multiplicityPacketSize_pos r k hk.le
  have hmod : ∀ j < r, (k-j).choose (r-j) ∣ M := modulus_dvd_multiplicityPacketSize r k
  obtain ⟨q, K, hq, hK, hp⟩ := exists_edgePush_pool_refiner_fraction_constants
    r k M μ b hb hr hk hM hmod
  let C := max (edgePushCapParticipation r k M) (edgePushCapMultiplicity μ M (μ+q))
  let K' := edgePushCapDegree r k M K
  have hC : 0 < C := lt_of_lt_of_le (by
    unfold edgePushCapParticipation
    exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)) (le_max_left _ _)
  have hK' : 0 < K' := by
    apply hK.trans_le
    exact (Nat.le_add_right _ _).trans (le_max_right _ _)
  refine ⟨C, K', hC, hK', ?_⟩
  filter_upwards [hp] with n hn
  intro α ι _ _ _ _ p X V U Z D hV hUV hUZ hfrac hD hs hμ hd
  have hphase := hn α ι V X p U D hV hUV hfrac hD
    (fun e he => (hs e he).2) (fun e he => (hs e he).1) hμ hd
  obtain ⟨m, p', R, T, H, hc⟩ := hphase.cap hr hM hpacket hmod hUZ hμ hd
  exact ⟨m, p', R, T, H, hc.mono_constants (le_max_left _ _) (le_max_right _ _) le_rfl⟩

/-- Uniformity `r` starts the flatness induction by pushing each input edge
into a private clique completion and then capping the remainder. -/
theorem has_first_flat_refinement (r k μ b : ℕ) (hb : 0 < b)
    (hr : 0 < r) (hk : r < k) (hpacket : multiplicityPacketSize r k ≤ μ) :
    HasDenseSparseFlatRefinement r k r μ b := by
  obtain ⟨C, K, hC, hK, hp⟩ := exists_first_flat_constants r k μ b hb hr hk hpacket
  obtain ⟨nbase, hnbase⟩ := eventually_atTop.mp hp
  have hKreal : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hμ : 0 < μ := (multiplicityPacketSize_pos r k hk.le).trans_le hpacket
  have hstep (a : ℝ) (ha : 0 < a) : ∃ n₁,
      FlatRefinementStep r k r C μ b n₁ (refinerLogBudget C 0)
        (fun n => a*n) (fun n => (2*K:ℕ)*a*n) := by
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1/a)
    refine ⟨max nbase n₁, ?_⟩
    intro α ι _ _ _ _ p X V Y Z hn hYZ hZV hfrac _ hs _ hmult hd
    have hnbase' : nbase ≤ V.card := (le_max_left _ _).trans hn
    have hn₁' : n₁ ≤ V.card := (le_max_right _ _).trans hn
    have haV : 1 ≤ a*(V.card:ℝ) := by
      have hh : 1/a < (V.card:ℝ) := hn₁.trans_le (Nat.cast_le.mpr hn₁')
      have := (div_lt_iff₀ ha).mp hh
      nlinarith
    let D := ⌈a*(V.card:ℝ)⌉₊
    have hDpos : 0 < D := Nat.ceil_pos.mpr (by linarith)
    have hDupper : (D:ℝ) ≤ 2*(a*(V.card:ℝ)) := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ a*(V.card:ℝ) by positivity)
      dsimp [D]
      linarith
    have hinput : ∀ s, s.card = r-1 → labeledSubsetDegree p X s ≤ D := by
      intro s hsr
      apply (Nat.cast_le (α := ℝ)).mp
      exact (hd s hsr).trans (Nat.le_ceil _)
    obtain ⟨m, p', R, T, H, hc⟩ := hnbase V.card hnbase' α ι p X V (Z \ Y) Z D rfl
      (sdiff_subset.trans hZV) sdiff_subset hfrac hDpos hs hmult hinput
    refine ⟨m, p', R, T, H, hc.mono_constants le_rfl ?_ ?_⟩
    · simp [refinerLogBudget]
    · have hh := mul_le_mul_of_nonneg_left hDupper (Nat.cast_nonneg K)
      push_cast at hh ⊢
      nlinarith
  obtain ⟨ndense, hdense⟩ := hstep μ (Nat.cast_pos.mpr hμ)
  refine ⟨C, 0, hC, (2*K:ℕ)*(μ:ℝ), by positivity, ndense, hdense, ?_⟩
  intro ε hε
  let ρ := ε/((2*K:ℕ):ℝ)
  have hρ : 0 < ρ := div_pos hε (by positivity)
  obtain ⟨nsparse, hsparse⟩ := hstep ρ hρ
  refine ⟨ρ, hρ, nsparse, ?_⟩
  have heq : (fun n : ℕ => ((2*K:ℕ):ℝ)*ρ*n) = (fun n : ℕ => ε*n) := by
    funext n
    dsimp [ρ]
    field_simp
  simpa only [heq] using hsparse

end ExistenceOfDesigns.Uniform
