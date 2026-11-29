/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.SparseConversion
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.WeakStep
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.Finite
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.LoadSum
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Iteration.Terminal
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Sparse refiners from finite weak refinement

The weak refinement step has the constant `weakRefinementConstant k ≤ 2 ^ (8 * k ^ 2)` above the
pool size `8 * k + 8`. Iterating it and closing the terminal remainder gives labeled refiners
whose pieces and participations are at most `2 ^ (48 * k ^ 4)`, at every relative degree
`ρ ≤ (δ / 2 ^ (2 ^ 8 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)`.

## Main statements

* `HasWeakPairRefineDown.toSparse`: the weak refinement step gives sparse pair refiners with the
  explicit constants of `HasSparsePairRefiners`.
-/

public section
namespace ExistenceOfSteinerSystems
open Finset

private lemma labeled_pair_card_le_real_degree {α ι : Type*}
    [DecidableEq α] (p : ι → Finset α)
    (X : Finset ι) (S : Finset α) (d : ℝ)
    (hs : ∀ i ∈ X, p i ∈ S.powersetCard 2)
    (hd : ∀ v ∈ S, (labeledPairDegree p X v : ℝ) ≤ d) :
    (X.card : ℝ) ≤ S.card * d := by
  have hsum : (X.card : ℝ) * 2 = ∑ v ∈ S, (labeledPairDegree p X v : ℝ) := by
    exact_mod_cast (sum_labeled_pair_degrees p X S hs).symm
  have hle : (∑ v ∈ S, (labeledPairDegree p X v : ℝ)) ≤ S.card * d := by
    calc
      _ ≤ ∑ _v ∈ S, d := sum_le_sum hd
      _ = _ := by simp
  have hx : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  linarith

private lemma nine_le_sq_and_nine_mul_sq_le_pow_four {k : ℕ} (hk : 3 ≤ k) :
    9 ≤ k ^ 2 ∧ 9 * k ^ 2 ≤ k ^ 4 := by
  have h9 : 9 ≤ k ^ 2 := by nlinarith
  exact ⟨h9, by nlinarith⟩

/-- The terminal remainder bound `q * (8 * k + 8).choose 2` is at most `40 * k ^ 4`. -/
private lemma multiplicityPacketSize_mul_choose_le {k : ℕ} (hk : 3 ≤ k) :
    multiplicityPacketSize k * (8 * k + 8).choose 2 ≤ 40 * k ^ 4 := by
  have hchoose : (8 * k + 8).choose 2 = (4 * k + 4) * (8 * k + 7) := by
    rw [Nat.choose_two_right, (by omega : 8 * k + 8 - 1 = 8 * k + 7)]
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  grw [hchoose, multiplicityPacketSize_le k hk]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le j, pow_pos (by omega : 0 < j) 4]

/-- The piece, participation and degree constant of the labeled refiners. -/
private lemma labeled_refiner_constant_le {k : ℕ} (hk : 3 ≤ k) :
    max (weakRefinementConstant k + multiplicityPacketSize k * (8 * k + 8).choose 2)
      (2 * weakRefinementConstant k + 2 ^ (multiplicityPacketSize k * (8 * k + 8).choose 2)) ≤
      2 ^ (48 * k ^ 4) := by
  have hB := multiplicityPacketSize_mul_choose_le hk
  obtain ⟨h9, h94⟩ := nine_le_sq_and_nine_mul_sq_le_pow_four hk
  have hC : weakRefinementConstant k ≤ 2 ^ (40 * k ^ 4) := by
    grw [(by omega : weakRefinementConstant k ≤ weakRefinementConstant k + 2),
      weakRefinementConstant_add_two_le hk]
    exact Nat.pow_le_pow_right (by norm_num) (by linarith)
  have h2B : 2 ^ (multiplicityPacketSize k * (8 * k + 8).choose 2) ≤ 2 ^ (40 * k ^ 4) :=
    Nat.pow_le_pow_right (by norm_num) hB
  have hBlt := (Nat.lt_two_pow_self :
    multiplicityPacketSize k * (8 * k + 8).choose 2 < 2 ^ (multiplicityPacketSize k *
      (8 * k + 8).choose 2))
  have h48 : 2 ^ (40 * k ^ 4) * 4 ≤ 2 ^ (48 * k ^ 4) := by
    rw [(by ring : 48 * k ^ 4 = 40 * k ^ 4 + 8 * k ^ 4), pow_add]
    exact Nat.mul_le_mul_left _ ((by norm_num : 4 ≤ 2 ^ 2).trans
      (Nat.pow_le_pow_right (by norm_num) (by linarith)))
  exact max_le (by omega) (by omega)

/-- If `2 ^ (128 * k ^ 4) * ρ ≤ η ^ (8 * k ^ 2 + 1)`, the potential of an iteration of the weak
step from initial degree `d ≤ ρ * n` is at most `η / 2 * n`. -/
private lemma refinerPotential_weakRefinementConstant_le {k n d : ℕ} {ρ η : ℝ} (hk : 3 ≤ k)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hρη : 2 ^ (128 * k ^ 4) * ρ ≤ η ^ (8 * k ^ 2 + 1))
    (hn : 1 ≤ ρ * n) (hd : d ≤ ρ * n) :
    refinerPotential (weakRefinementConstant k) (multiplicityPacketSize k) n d ≤ η / 2 * n := by
  set C := weakRefinementConstant k
  set q := multiplicityPacketSize k
  obtain ⟨h9, h94⟩ := nine_le_sq_and_nine_mul_sq_le_pow_four hk
  have hρ : 0 ≤ ρ := by
    by_contra hneg
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hC₂ : C + 2 ≤ 2 ^ (8 * k ^ 2) := weakRefinementConstant_add_two_le hk
  have hq : q + 1 ≤ 2 ^ k ^ 2 := by
    have hq₀ : q ≤ k * (k - 1) := multiplicityPacketSize_le k hk
    grw [hq₀, ← (Nat.lt_two_pow_self : k ^ 2 < 2 ^ k ^ 2)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hCq : 16 * C * (q + 1) + 2 ≤ 2 ^ (10 * k ^ 2) := by
    calc
      16 * C * (q + 1) + 2 ≤ 16 * 2 ^ (8 * k ^ 2) * 2 ^ k ^ 2 := by
        grw [← hq, ← hC₂]
        nlinarith
      _ = 2 ^ (8 * k ^ 2 + k ^ 2 + 4) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hP : 8 * C * (2 ^ (10 * k ^ 2)) ^ (8 * k ^ 2) ≤ 2 ^ (128 * k ^ 4) := by
    calc
      8 * C * (2 ^ (10 * k ^ 2)) ^ (8 * k ^ 2) ≤ 8 * 2 ^ (8 * k ^ 2) * (2 ^ (10 * k ^ 2)) ^
          (8 * k ^ 2) := by gcongr; omega
      _ = 2 ^ (8 * k ^ 2 + 80 * k ^ 4 + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hCpos : (0 : ℝ) < C := by exact_mod_cast weakRefinementConstant_pos k
  set x : ℝ := 8 * C * (q + 1) / η
  have hx : 0 < x := by positivity
  have hJ := lt_two_pow_log_ceil_add_one x
  have hJ' := two_pow_log_ceil_add_one_le hx
  rw [div_lt_iff₀ hη] at hJ
  apply refinerPotential_le (J := Nat.log 2 ⌈x⌉₊ + 1) (by nlinarith)
  have h2x : 2 * x + 2 ≤ 2 ^ (10 * k ^ 2) / η := by
    rw [le_div_iff₀ hη, add_mul, mul_assoc, div_mul_cancel₀ _ hη.ne']
    have : (16 * C * (q + 1) + 2 : ℝ) ≤ 2 ^ (10 * k ^ 2) := by exact_mod_cast hCq
    nlinarith
  have hA : ((C : ℝ) + 2) ^ (Nat.log 2 ⌈x⌉₊ + 1) ≤ (2 ^ (10 * k ^ 2) / η) ^ (8 * k ^ 2) := by
    calc
      ((C : ℝ) + 2) ^ (Nat.log 2 ⌈x⌉₊ + 1) ≤ ((2 : ℝ) ^ (8 * k ^ 2)) ^ (Nat.log 2 ⌈x⌉₊ + 1) := by
        gcongr
        exact_mod_cast hC₂
      _ = ((2 : ℝ) ^ (Nat.log 2 ⌈x⌉₊ + 1)) ^ (8 * k ^ 2) := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := by
        gcongr
        exact hJ'.trans h2x
  have hP' : (8 * C * (2 ^ (10 * k ^ 2)) ^ (8 * k ^ 2) : ℝ) ≤ 2 ^ (128 * k ^ 4) := by
    exact_mod_cast hP
  have hfinal : 8 * C * (2 ^ (10 * k ^ 2)) ^ (8 * k ^ 2) * ρ / η ^ (8 * k ^ 2) ≤ η := by
    rw [div_le_iff₀ (by positivity), ← pow_succ']
    nlinarith [mul_le_mul_of_nonneg_right hP' hρ]
  calc
    2 * (C * (d + 1)) * ((C : ℝ) + 2) ^ (Nat.log 2 ⌈x⌉₊ + 1) ≤
        2 * (C * (2 * ρ * n)) * (2 ^ (10 * k ^ 2) / η) ^ (8 * k ^ 2) := by
      gcongr
      linarith
    _ = 8 * C * (2 ^ (10 * k ^ 2)) ^ (8 * k ^ 2) * ρ / η ^ (8 * k ^ 2) * n / 2 := by
      rw [div_pow]
      ring
    _ ≤ η * n / 2 := by gcongr
    _ = η / 2 * n := by ring

/-- A power of a quotient by `c ≥ 1` is at most a lower power of the numerator divided by `c`. -/
private lemma div_pow_le_pow_div {x c : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hc : 1 ≤ c) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≠ 0) : (x / c) ^ b ≤ x ^ a / c := by
  rw [div_pow]
  exact div_le_div₀ (pow_nonneg hx a) (pow_le_pow_of_le_one hx hx₁ hab) (by positivity)
    (le_self_pow₀ hc hb)

/-- The closed-form density bound gives the density bound of
`refinerPotential_weakRefinementConstant_le` at `η = δ / (2 * (2 ^ (48 * k ^ 4) + 1))`. -/
private lemma two_pow_mul_le_pow_of_le {k : ℕ} {ρ δ : ℝ} (hk : 3 ≤ k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hρδ : ρ ≤ (δ / 2 ^ (2 ^ 8 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)) :
    2 ^ (128 * k ^ 4) * ρ ≤ (δ / (2 * (2 ^ (48 * k ^ 4) + 1))) ^ (8 * k ^ 2 + 1) := by
  obtain ⟨h9, h94⟩ := nine_le_sq_and_nine_mul_sq_le_pow_four hk
  have hD : (1 : ℝ) ≤ 2 * (2 ^ (48 * k ^ 4) + 1) := by
    have : (0 : ℝ) ≤ 2 ^ (48 * k ^ 4) := by positivity
    linarith
  have hDc : 2 * ((2 : ℝ) ^ (48 * k ^ 4) + 1) * 2 ^ (128 * k ^ 4) ≤ 2 ^ (2 ^ 8 * k ^ 4) := by
    have h1 : (1 : ℝ) ≤ 2 ^ (48 * k ^ 4) := one_le_pow₀ (by norm_num)
    calc
      2 * ((2 : ℝ) ^ (48 * k ^ 4) + 1) * 2 ^ (128 * k ^ 4) ≤
          2 * (2 * 2 ^ (48 * k ^ 4)) * 2 ^ (128 * k ^ 4) := by gcongr; linarith
      _ = 2 ^ (176 * k ^ 4 + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by linarith)
  have hstep : δ / 2 ^ (2 ^ 8 * k ^ 4) ≤ δ / (2 * (2 ^ (48 * k ^ 4) + 1)) / 2 ^ (128 * k ^ 4) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) hDc
  have hx₁ : δ / (2 * (2 ^ (48 * k ^ 4) + 1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hδ₁.trans hD)
  grw [hρδ, hstep, div_pow_le_pow_div (by positivity) hx₁ (one_le_pow₀ (by norm_num))
    (by nlinarith : 8 * k ^ 2 + 1 ≤ 2 ^ 4 * k ^ 2) (by positivity)]
  rw [mul_div_cancel₀ _ (by positivity)]

/-- The weak refinement step gives labeled refiners whose pieces and participations are at most
`2 ^ (48 * k ^ 4)`, at relative degree `δ`, for graphs of relative maximum degree
`ρ ≤ (δ / 2 ^ (2 ^ 8 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)` on at least `1 / ρ` vertices. -/
private lemma HasWeakPairRefineDown.hasSparseLabeledPairRefinersAt {k n : ℕ} {ρ δ : ℝ}
    (hk : 3 ≤ k) (h : HasWeakPairRefineDown k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hρδ : ρ ≤ (δ / 2 ^ (2 ^ 8 * k ^ 4)) ^ (2 ^ 4 * k ^ 2)) (hn : 1 ≤ ρ * n) :
    HasSparseLabeledPairRefinersAt k (2 ^ (48 * k ^ 4)) ρ δ n := by
  classical
  let q := multiplicityPacketSize k
  let B := q * (8 * k + 8).choose 2
  let D : ℕ := 2 ^ (48 * k ^ 4)
  have hCD : weakRefinementConstant k ≤ D :=
    ((Nat.le_add_right _ _).trans (le_max_left _ _)).trans (labeled_refiner_constant_le hk)
  have hBD : B ≤ D := ((Nat.le_add_left _ _).trans (le_max_left _ _)).trans
    (labeled_refiner_constant_le hk)
  have hpartD : 2 * weakRefinementConstant k + 2 ^ B ≤ D :=
    (le_max_right _ _).trans (labeled_refiner_constant_le hk)
  let η : ℝ := δ / (2 * (D + 1))
  have hη : 0 < η := by positivity
  have hηeq : (D + 1 : ℝ) * η = δ / 2 := by
    simp only [η]
    field_simp
  have hDη : (D : ℝ) * η ≤ δ / 2 := by nlinarith
  have hηδ : η ≤ δ / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hρη : 2 ^ (128 * k ^ 4) * ρ ≤ η ^ (8 * k ^ 2 + 1) := by
    simpa [η, D] using two_pow_mul_le_pow_of_le hk hδ hδ₁ hρδ
  have hη₁ : η ≤ 1 := by linarith
  have hρ : ρ ≤ η / 2 := by
    have h1 : η ^ (8 * k ^ 2 + 1) ≤ η := pow_le_of_le_one hη.le hη₁ (by positivity)
    have h2 : (2 : ℝ) ≤ 2 ^ (128 * k ^ 4) :=
      le_self_pow₀ (by norm_num) (by positivity)
    have h3 : 0 ≤ ρ := by
      by_contra hneg
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hn₁ : (1 : ℝ) ≤ n := by nlinarith
  have hnδ : 2 ≤ δ * n := by nlinarith
  intro X hX hXd
  let d := ⌊ρ * n⌋₊
  have hd (v : Fin n) : Pseudorandom.degree X v ≤ d := Nat.le_floor (hXd v)
  have hdr : (d : ℝ) ≤ ρ * n := Nat.floor_le (by linarith)
  have hq : ∀ e, (X.filter (id · = e)).card ≤ q := by
    intro e
    have hsub : X.filter (id · = e) ⊆ {e} := by
      intro f hf
      exact mem_singleton.mpr (mem_filter.mp hf).2
    have hle := card_le_card hsub
    have hpos := multiplicityPacketSize_pos k hk
    change 0 < q at hpos
    simpa only [card_singleton] using hle.trans
      (show ({e} : Finset (Finset (Fin n))).card ≤ q by simp only [card_singleton]; omega)
  obtain ⟨r⟩ := exists_bounded_refinement (weakRefinementConstant_pos k) (by omega) h n (Fin n)
    (Finset (Fin n)) id X univ d (by simp) (fun e he => hX he) hq hd
  let E := X.map (Function.Embedding.inl : Finset (Fin n) ↪
    Finset (Fin n) ⊕ Fin r.m) ∪ r.reserve
  let H := r.family ∪ terminalRefinerFamily k r.support r.remainder
  have hfull : IsLabeledPairRefiner k r.support r.reserve
      (X.map Function.Embedding.inl) H := r.refiner.finish
  have hparts : ∀ i ∈ E, Pseudorandom.degree H i ≤ D := by
    intro i hi
    have ht := terminal_refiner_label_degree (k := k) (p := r.support)
      r.family r.remainder_card i
    exact ht.trans ((Nat.add_le_add_right (r.participation.degree i hi) _).trans hpartD)
  have hEdegree (v : Fin n) : (labeledPairDegree r.support E v : ℝ) ≤ η * n := by
    change (labeledPairDegree r.support
      (X.map Function.Embedding.inl ∪ r.reserve) v : ℝ) ≤ _
    rw [labeledPairDegree_union _ r.refiner.disjoint.symm,
      labeledPairDegree_map_preserving_support id r.support Function.Embedding.inl
        r.old_support, Nat.cast_add]
    have hR := (r.degree_bound v).trans
      (refinerPotential_weakRefinementConstant_le hk hη hη₁ hρη hn hdr)
    have hxx := hXd v
    change (labeledPairDegree id X v : ℝ) ≤ ρ * n at hxx
    nlinarith
  have hEcard : (E.card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    have hh := labeled_pair_card_le_real_degree r.support E univ (η * n)
      r.supported (fun v _ => hEdegree v)
    simp only [card_univ, Fintype.card_fin] at hh
    exact hh.trans_eq (by ring)
  refine ⟨r.m, r.support, r.reserve, H, r.old_support, hfull, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (mem_powersetCard.mp (r.supported i hi)).2
  · intro Q hQ
    exact (terminal_refiner_piece_card r.participation.piece_card r.remainder_card Q hQ).trans
      (max_le hCD hBD)
  · exact hparts
  · intro v
    grw [hEdegree v]
    gcongr
    linarith
  · have hRc : r.reserve.card ≤ E.card := card_le_card subset_union_right
    grw [hRc, hEcard]
    gcongr
    linarith
  · have hHc := family_card_le_one_add_participation H E D hfull.subset hparts
    have hHcr : (H.card : ℝ) ≤ 1 + (E.card : ℝ) * D := by exact_mod_cast hHc
    have hEc := mul_le_mul_of_nonneg_right hEcard (Nat.cast_nonneg D)
    have hDc := mul_le_mul_of_nonneg_right hDη (sq_nonneg (n : ℝ))
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hδnn := mul_le_mul_of_nonneg_left hnn hδ.le
    nlinarith

/-- `k ^ 5 + 8` is at most `2 ^ k ^ 4`. -/
private lemma pow_five_add_eight_le {k : ℕ} (hk : 3 ≤ k) : k ^ 5 + 8 ≤ 2 ^ k ^ 4 := by
  have hk₅ : k ^ 5 ≤ 2 ^ (5 * k) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5
  have h8 : 8 ≤ 2 ^ (5 * k) := (by norm_num : 8 ≤ 2 ^ 3).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨h9, h94⟩ := nine_le_sq_and_nine_mul_sq_le_pow_four hk
  calc
    k ^ 5 + 8 ≤ 2 ^ (5 * k + 1) := by rw [pow_succ 2 (5 * k)]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- The finite weak refinement step supplies sparse pair refiners with explicit constants. -/
theorem HasWeakPairRefineDown.toSparse {k : ℕ} (hk : 3 ≤ k)
    (h : HasWeakPairRefineDown k) : HasSparsePairRefiners k := by
  intro δ hδ hδ₁ n hn
  obtain ⟨h9, h94⟩ := nine_le_sq_and_nine_mul_sq_le_pow_four hk
  have hk₄ : k ^ 4 + 3 ≤ 2 ^ k ^ 4 := by
    grw [← pow_five_add_eight_le hk, Nat.pow_le_pow_right (by omega : 1 ≤ k) (by norm_num : 4 ≤ 5)]
    omega
  have hk₅ : ((k : ℝ) ^ 5 + 8) ≤ 2 ^ k ^ 4 := by exact_mod_cast pow_five_add_eight_le hk
  have hk₄' : ((k : ℝ) ^ 4 + 3) ≤ 2 ^ k ^ 4 := by exact_mod_cast hk₄
  have hD : (1 : ℝ) ≤ 2 ^ (48 * k ^ 4) := one_le_pow₀ (by norm_num)
  have hden : (2 : ℝ) ^ 10 * (2 ^ (48 * k ^ 4) + 1) * (k ^ 4 + 3) * (k ^ 5 + 1) *
      2 ^ (2 ^ 8 * k ^ 4) ≤ 2 ^ (2 ^ 9 * k ^ 4) := by
    calc
      (2 : ℝ) ^ 10 * (2 ^ (48 * k ^ 4) + 1) * (k ^ 4 + 3) * (k ^ 5 + 1) *
          2 ^ (2 ^ 8 * k ^ 4) ≤
          2 ^ 10 * (2 * 2 ^ (48 * k ^ 4)) * 2 ^ k ^ 4 * 2 ^ k ^ 4 * 2 ^ (2 ^ 8 * k ^ 4) := by
        gcongr <;> linarith
      _ = 2 ^ (306 * k ^ 4 + 11) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by linarith)
  have hden₁ : (1 : ℝ) ≤ 2 ^ 10 * (2 ^ (48 * k ^ 4) + 1) * (k ^ 4 + 3) * (k ^ 5 + 1) := by
    calc
      (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 5]
  have hρn : 1 ≤ (δ / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2) * n := by
    rw [← inv_div, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
    exact hn
  have hρδ : (δ / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2) ≤ δ / 2 ^ (2 ^ 9 * k ^ 4) :=
    pow_le_of_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (hδ₁.trans (one_le_pow₀ (by norm_num)))) (by positivity)
  have hδn : (2 : ℝ) ^ (2 ^ 9 * k ^ 4) ≤ δ * n := by
    rw [le_div_iff₀ (by positivity)] at hρδ
    calc
      (2 : ℝ) ^ (2 ^ 9 * k ^ 4) = 2 ^ (2 ^ 9 * k ^ 4) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (2 ^ 9 * k ^ 4) * ((δ / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2) * n) := by gcongr
      _ = (δ / 2 ^ (2 ^ 9 * k ^ 4)) ^ (2 ^ 4 * k ^ 2) * 2 ^ (2 ^ 9 * k ^ 4) * n := by ring
      _ ≤ δ * n := by gcongr
  refine HasSparseLabeledPairRefinersAt.toSimple (C := 2 ^ (48 * k ^ 4)) hk hδ hδ₁ ?_ ?_ ?_
  · refine h.hasSparseLabeledPairRefinersAt hk (by positivity) ?_ ?_ hρn
    · push_cast
      exact (div_le_one (by positivity)).mpr (hδ₁.trans hden₁)
    · gcongr ?_ ^ _
      push_cast
      rw [div_div]
      exact div_le_div_of_nonneg_left hδ.le (by positivity) hden
  · calc
      2 ^ (48 * k ^ 4) * (k ^ 4 + 2) ≤ 2 ^ (48 * k ^ 4) * 2 ^ k ^ 4 := by gcongr; omega
      _ = 2 ^ (48 * k ^ 4 + k ^ 4) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by linarith)
  · calc
      16 * ((2 ^ (48 * k ^ 4) : ℕ) + 1 : ℝ) * (k ^ 4 + 3) * (k ^ 5 + 8) ≤
          16 * (2 * 2 ^ (48 * k ^ 4)) * 2 ^ k ^ 4 * 2 ^ k ^ 4 := by
        push_cast
        gcongr
        linarith
      _ = 2 ^ (50 * k ^ 4 + 5) := by ring
      _ ≤ 2 ^ (2 ^ 9 * k ^ 4) := pow_le_pow_right₀ (by norm_num) (by linarith)
      _ ≤ δ * n := hδn

end ExistenceOfSteinerSystems
