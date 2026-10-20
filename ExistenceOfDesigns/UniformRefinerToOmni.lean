/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerToOmniDenseExistence
public import ExistenceOfDesigns.UniformRefinerToOmniCertificate
public import ExistenceOfDesigns.UniformRefinerCertificate

/-! # Converting bounded refiners into quantitative omni-absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter
universe u v

lemma RefinedOmniCertificate.mono_bounds {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {r k C M C' M' m : ℕ} {p : ι → Finset α} {X : Finset ι} {S P : Finset α}
    {D D' : ℝ} {p' : ι ⊕ Fin m → Finset α} {A : Finset (ι ⊕ Fin m)}
    {H : Finset (Finset (ι ⊕ Fin m))}
    (h : RefinedOmniCertificate r k C M p X S P D m p' A H)
    (hC : C ≤ C') (hM : M ≤ M') (hD : D ≤ D') :
    RefinedOmniCertificate r k C' M' p X S P D' m p' A H :=
  ⟨h.roots, h.new_labels, h.omni, h.uniform, h.ambient, h.fresh, h.old_card,
    fun e => (h.participation e).trans hC, fun e => (h.multiplicity e).trans hM,
    fun s hs => (h.reserve_degree s hs).trans hD⟩

/-- A bounded full refiner becomes a refined omni-absorber with additive constant
multiplicity loss and a constant factor in its degree budget. -/
theorem exists_refiner_to_omni_constants (r k C : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (A : ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type u) (ι : Type v) [DecidableEq α] [DecidableEq ι]
        (p : ι → Finset α) (X : Finset ι) (S P : Finset α) (D : ℝ) (M m : ℕ)
        (q : ι ⊕ Fin m → Finset α) (R : Finset (ι ⊕ Fin m))
        (H : Finset (Finset (ι ⊕ Fin m))),
        S.card = n → P ⊆ S → n ≤ 3*P.card → 1 ≤ D → D ≤ A*n →
        RefinedRefinerCertificate r k C M p X S P D m q R H →
        ∃ m', ∃ p' : ι ⊕ Fin m' → Finset α, ∃ R' H',
          RefinedOmniCertificate r k K (M+K) p X S P ((K:ℝ)*D) m' p' R' H' := by
  classical
  obtain ⟨B, L, T, hB, hL, hT, hplace⟩ :=
    exists_dense_placed_absorber_family_constants r k C hr hrk (2*A)
  let K := C+2+B*L+2*B*L*T
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  filter_upwards [hplace] with n hn
  intro α ι _ _ p X S P D M m q R H hS hPS hP hD hDsmall h
  let d := ⌈D⌉₊
  have hdpos : 0 < d := Nat.ceil_pos.mpr (by linarith)
  have hDd : D ≤ (d:ℝ) := Nat.le_ceil D
  have hdD : (d:ℝ) ≤ 2*D := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ D by linarith)
    dsimp [d]
    linarith
  have hdsmall : (d:ℝ) ≤ (2*A)*n := by nlinarith
  have hpieces : ∀ Q ∈ H.erase ∅, Q.card ≤ C ∧ Q.Nonempty ∧ IsLabeledDivisible r k q Q ∧
      ∀ i ∈ Q, (q i).card = r ∧ q i ⊆ S := by
    intro Q hQ
    obtain ⟨hne, hQH⟩ := mem_erase.mp hQ
    refine ⟨h.piece_card Q hQH, nonempty_iff_ne_empty.mpr hne, h.refiner.divisible Q hQH, ?_⟩
    intro i hi
    have hiXR := h.refiner.subset Q hQH hi
    exact ⟨h.uniform i hiXR, h.ambient i hiXR⟩
  have hfamily : ∀ s, s.card = r-1 →
      ((H.erase ∅).filter (fun Q => s ⊆ pieceVertex q Q)).card ≤ d := by
    intro s hs
    apply (Nat.cast_le (α := ℝ)).mp
    have hsub : ((H.erase ∅).filter (fun Q => s ⊆ pieceVertex q Q)).card ≤
        refinementSubsetDegree q H s := card_le_card (filter_subset_filter _ (erase_subset _ _))
    exact (Nat.cast_le.mpr hsub).trans ((h.family_degree s hs).trans hDd)
  obtain ⟨F, hfresh, hinc, hdeg⟩ := hn α (ι ⊕ Fin m) q (H.erase ∅) S P d
    hS hPS hP hdpos hdsmall hpieces hfamily
  have hsize : ∀ Q, F.size Q ≤ B := fun Q => (hfresh Q).2
  have hpart : ∀ i, Pseudorandom.degree (H.erase ∅) i ≤ K := by
    intro i
    have hm : Pseudorandom.degree (H.erase ∅) i ≤ Pseudorandom.degree H i :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    exact (hm.trans (h.participation i)).trans (by dsimp [K]; omega)
  have hadd : ∀ s, s.card = r-1 →
      (labeledSubsetDegree F.support F.addedReserve s : ℝ) ≤ (2*B*L*T:ℕ)*D := by
    intro s hs
    have hb := F.addedReserve_degree_of_incidence B L hsize hinc s
    have hb' := hb.trans (Nat.mul_le_mul_left (B*L) (hdeg s hs))
    calc
      _ ≤ ((B*L*(T*d):ℕ):ℝ) := Nat.cast_le.mpr hb'
      _ = (B*L*T:ℕ)*(d:ℝ) := by push_cast; ring
      _ ≤ (B*L*T:ℕ)*(2*D) := mul_le_mul_of_nonneg_left hdD (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  obtain ⟨m', p', R', H', hout⟩ := F.normalizedCertificate S P D ((2*B*L*T:ℕ)*D)
    h.roots h.new_labels h.refiner.erase_empty (by dsimp [K]; omega) hpart
    (fun Q hQ => h.old_card Q (mem_of_mem_erase hQ))
    (fun i hi => ⟨h.uniform i hi, h.ambient i hi⟩) h.fresh hPS
    (fun Q => (hfresh Q).1) h.multiplicity
    (F.addedReserve_multiplicity_of_incidence B L hsize hinc) h.reserve_degree hadd
  refine ⟨m', p', R', H', hout.mono_bounds le_rfl ?_ ?_⟩
  · dsimp [K]
    omega
  · have hcoeff : 1 + (2*B*L*T:ℕ) ≤ K := by dsimp [K]; omega
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcoeff :
      ((1+2*B*L*T:ℕ):ℝ) ≤ K) (show 0 ≤ D by linarith)
    push_cast at hh ⊢
    nlinarith

end ExistenceOfDesigns.Uniform
