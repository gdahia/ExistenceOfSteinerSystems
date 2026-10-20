/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerFlatComposition
public import ExistenceOfSteinerSystems.UniformRefinerLogBudget

/-! # Enlarging common constants for finitely many flatness phases -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset

lemma refinementParticipation_mono_bound {ι : Type*} [DecidableEq ι]
    {C C' : ℕ} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : HasRefinementParticipation C R X Y H) (hC : C ≤ C') :
    HasRefinementParticipation C' R X Y H :=
  { h with
    piece_card := fun Q hQ => (h.piece_card Q hQ).trans hC
    old_degree := fun i hi => (h.old_degree i hi).trans hC
    remainder_degree := fun i hi => (h.remainder_degree i hi).trans hC
    degree := fun i hi => (h.degree i hi).trans (Nat.mul_le_mul_left 2 hC) }

lemma FlatRefinementCertificate.mono_constants {α ι : Type}
    [DecidableEq α] [DecidableEq ι] {r k i C C' μ M M' m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {V Z : Finset α} {D D' : ℝ}
    {p' : ι ⊕ Fin m → Finset α} {R T : Finset (ι ⊕ Fin m)}
    {H : Finset (Finset (ι ⊕ Fin m))}
    (h : FlatRefinementCertificate r k i C μ M p X V Z D m p' R T H)
    (hC : C ≤ C') (hM : M ≤ M') (hD : D ≤ D') :
    FlatRefinementCertificate r k i C' μ M' p X V Z D' m p' R T H :=
  { h with
    participation := refinementParticipation_mono_bound h.participation hC
    reserve_multiplicity := h.reserve_multiplicity.mono_bound hM
    reserve_degree := fun s hs => (h.reserve_degree s hs).trans hD
    family_degree := fun s hs => (h.family_degree s hs).trans hD }

lemma FlatRefinementStep.mono_budgets {r k i C C' μ b n₀ n₁ : ℕ}
    {M M' : ℕ → ℕ} {input input' output output' : ℕ → ℝ}
    (h : FlatRefinementStep r k i C μ b n₀ M input output)
    (hC : C ≤ C') (hn : n₀ ≤ n₁) (hM : ∀ n, M n ≤ M' n)
    (hin : ∀ n, input' n ≤ input n) (hout : ∀ n, output n ≤ output' n) :
    FlatRefinementStep r k i C' μ b n₁ M' input' output' := by
  intro α ι _ _ _ _ p X V Y Z hsize hYZ hZV hfrac hlocal hs hflat hμ hd
  obtain ⟨m, p', R, T, H, hc⟩ :=
    h α ι p X V Y Z (hn.trans hsize) hYZ hZV hfrac hlocal hs hflat hμ
      (fun s hsc => (hd s hsc).trans (hin V.card))
  exact ⟨m, p', R, T, H, hc.mono_constants hC (hM V.card) (hout V.card)⟩

end SteinerSystems.Uniform
