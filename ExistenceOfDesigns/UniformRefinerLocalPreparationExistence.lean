/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalPreparationCertificate
public import ExistenceOfDesigns.UniformRefinerLocalPreparationPhase

/-! # Preparing an entire phase from lower-uniformity omni-absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
/-- Lower omni certificates at all centers produce private finite auxiliary
labels and the complete data for the common permutation-placement step. -/
theorem prepare_flat_phase_of_certificates [Finite ι] [Finite α] {r k i M B U μ D : ℕ} {DA : ℝ}
    (V Y Z : Finset α) (p : ι → Finset α) (X : Finset ι)
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hflat : IsFlat p X Y i)
    (hXV : ∀ e ∈ X, p e ⊆ V) (hXr : ∀ e ∈ X, (p e).card = r)
    (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (hlocal : ∀ S ∈ (V \ Z).powersetCard i,
      ∃ m, ∃ q : ι ⊕ Fin m → Finset α, ∃ A H,
        RefinedOmniCertificate (r - i) (k - i) B U (fun e => p e \ S)
          (labeledLinkEdges p X S) Z (Z \ Y) DA m q A H) :
    ∃ κ : Type, ∃ _ : Fintype κ, ∃ _ : DecidableEq κ,
      ∃ P : PreparedFlatPhase α (ι ⊕ κ) r k i (max (max (k.choose r) B) 1)
        ((M + 1) * k.choose r) (B * U) (B * μ) D (B * (D + ⌈DA⌉₊)),
        P.placement.V = V ∧ P.placement.Y = Y ∧ P.placement.Z = Z ∧
        P.placement.input = X.map Function.Embedding.inl ∧
        (∀ e, P.placement.support (Sum.inl e) = p e) ∧
        (∀ S ∈ P.placement.centers, ∀ e ∈ P.reserve S, ∃ a, e = Sum.inr a) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  classical
  let I := (V \ Z).powersetCard i
  have hlocal' (S : ↥I) := hlocal S S.property
  choose m q A H hc using hlocal'
  let κ (S : ↥I) := LocalExtensionAux α ι (m S) M
  have hprepared (S : ↥I) : Nonempty
      (PreparedLocalRefiner α ι (κ S) r k i (max (max (k.choose r) B) 1)
        ((M + 1) * k.choose r) (B * U) (B * μ) (B * (D + ⌈DA⌉₊))
        S Y Z p (labeledLinkEdges p X S)) := by
    exact (hc S).prepare_local hi hir hrk hM hmod S Y Z
      (mem_powersetCard.mp S.property).2
      (disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp S.property).1)
      p X (q S) (A S) (H S) hμ hD
  let F (S : ↥I) := Classical.choice (hprepared S)
  obtain ⟨P, hP⟩ := prepare_flat_phase V Y Z p X hi hir hrk hYZ hZV hflat hXV hXr hD κ F
  exact ⟨Sigma κ, inferInstance, inferInstance, P, hP⟩

end ExistenceOfDesigns.Uniform
