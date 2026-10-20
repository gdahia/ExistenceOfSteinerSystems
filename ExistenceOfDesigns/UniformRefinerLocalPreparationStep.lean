/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalPreparationExistence
public import ExistenceOfDesigns.UniformRefinerCompletionBounds

/-! # Preparing a flatness phase from the lower-uniformity existence step -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
omit [DecidableEq ι] in
lemma flat_link_support_subset {p : ι → Finset α} {X : Finset ι} {Y S : Finset α}
    {i : ℕ} (hflat : IsFlat p X Y i) (hS : S.card = i) (hSY : Disjoint S Y)
    {e : ι} (he : e ∈ labeledLinkEdges p X S) : p e \ S ⊆ Y := by
  have hout := flat_link_outside_eq hflat hS hSY he
  intro v hv
  obtain ⟨hve, hvS⟩ := mem_sdiff.mp hv
  by_contra hvY
  exact hvS (hout ▸ mem_sdiff.mpr ⟨hve, hvY⟩)

omit [Fintype α] [Fintype ι] in
/-- All geometric and label preparation follows from the lower omni step.
Only the numerical comparison with its local input budget is required. -/
theorem prepare_flat_phase_of_omni_step_with_link_budgets [Finite ι] [Finite α]
    {r k i M B μ D n₀ : ℕ}
    {multiplicity : ℕ → ℕ} {input output : ℕ → ℝ}
    (homni : RefinedOmniStep (r - i) (k - i) B μ n₀ multiplicity input output)
    (V Y Z : Finset α) (p : ι → Finset α) (X : Finset ι)
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hflat : IsFlat p X Y i)
    (hXV : ∀ e ∈ X, p e ⊆ V) (hXr : ∀ e ∈ X, (p e).card = r)
    (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (hn : n₀ ≤ Z.card) (hpool : Z.card ≤ 3 * (Z \ Y).card)
    (hbudget : ∀ S ∈ (V \ Z).powersetCard i, ∀ s, s.card = r - i - 1 →
      (labeledSubsetDegree (fun e => p e \ S) (labeledLinkEdges p X S) s : ℝ) ≤ input Z.card) :
    ∃ κ : Type, ∃ _ : Fintype κ, ∃ _ : DecidableEq κ,
      ∃ P : PreparedFlatPhase α (ι ⊕ κ) r k i (max (max (k.choose r) B) 1)
        ((M + 1) * k.choose r) (B * multiplicity Z.card) (B * μ) D
        (B * (D + ⌈output Z.card⌉₊)),
        P.placement.V = V ∧ P.placement.Y = Y ∧ P.placement.Z = Z ∧
        P.placement.input = X.map Function.Embedding.inl ∧
        (∀ e, P.placement.support (Sum.inl e) = p e) ∧
        (∀ S ∈ P.placement.centers, ∀ e ∈ P.reserve S, ∃ a, e = Sum.inr a) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  apply prepare_flat_phase_of_certificates V Y Z p X hi hir hrk hM hmod
    hYZ hZV hflat hXV hXr hμ hD
  intro S hS
  have hScard := (mem_powersetCard.mp hS).2
  have hSZ : Disjoint S Z :=
    disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hS).1
  apply homni α ι (fun e => p e \ S) (labeledLinkEdges p X S) Z (Z \ Y)
    hn sdiff_subset hpool
  · intro e he
    refine ⟨?_, (flat_link_support_subset hflat hScard (hSZ.mono_right hYZ) he).trans hYZ⟩
    simpa only [hScard] using labeledLink_uniform p X hXr S e he
  · exact labeledLink_multiplicity hμ S
  · intro s hs
    exact hbudget S hS s hs

omit [Fintype α] [Fintype ι] in
/-- All geometric and label preparation follows from the lower omni step.
Only the numerical comparison with its local input budget is required. -/
theorem prepare_flat_phase_of_omni_step [Finite ι] [Finite α] {r k i M B μ D n₀ : ℕ}
    {multiplicity : ℕ → ℕ} {input output : ℕ → ℝ}
    (homni : RefinedOmniStep (r - i) (k - i) B μ n₀ multiplicity input output)
    (V Y Z : Finset α) (p : ι → Finset α) (X : Finset ι)
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hflat : IsFlat p X Y i)
    (hXV : ∀ e ∈ X, p e ⊆ V) (hXr : ∀ e ∈ X, (p e).card = r)
    (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (hn : n₀ ≤ Z.card) (hpool : Z.card ≤ 3 * (Z \ Y).card)
    (hbudget : (D : ℝ) ≤ input Z.card) :
    ∃ κ : Type, ∃ _ : Fintype κ, ∃ _ : DecidableEq κ,
      ∃ P : PreparedFlatPhase α (ι ⊕ κ) r k i (max (max (k.choose r) B) 1)
        ((M + 1) * k.choose r) (B * multiplicity Z.card) (B * μ) D
        (B * (D + ⌈output Z.card⌉₊)),
        P.placement.V = V ∧ P.placement.Y = Y ∧ P.placement.Z = Z ∧
        P.placement.input = X.map Function.Embedding.inl ∧
        (∀ e, P.placement.support (Sum.inl e) = p e) ∧
        (∀ S ∈ P.placement.centers, ∀ e ∈ P.reserve S, ∃ a, e = Sum.inr a) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  apply prepare_flat_phase_of_omni_step_with_link_budgets homni V Y Z p X hi hir hrk hM hmod
    hYZ hZV hflat hXV hXr hμ hD hn hpool
  intro S hS s hs
  exact (Nat.cast_le.mpr (labeledLink_codegree hir S (mem_powersetCard.mp hS).2 hD s hs)).trans
    hbudget

omit [Fintype α] [Fintype ι] in
/-- In the dense case, link multiplicity controls the local input budget. -/
theorem prepare_flat_phase_of_omni_step_dense [Finite ι] [Finite α] {r k i M B μ D n₀ : ℕ}
    {multiplicity : ℕ → ℕ} {input output : ℕ → ℝ}
    (homni : RefinedOmniStep (r - i) (k - i) B μ n₀ multiplicity input output)
    (V Y Z : Finset α) (p : ι → Finset α) (X : Finset ι)
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hflat : IsFlat p X Y i)
    (hXV : ∀ e ∈ X, p e ⊆ V) (hXr : ∀ e ∈ X, (p e).card = r)
    (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (hn : n₀ ≤ Z.card) (hpool : Z.card ≤ 3 * (Z \ Y).card)
    (hbudget : (μ : ℝ) * Z.card ≤ input Z.card) :
    ∃ κ : Type, ∃ _ : Fintype κ, ∃ _ : DecidableEq κ,
      ∃ P : PreparedFlatPhase α (ι ⊕ κ) r k i (max (max (k.choose r) B) 1)
        ((M + 1) * k.choose r) (B * multiplicity Z.card) (B * μ) D
        (B * (D + ⌈output Z.card⌉₊)),
        P.placement.V = V ∧ P.placement.Y = Y ∧ P.placement.Z = Z ∧
        P.placement.input = X.map Function.Embedding.inl ∧
        (∀ e, P.placement.support (Sum.inl e) = p e) ∧
        (∀ S ∈ P.placement.centers, ∀ e ∈ P.reserve S, ∃ a, e = Sum.inr a) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  apply prepare_flat_phase_of_omni_step_with_link_budgets homni V Y Z p X hi hir hrk hM hmod
    hYZ hZV hflat hXV hXr hμ hD hn hpool
  intro S hS s hs
  have hScard := (mem_powersetCard.mp hS).2
  have hSZ : Disjoint S Z :=
    disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hS).1
  have hlinkV : ∀ e ∈ labeledLinkEdges p X S, p e \ S ⊆ Z := fun e he =>
    (flat_link_support_subset hflat hScard (hSZ.mono_right hYZ) he).trans hYZ
  have hlinkr : ∀ e ∈ labeledLinkEdges p X S, (p e \ S).card = r - i := by
    simpa only [hScard] using labeledLink_uniform p X hXr S
  have hb := root_codegree_le_multiplicity_order Z (labeledLinkEdges p X S)
    (fun e => p e \ S) (r - i) μ (by omega) hlinkV hlinkr
    (labeledLink_multiplicity hμ S) s hs
  have hb' : (labeledSubsetDegree (fun e => p e \ S) (labeledLinkEdges p X S) s : ℝ) ≤
      (μ : ℝ) * Z.card := by exact_mod_cast hb
  exact hb'.trans hbudget

end ExistenceOfDesigns.Uniform
