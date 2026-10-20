/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module
public import ExistenceOfDesigns.UniformRefinerLocalPreparationStep
public import ExistenceOfDesigns.UniformRefinerPhaseResult

/-! # A concrete flatness phase from lower-uniformity omni-absorbers -/
@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- The participation bound for the lower-flat refinement phase. -/
def lowerFlatParticipation (r k B q : ℕ) : ℕ := max (max (max (k.choose r) B) 1) (2 * 2 ^ (2 *
    q + 1))
/-- The support multiplicity bound for the lower-flat refinement phase. -/
noncomputable def lowerFlatMultiplicity (r k b B q μ U D n : ℕ) (DA : ℝ) : ℕ :=
  let M := ⌈(((q + 1) * k.choose r : ℕ) : ℝ) * phasePlacementMultiplicity r k b (B * U) (B * μ) D
    (B * (D + ⌈DA⌉₊)) n⌉₊
  M + q * (μ + M)
/-- The degree cost of the lower-flat refinement phase. -/
noncomputable def lowerFlatCost (r k b B q μ U D n : ℕ) (DA : ℝ) : ℝ :=
  let K : ℕ := (q + 1) * k.choose r
  let d := phasePlacementDegree r k b (B * U) (B * μ) D (B * (D + ⌈DA⌉₊)) n
  max ((q + 1) * (K * d) + q * D) (d + (2 * 2 ^ (2 * q + 1) * (q + 1) : ℕ) * (D + K * d))

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
lemma exists_lower_flat_phase_of_certificates [Finite ι] [Finite α] {r k i q B U μ D b : ℕ} {DA : ℝ}
    (V Y Z : Finset α) (p : ι → Finset α) (X : Finset ι)
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hq : 0 < q) (hqμ : q ≤ μ)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ q)
    (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hflat : IsFlat p X Y i)
    (hXV : ∀ e ∈ X, p e ⊆ V) (hXr : ∀ e ∈ X, (p e).card = r)
    (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (hb : 0 < b) (hn : 0 < V.card) (hW : V.card ≤ b * (Z \ Y).card) (hWr : 2 * r ≤ (Z \ Y).card)
    (hlocal : ∀ S ∈ (V \ Z).powersetCard i,
      ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ A H,
        RefinedOmniCertificate (r - i) (k - i) B U (fun e => p e \ S)
          (labeledLinkEdges p X S) Z (Z \ Y) DA m p' A H) :
    ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R T H,
      FlatRefinementCertificate r k i (lowerFlatParticipation r k B q) μ
        (lowerFlatMultiplicity r k b B q μ U D V.card DA) p X V Z
        (lowerFlatCost r k b B q μ U D V.card DA) m p' R T H := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  classical
  obtain ⟨κ, hκ, dκ, F, hV, hY, hZ, hX, hroot, hnew⟩ :=
    prepare_flat_phase_of_certificates V Y Z p X hi hir hrk hq hmod hYZ hZV hflat
      hXV hXr hμ hD hlocal
  let : Fintype κ := hκ
  let : DecidableEq κ := dκ
  have hroots : ∀ e, F.placement.support (Sum.inl e) = p e := hroot
  have hnew' : ∀ S ∈ F.placement.centers, ∀ e ∈ F.reserve S, ∃ a, e = Sum.inr a := hnew
  have hF := F.exists_capped_placement p X hX hroots hnew' hir hq hqμ hmod hμ hb
    (by simpa only [hV] using hn) (by simpa only [hV, hY, hZ] using hW)
    (by simpa only [hY, hZ] using hWr)
  simpa only [hV, hZ, lowerFlatParticipation, lowerFlatMultiplicity, lowerFlatCost] using hF

omit [Fintype α] [Fintype ι] in
lemma exists_lower_flat_phase_of_omni_step [Finite ι] [Finite α] {r k i q B μ D b n₀ : ℕ}
    {mult : ℕ → ℕ} {input output : ℕ → ℝ}
    (homni : RefinedOmniStep (r - i) (k - i) B μ n₀ mult input output)
    (V Y Z : Finset α) (p : ι → Finset α) (X : Finset ι)
    (hi : 0 < i) (hir : i < r) (hrk : r ≤ k) (hq : 0 < q) (hqμ : q ≤ μ)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ q)
    (hYZ : Y ⊆ Z) (hZV : Z ⊆ V) (hflat : IsFlat p X Y i)
    (hXV : ∀ e ∈ X, p e ⊆ V) (hXr : ∀ e ∈ X, (p e).card = r)
    (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (hb : 0 < b) (hn : 0 < V.card) (hW : V.card ≤ b * (Z \ Y).card)
    (hWr : 2 * r ≤ (Z \ Y).card) (hnZ : n₀ ≤ Z.card) (hpool : Z.card ≤ 3 * (Z \ Y).card)
    (hbudget : (D : ℝ) ≤ input Z.card ∨ (μ : ℝ) * Z.card ≤ input Z.card) :
    ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R T H,
      FlatRefinementCertificate r k i (lowerFlatParticipation r k B q) μ
        (lowerFlatMultiplicity r k b B q μ (mult Z.card) D V.card (output Z.card)) p X V Z
        (lowerFlatCost r k b B q μ (mult Z.card) D V.card (output Z.card)) m p' R T H := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  apply exists_lower_flat_phase_of_certificates V Y Z p X hi hir hrk hq hqμ hmod
    hYZ hZV hflat hXV hXr hμ hD hb hn hW hWr
  intro S hS
  have hScard := (mem_powersetCard.mp hS).2
  have hSZ : Disjoint S Z := disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hS).1
  have hlinkV : ∀ e ∈ labeledLinkEdges p X S, p e \ S ⊆ Z := fun e he =>
    (flat_link_support_subset hflat hScard (hSZ.mono_right hYZ) he).trans hYZ
  have hlinkr : ∀ e ∈ labeledLinkEdges p X S, (p e \ S).card = r - i := by
    simpa only [hScard] using labeledLink_uniform p X hXr S
  apply homni α ι (fun e => p e \ S) (labeledLinkEdges p X S) Z (Z \ Y)
    hnZ sdiff_subset hpool
  · exact fun e he => ⟨hlinkr e he, hlinkV e he⟩
  · exact labeledLink_multiplicity hμ S
  · intro s hs
    rcases hbudget with hd | hm
    · exact (Nat.cast_le.mpr (labeledLink_codegree hir S hScard hD s hs)).trans hd
    · have hb := root_codegree_le_multiplicity_order Z (labeledLinkEdges p X S)
        (fun e => p e \ S) (r - i) μ (by omega) hlinkV hlinkr (labeledLink_multiplicity hμ S) s hs
      have hb' : (labeledSubsetDegree (fun e => p e \ S) (labeledLinkEdges p X S) s : ℝ) ≤ (μ :
          ℝ) * Z.card := by exact_mod_cast hb
      exact hb'.trans hm

end ExistenceOfDesigns.Uniform
