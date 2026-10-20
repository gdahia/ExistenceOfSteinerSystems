/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Tactic.Linarith -- shake: keep
public import ExistenceOfDesigns.UniformRefinerOmniBounds
public import ExistenceOfDesigns.UniformSparsity
public import ExistenceOfDesigns.UniformRefinerDegree
public import ExistenceOfDesigns.UniformRefinerLabelMap

/-! # Sparse labeled refiners supplied by quantitative omni-absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

lemma omni_family_subset_degree_le {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {r k C : ℕ} {p : ι → Finset α} {R X : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledOmniAbsorber r k p R X H) (hrk : r ≤ k)
    (hpart : ∀ i, Pseudorandom.degree H i ≤ C) (s : Finset α) (hs : s.card ≤ r) :
    refinementSubsetDegree p H s ≤ C * labeledSubsetDegree p (X ∪ R) s := by
  have hcover : H.filter (fun Q => s ⊆ Q.biUnion p) ⊆
      ((X ∪ R).filter (fun i => s ⊆ p i)).biUnion (fun i => H.filter (i ∈ ·)) := by
    intro Q hQ
    obtain ⟨hQH, hsQ⟩ := mem_filter.mp hQ
    obtain ⟨t, ht⟩ := h.cliques Q hQH
    have hst : s ⊆ t := hsQ.trans (biUnion_subset.mpr (fun i hi => ht.support_subset i hi))
    obtain ⟨e, hse, het, hecard⟩ := exists_subsuperset_card_eq hst hs (ht.card ▸ hrk)
    have heQ : e ∈ Q.image p := by
      rw [ht.edges]
      exact mem_powersetCard.mpr ⟨het, hecard⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp heQ
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨h.subset Q hQH hi, hse⟩,
      mem_filter.mpr ⟨hQH, hi⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ i ∈ (X ∪ R).filter (fun i => s ⊆ p i), (H.filter (i ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ (X ∪ R).filter (fun i => s ⊆ p i), C :=
      sum_le_sum (fun i _ => hpart i)
    _ = _ := by simp [labeledSubsetDegree, Nat.mul_comm]

/-- Both the edge supports and the vertex supports of refinement pieces have
arbitrarily small top codegree, with fixed piece and participation bounds. -/
def HasSparseLabeledRefiners (r k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard r →
      HasCodegreeBound r X (ρ * n) →
      ∃ m, ∃ p : Finset (Fin n) ⊕ Fin m → Finset (Fin n),
      ∃ R : Finset (Finset (Fin n) ⊕ Fin m),
      ∃ H : Finset (Finset (Finset (Fin n) ⊕ Fin m)),
        (∀ e, p (Sum.inl e) = e) ∧
        IsLabeledRefiner r k p R (X.map Function.Embedding.inl) H ∧
        (∀ e ∈ X.map Function.Embedding.inl ∪ R, (p e).card = r) ∧
        (∀ Q ∈ H, Q.card ≤ C) ∧
        (∀ e, Pseudorandom.degree H e ≤ C) ∧
        (∀ s, s.card = r - 1 →
          (labeledSubsetDegree p (X.map Function.Embedding.inl ∪ R) s : ℝ) ≤ δ * n) ∧
        (∀ s, s.card = r - 1 → (refinementSubsetDegree p H s : ℝ) ≤ δ * n)

theorem HasDenseSparseOmni.hasSparseLabeledRefiners {r k : ℕ} (hrk : r ≤ k)
    (h : HasDenseSparseOmni r k 1) : HasSparseLabeledRefiners r k := by
  classical
  obtain ⟨C, L, hC, A, hA, n₀, hd, hs⟩ := h
  refine ⟨max C (k.choose r), ?_⟩
  intro δ hδ
  let η : ℝ := δ / (2 * ((C : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨ρ₀, hρ₀, n₁, hstep⟩ := hs η hη
  let ρ := min ρ₀ η
  refine ⟨ρ, lt_min hρ₀ hη, ?_⟩
  filter_upwards [eventually_ge_atTop n₁] with n hn
  intro X hX hXdeg
  have hinput : ∀ e ∈ X, (id e).card = r ∧ id e ⊆ (univ : Finset (Fin n)) :=
    fun e he => ⟨(mem_powersetCard.mp (hX he)).2, subset_univ _⟩
  have hmult : HasSupportMultiplicity id X 1 := by
    intro e
    apply (card_le_card (show X.filter (id · = e) ⊆ {e} from ?_)).trans (by simp)
    intro f hf
    exact mem_singleton.mpr (mem_filter.mp hf).2
  have hdegree : ∀ s, s.card = r - 1 →
      (labeledSubsetDegree id X s : ℝ) ≤ ρ₀ * (univ : Finset (Fin n)).card := by
    intro s hsc
    have hh := (hXdeg s hsc).trans
      (mul_le_mul_of_nonneg_right (min_le_left ρ₀ η) (Nat.cast_nonneg n))
    simpa [labeledSubsetDegree, subsetDegree] using hh
  obtain ⟨m, p, R, H, hc⟩ := hstep (Fin n) (Finset (Fin n)) id X univ univ
    (by simpa using hn) Subset.rfl (by simp; omega) hinput hmult hdegree
  have hsmall : 2 * η * ((C : ℝ) + 1) = δ := by
    dsimp [η]
    field_simp
  have hsum : ∀ s, s.card = r - 1 →
      (labeledSubsetDegree p (X.map Function.Embedding.inl ∪ R) s : ℝ) ≤ 2 * η * n := by
    intro s hsc
    rw [labeledSubsetDegree_union p hc.omni.disjoint.symm,
      labeledSubsetDegree_map_preserving_support id p Function.Embedding.inl hc.roots,
      Nat.cast_add]
    have h1 : (labeledSubsetDegree id X s : ℝ) ≤ η * n :=
      (hXdeg s hsc).trans (mul_le_mul_of_nonneg_right (min_le_right ρ₀ η) (Nat.cast_nonneg n))
    have h2 : (labeledSubsetDegree p R s : ℝ) ≤ η * n := by
      simpa using hc.reserve_degree s hsc
    linarith
  refine ⟨m, p, R, H, hc.roots, hc.omni.toIsLabeledRefiner, hc.uniform, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨t, ht⟩ := hc.omni.cliques Q hQ
    have hcard : Q.card = k.choose r := by
      rw [← card_image_of_injOn ht.injective, ht.edges, card_powersetCard, ht.card]
    exact hcard.le.trans (le_max_right _ _)
  · intro e
    exact (hc.participation e).trans (le_max_left _ _)
  · intro s hsc
    have hcoeff : 2 * η ≤ δ := by nlinarith [Nat.cast_nonneg (α := ℝ) C]
    exact (hsum s hsc).trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n))
  · intro s hsc
    have hh := omni_family_subset_degree_le hc.omni hrk hc.participation s (by omega)
    have hh' : (refinementSubsetDegree p H s : ℝ) ≤
        C * labeledSubsetDegree p (X.map Function.Embedding.inl ∪ R) s := by exact_mod_cast hh
    have hb := mul_le_mul_of_nonneg_left (hsum s hsc) (Nat.cast_nonneg C)
    have hcoeff : (C : ℝ) * (2 * η) ≤ δ := by nlinarith
    have hfinal := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
    nlinarith

end ExistenceOfDesigns.Uniform
