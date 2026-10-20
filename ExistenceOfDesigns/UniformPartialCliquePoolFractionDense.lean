/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliquePoolDenseBudget
public import ExistenceOfDesigns.UniformPartialCliquePoolFractionExistence
public import ExistenceOfDesigns.UniformPartialCliquePoolLayers
public import ExistenceOfDesigns.UniformRootLayering

/-! # Dense bounded-root families embedded in a prescribed pool -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter
universe u v

/-- Linear root incidence is handled with a constant number of sparse layers. -/
theorem exists_dense_partialClique_pool_embedding_fraction_constants (r h N : ℕ)
    (hr : 0 < r) (hN : 0 < N) (b : ℕ) (hb : 0 < b) (A : ℝ) :
    ∃ L C : ℕ, 0 < L ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : Type u) [DecidableEq α] (ι : Type v) [DecidableEq ι]
        (V : Finset α) (I : Finset ι) (root : ι → Finset α) (Y : Finset α) (D : ℕ),
        V.card = n → Y ⊆ V → n ≤ b*Y.card → (∀ i ∈ I, root i ⊆ V) →
        0 < D → (D : ℝ) ≤ A*n →
        (∀ i ∈ I, r-1 ≤ (root i).card ∧ (root i).card ≤ h) →
        (∀ s, s.card = r-1 → (I.filter (fun i => s ⊆ root i)).card ≤ D) →
        ∃ fresh : ι → Finset α,
          (∀ i ∈ I, fresh i ⊆ Y ∧ Disjoint (root i) (fresh i) ∧ (fresh i).card = N) ∧
          (∀ e, (I.filter (fun i => e ∈ partialClique r (root i) (fresh i))).card ≤ L) ∧
          ∀ s, s.card = r-1 →
            subsetDegree (I.biUnion (fun i => partialClique r (root i) (fresh i))) s ≤ C*D := by
  obtain ⟨T, hT, ε, γ, hε, hγ, hembed⟩ :=
    exists_partialClique_pool_embedding_fraction_constants_on r h N hr hN b hb
  obtain ⟨l, q, hl, hq, hbudget⟩ := exists_sparse_layer_budget (h.choose (r-1)) A γ hγ
  refine ⟨q, q*T*2, hq, by positivity, ?_⟩
  filter_upwards [hembed, hbudget] with n hn hnb
  intro α _ ι _ V I root Y D hV hYV hY hrootV hD hDsmall hrootsize hdegree
  classical
  obtain ⟨hcap, hcapsmall, hcolors, hcaple⟩ := hnb D hD hDsmall
  obtain ⟨color, hcolor⟩ := exists_root_layers (r-1) h D (D/l+1) q hcolors I root
    (fun i hi => (hrootsize i hi).2) hdegree
  have heach (a : Fin q) : ∃ fresh : ι → Finset α,
      (∀ i ∈ I.filter (color · = a), fresh i ⊆ Y ∧ Disjoint (root i) (fresh i) ∧
        (fresh i).card = N ∧ Disjoint (partialClique r (root i) (fresh i)) ∅) ∧
      ((I.filter (color · = a)) : Set ι).Pairwise (fun i j =>
        Disjoint (partialClique r (root i) (fresh i)) (partialClique r (root j) (fresh j))) ∧
      ∀ s, s.card = r-1 → subsetDegree ((I.filter (color · = a)).biUnion
        (fun i => partialClique r (root i) (fresh i))) s ≤ T*(D/l+1) := by
    apply hn α ι V hV (I.filter (color · = a)) root (D/l+1) 0 ∅ Y hYV
      (fun i hi => hrootV i (mem_filter.mp hi).1) hY hcap hcapsmall
      (by simpa using mul_nonneg hε.le (Nat.cast_nonneg n)) (empty_subset _)
      (by simp [subsetDegree]) (fun i hi => hrootsize i (mem_filter.mp hi).1)
    intro s hs
    simpa only [filter_filter] using hcolor a s hs
  choose fresh hfresh hdisj hdeg using heach
  refine ⟨fun i => fresh (color i) i, ?_, layered_partialClique_incidence I root color fresh
    hdisj, ?_⟩
  · intro i hi
    have hh := hfresh (color i) i (mem_filter.mpr ⟨hi, rfl⟩)
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  · intro s hs
    calc
      _ ≤ q*(T*(D/l+1)) := layered_partialClique_degree I root color fresh hdeg s hs
      _ ≤ q*(T*(2*D)) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left T hcaple)
      _ = _ := by ring

end ExistenceOfDesigns.Uniform
