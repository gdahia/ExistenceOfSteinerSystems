/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformColoredPartialCliqueFamily
public import ExistenceOfDesigns.UniformGroupedPartialCliqueEmbedding

/-! # Placing one color class of grouped requests -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

/-- The requests whose color index is below the specified threshold. -/
def coloredRequests (I : Finset τ) {q : ℕ} (color : τ → Fin q) (t : ℕ) : Finset τ :=
  I.filter (fun j => (color j : ℕ) < t)

lemma coloredRequests_succ (I : Finset τ) {q : ℕ} (color : τ → Fin q) (t : ℕ) :
    coloredRequests I color (t + 1) = coloredRequests I color t ∪
      I.filter (fun j => (color j : ℕ) = t) := by
  ext j
  by_cases hj : j ∈ I
  · simp only [coloredRequests, mem_filter, mem_union, hj, true_and]
    omega
  · simp [coloredRequests, hj]

omit [DecidableEq τ] in
lemma coloredRequests_disjoint (I : Finset τ) {q : ℕ} (color : τ → Fin q) (t : ℕ) :
    Disjoint (coloredRequests I color t) (I.filter (fun j => (color j : ℕ) = t)) := by
  apply disjoint_left.mpr
  intro j hj hj'
  have := (mem_filter.mp hj).2
  have := (mem_filter.mp hj').2
  omega

namespace ColoredPartialCliquePlacement

omit [DecidableEq ι] [DecidableEq τ] in
theorem next_color {r N h C q t D B K : ℕ}
    (hr : 0 < r) (ht : t ≤ q)
    (V : Finset α) (I : Finset τ) (J : Finset ι)
    (group : τ → Finset ι) (root : τ → Finset α) (roots : ι → Finset α)
    (color : τ → Fin q) (F : Finset (Finset α))
    (E : ColoredPartialCliquePlacement r N (h + t * N) D V (coloredRequests I color t)
      J group root roots F)
    (hF : F ⊆ V.powersetCard r)
    (hFdegree : ∀ s, s.card = r - 1 → subsetDegree F s ≤ D)
    (hgroup : ∀ j ∈ I, (group j).Nonempty ∧ (group j).card ≤ C ∧ group j ⊆ J)
    (hcolor : ∀ j ∈ I, ∀ l ∈ I, j ≠ l → color j = color l → Disjoint (group j) (group l))
    (hroot : ∀ j ∈ I, ∀ i ∈ group j, root j ⊆ roots i)
    (hsize : ∀ i ∈ J, r - 1 ≤ (roots i).card)
    (hDT : D ≤ K * D + C)
    (hbudget : (r * 2 ^ (h + q * N)) * (2 * D + (2 ^ (r - 1) * (K * D + C)) * (h + q * N + N))
        * V.card ^ (N - 1) * (K * D) +
      C * (r * 2 ^ (h + q * N) * 2 ^ N) * D * V.card ^ N < (V.card - C * (h + q * N)).choose N
          * (K * D))
    (hB : D + (2 ^ (r - 1) * (K * D + C)) * (h + t * N + N + 1) ≤ B) :
    Nonempty (ColoredPartialCliquePlacement r N (h + (t + 1) * N) B V
      (coloredRequests I color (t + 1)) J group root roots F) := by
  classical
  let A := I.filter (fun j => (color j : ℕ) = t)
  have hAI : A ⊆ I := filter_subset _ _
  have holdI : coloredRequests I color t ⊆ I := filter_subset _ _
  have hgroupJ : A.biUnion group ⊆ J := by
    intro i hi
    obtain ⟨j, hj, hi⟩ := mem_biUnion.mp hi
    exact (hgroup j (hAI hj)).2.2 hi
  have hrootW : ∀ j ∈ A, ∀ i ∈ group j, root j ⊆ E.workingRoots i := by
    intro j hj i hi
    exact (hroot j (hAI hj) i hi).trans (E.roots_subset i ((hgroup j (hAI hj)).2.2 hi))
  have hrequestV : ∀ j ∈ coloredRequests I color t, root j ⊆ V := by
    intro j hj
    obtain ⟨i, hi⟩ := (hgroup j (holdI hj)).1
    have hiJ := (hgroup j (holdI hj)).2.2 hi
    exact (hroot j (holdI hj) i hi).trans ((E.roots_subset i hiJ).trans (E.working_subset i hiJ))
  have hused := E.used_subset hrequestV
  have hforbidden : ∀ s ⊆ V, s.card = r - 1 →
      subsetDegree (F ∪ (coloredRequests I color t).biUnion
        (fun j => partialClique r (root j) (E.fresh j))) s ≤ 2 * D := by
    intro s _ hs
    exact (subsetDegree_union_le _ _ s).trans (by
      have hh := Nat.add_le_add (hFdegree s hs) (E.degree s hs)
      simpa only [two_mul] using hh)
  have hgroups : (A : Set τ).Pairwise (fun j l => Disjoint (group j) (group l)) := by
    intro j hj l hl hjl
    apply hcolor j (hAI hj) l (hAI hl) hjl
    apply Fin.ext
    exact (mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm
  have hrootcard : ∀ i ∈ A.biUnion group,
      r - 1 ≤ (E.workingRoots i).card ∧ (E.workingRoots i).card ≤ h + q * N := by
    intro i hi
    have hiJ := hgroupJ hi
    exact ⟨(hsize i hiJ).trans (card_le_card (E.roots_subset i hiJ)),
      (E.working_card i hiJ).trans (Nat.add_le_add_left (Nat.mul_le_mul_right N ht) h)⟩
  have hdegree : ∀ s, s.card = r - 1 →
      ((A.biUnion group).filter (fun i => s ⊆ E.workingRoots i)).card ≤ D := by
    intro s hs
    exact (card_le_card (filter_subset_filter _ hgroupJ)).trans (E.working_degree s hs)
  obtain ⟨G⟩ := exists_grouped_partialClique_pool_embeddings_of_budget V V group root E.workingRoots
    (F ∪ (coloredRequests I color t).biUnion (fun j => partialClique r (root j) (E.fresh j)))
    r N (h + q * N) C D (2 * D) (K * D) hr hDT Subset.rfl
    (union_subset hF hused) hforbidden hbudget A hgroups
    (fun j hj => ⟨(hgroup j (hAI hj)).1, (hgroup j (hAI hj)).2.1⟩)
    hrootW (fun i hi => E.working_subset i (hgroupJ hi)) hrootcard hdegree
  have E' := E.extend A (K * D + C) (coloredRequests_disjoint I color t) G
    (fun j hj => ⟨(hgroup j (hAI hj)).1, (hgroup j (hAI hj)).2.2⟩) hrootW hr B hB
  have hsizeeq : h + t * N + N = h + (t + 1) * N := by ring
  rw [hsizeeq, ← coloredRequests_succ] at E'
  exact ⟨E'⟩

end ColoredPartialCliquePlacement
end ExistenceOfDesigns.Uniform
