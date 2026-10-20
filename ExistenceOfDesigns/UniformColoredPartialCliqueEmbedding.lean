/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformColoredPartialCliqueStep

/-! # Iterating the grouped placement over a finite color palette -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

omit [DecidableEq ι] [DecidableEq τ] in
theorem exists_colored_partialClique_placement_of_budget
    (r N h C q K L D : ℕ) (hr : 0 < r) (hL : 0 < L)
    (V : Finset α) (I : Finset τ) (J : Finset ι)
    (group : τ → Finset ι) (root : τ → Finset α) (roots : ι → Finset α)
    (color : τ → Fin q) (F : Finset (Finset α))
    (hF : F ⊆ V.powersetCard r)
    (hFdegree : ∀ s, s.card = r - 1 → subsetDegree F s ≤ D)
    (hgroup : ∀ j ∈ I, (group j).Nonempty ∧ (group j).card ≤ C ∧ group j ⊆ J)
    (hcolor : ∀ j ∈ I, ∀ l ∈ I, j ≠ l → color j = color l → Disjoint (group j) (group l))
    (hroot : ∀ j ∈ I, ∀ i ∈ group j, root j ⊆ roots i)
    (hrootV : ∀ i ∈ J, roots i ⊆ V)
    (hsize : ∀ i ∈ J, r - 1 ≤ (roots i).card ∧ (roots i).card ≤ h)
    (hdegree : ∀ s, s.card = r - 1 → (J.filter (fun i => s ⊆ roots i)).card ≤ D)
    (hbudget : ∀ t ≤ q, L ^ t * D ≤ K * (L ^ t * D) + C ∧
      (r * 2 ^ (h + q * N)) * (2 * (L ^ t * D) + (2 ^ (r - 1) * (K * (L ^ t * D) + C)) * (h + q
          * N + N)) *
          V.card ^ (N - 1) * (K * (L ^ t * D)) +
        C * (r * 2 ^ (h + q * N) * 2 ^ N) * (L ^ t * D) * V.card ^ N <
          (V.card - C * (h + q * N)).choose N * (K * (L ^ t * D)))
    (hgrowth : ∀ t ≤ q, L ^ t * D + (2 ^ (r - 1) * (K * (L ^ t * D) + C)) * (h + t * N + N + 1)
        ≤ L ^ (t + 1) * D) :
    Nonempty (ColoredPartialCliquePlacement r N (h + q * N) (L ^ q * D) V I J group root roots
        F) := by
  classical
  have hind : ∀ t, t ≤ q → Nonempty (ColoredPartialCliquePlacement r N (h + t * N) (L ^ t * D)
      V (coloredRequests I color t) J group root roots F) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hempty : coloredRequests I color 0 = ∅ := by simp [coloredRequests]
      rw [hempty]
      simp only [zero_mul, add_zero, pow_zero, one_mul]
      refine ⟨⟨fun _ => ∅, roots, by simp, by simp, by simp, by simp, by simp,
        ?_, ?_, by simp, hrootV, (fun i hi => (hsize i hi).2), hdegree⟩⟩
      · intro s hs
        simp [subsetDegree]
      · intro i _
        exact Subset.rfl
    | succ t ih =>
      intro ht
      have htq : t ≤ q := by omega
      obtain ⟨E⟩ := ih htq
      have hDmono : D ≤ L ^ t * D := Nat.le_mul_of_pos_left D (pow_pos hL t)
      exact E.next_color hr htq V I J group root roots color F hF
        (fun s hs => (hFdegree s hs).trans hDmono) hgroup hcolor hroot
        (fun i hi => (hsize i hi).1) (hbudget t htq).1 (hbudget t htq).2 (hgrowth t htq)
  have hall : coloredRequests I color q = I := by
    apply filter_eq_self.mpr
    intro j _
    exact (color j).isLt
  simpa only [hall] using hind q le_rfl

end ExistenceOfDesigns.Uniform
