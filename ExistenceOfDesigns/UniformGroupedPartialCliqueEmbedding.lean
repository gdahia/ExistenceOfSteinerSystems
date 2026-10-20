/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformGroupedPartialCliqueExtend
public import ExistenceOfDesigns.UniformGroupedPartialCliqueBudget

/-! # Simultaneous partial-clique embeddings with shared groups -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

omit [DecidableEq τ] in
theorem exists_grouped_partialClique_pool_embeddings_of_budget
    (V Y : Finset α) (group : τ → Finset ι) (root : τ → Finset α)
    (roots : ι → Finset α) (Fset : Finset (Finset α)) (r N h C D F T : ℕ)
    (hr : 0 < r) (hDT : D ≤ T + C) (hY : Y ⊆ V)
    (hFset : Fset ⊆ V.powersetCard r)
    (hF : ∀ s ⊆ V, s.card = r - 1 → subsetDegree Fset s ≤ F)
    (hbudget : (r * 2 ^ h) * (F + (2 ^ (r - 1) * (T + C)) * (h + N)) * V.card ^ (N - 1) * T +
      C * (r * 2 ^ h * 2 ^ N) * D * V.card ^ N < (Y.card - C * h).choose N * T) :
    ∀ I : Finset τ,
      (I : Set τ).Pairwise (fun j l => Disjoint (group j) (group l)) →
      (∀ j ∈ I, (group j).Nonempty ∧ (group j).card ≤ C) →
      (∀ j ∈ I, ∀ i ∈ group j, root j ⊆ roots i) →
      (∀ i ∈ I.biUnion group, roots i ⊆ V) →
      (∀ i ∈ I.biUnion group, r - 1 ≤ (roots i).card ∧ (roots i).card ≤ h) →
      (∀ s, s.card = r - 1 → ((I.biUnion group).filter (fun i => s ⊆ roots i)).card ≤ D) →
      Nonempty (GroupedPartialCliqueEmbedding r N (T + C) I group root roots Y Fset) := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ _
    refine ⟨⟨fun _ => ∅, fun _ => ∅, by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
    intro J U _ _
    simp [mixedDegree]
  | @insert j I hj ih =>
    intro hgroups hgroup hroot hroots hsize hD
    have hsub : I.biUnion group ⊆ (insert j I).biUnion group := by
      intro i hi
      obtain ⟨l, hl, hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨l, mem_insert_of_mem hl, hi⟩
    have hrootsI : ∀ i ∈ I.biUnion group, roots i ⊆ V := fun i hi => hroots i (hsub hi)
    have hsizeI : ∀ i ∈ I.biUnion group, r - 1 ≤ (roots i).card ∧ (roots i).card ≤ h :=
      fun i hi => hsize i (hsub hi)
    have hDI : ∀ s, s.card = r - 1 →
        ((I.biUnion group).filter (fun i => s ⊆ roots i)).card ≤ D := by
      intro s hs
      exact (card_le_card (filter_subset_filter _ hsub)).trans (hD s hs)
    have hgroupI := fun l (hl : l ∈ I) => hgroup l (mem_insert_of_mem hl)
    have hrootI := fun l (hl : l ∈ I) => hroot l (mem_insert_of_mem hl)
    obtain ⟨E⟩ := ih (hgroups.mono (by exact subset_insert j I)) hgroupI hrootI hrootsI hsizeI hDI
    have hnewmem (i : ι) (hi : i ∈ group j) : i ∈ (insert j I).biUnion group :=
      mem_biUnion.mpr ⟨j, mem_insert_self _ _, hi⟩
    have hgroupdisj : Disjoint (I.biUnion group) (group j) := by
      apply disjoint_left.mpr
      intro i hi hj'
      obtain ⟨l, hl, hi⟩ := mem_biUnion.mp hi
      exact disjoint_left.mp (hgroups (mem_insert_of_mem hl) (mem_insert_self _ _)
        (fun h => hj (h ▸ hl))) hi hj'
    obtain ⟨i₀, hi₀⟩ := (hgroup j (mem_insert_self _ _)).1
    have hjroot : root j ⊆ roots i₀ := hroot j (mem_insert_self _ _) i₀ hi₀
    have hrootV : root j ⊆ V := hjroot.trans (hroots i₀ (hnewmem i₀ hi₀))
    have hrootsize : (root j).card ≤ h :=
      (card_le_card hjroot).trans (hsize i₀ (hnewmem i₀ hi₀)).2
    have hrootblocked : root j ⊆ (group j).biUnion roots :=
      hjroot.trans (subset_biUnion_of_mem roots hi₀)
    have hrequestV : ∀ l ∈ I, root l ⊆ V := by
      intro l hl
      obtain ⟨i, hi⟩ := (hgroupI l hl).1
      exact (hrootI l hl i hi).trans (hrootsI i (mem_biUnion.mpr ⟨l, hl, hi⟩))
    have hused := E.used_subset V hY hrequestV
    have hforbidden : ∀ s ⊆ V, s.card = r - 1 →
        subsetDegree (Fset ∪ I.biUnion (fun l => partialClique r (root l) (E.fresh l))) s ≤ F +
            (2 ^ (r - 1) * (T + C)) * (h + N) := by
      intro s hs hsc
      exact (subsetDegree_union_le _ _ s).trans (Nat.add_le_add (hF s hs hsc)
        (E.partial_degree_le hr h (fun l hl => (hgroupI l hl).1) hrootI
          (fun i hi => (hsizeI i hi).2) s hsc))
    obtain ⟨S, hS, hSN, havoid, hcapacity⟩ := exists_grouped_partialClique_pool_step_of_budget
      V Y (root j) ((group j).biUnion roots) (I.biUnion group) (group j) roots E.pieceFresh
      (Fset ∪ I.biUnion (fun l => partialClique r (root l) (E.fresh l)))
      r N h (C * h) C D (F + (2 ^ (r - 1) * (T + C)) * (h + N)) T hY hrootblocked
      (fun i hi => subset_biUnion_of_mem roots hi)
      (card_group_roots_le _ roots C h (hgroup j (mem_insert_self _ _)).2
        (fun i hi => (hsize i (hnewmem i hi)).2))
      hrootV hrootsize (hgroup j (mem_insert_self _ _)).2
      (fun i hi => hroots i (hnewmem i hi)) (fun i hi => (hsize i (hnewmem i hi)).2)
      (union_subset hFset hused) hforbidden hrootsI (fun i hi => (hsizeI i hi).1)
      (E.pieceFresh_subset V hY) (fun i hi => (E.pieceFresh_card i hi).le)
      (fun s _ hs => hDI s hs) hbudget
    exact ⟨E.insert j hj S hgroupdisj (hgroup j (mem_insert_self _ _)).2 hS hSN havoid
      (fun s hs => (hD s hs).trans hDT) hcapacity⟩

end ExistenceOfDesigns.Uniform
