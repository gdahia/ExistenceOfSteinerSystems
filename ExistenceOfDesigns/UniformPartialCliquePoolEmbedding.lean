/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformPartialCliquePoolStep

/-! # Simultaneous embedding of rooted partial cliques -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A single numerical budget permits all prescribed rooted copies to be embedded
edge-disjointly while keeping every mixed incidence bounded. -/
theorem exists_partialClique_pool_embeddings_of_budget (V Y : Finset α)
    (root : ι → Finset α) (Fset : Finset (Finset α)) (r N h D F T : ℕ)
    (hr : 0 < r) (hDT : D ≤ T) (hY : Y ⊆ V)
    (hFset : Fset ⊆ V.powersetCard r)
    (hF : ∀ s ⊆ V, s.card = r - 1 → subsetDegree Fset s ≤ F)
    (hbudget : (r * 2 ^ h) * (F + (2 ^ (r - 1) * T) * (h + N)) * V.card ^ (N - 1) * T +
      (r * 2 ^ h * 2 ^ N) * D * V.card ^ N < (Y.card - h).choose N * T) :
    ∀ I : Finset ι,
      (∀ i ∈ I, root i ⊆ V) →
      (∀ i ∈ I, r - 1 ≤ (root i).card ∧ (root i).card ≤ h) →
      (∀ s, s.card = r - 1 → (I.filter (fun i => s ⊆ root i)).card ≤ D) →
      ∃ fresh : ι → Finset α,
        (∀ i ∈ I, fresh i ⊆ Y \ root i ∧ (fresh i).card = N ∧
          Disjoint (partialClique r (root i) (fresh i)) Fset) ∧
        (I : Set ι).Pairwise (fun i j => Disjoint (partialClique r (root i) (fresh i))
          (partialClique r (root j) (fresh j))) ∧
        HasMixedDegreeBound r I root fresh T := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ _
    refine ⟨fun _ => ∅, by simp, by simp, ?_⟩
    intro J U _ _
    simp [mixedDegree]
  | @insert i I hi ih =>
    intro hroot hrootsize hD
    have hrootI : ∀ j ∈ I, root j ⊆ V := fun j hj => hroot j (mem_insert_of_mem hj)
    have hsizeI : ∀ j ∈ I, r - 1 ≤ (root j).card ∧ (root j).card ≤ h :=
      fun j hj => hrootsize j (mem_insert_of_mem hj)
    have hDI : ∀ s, s.card = r - 1 → (I.filter (fun j => s ⊆ root j)).card ≤ D := by
      intro s hs
      exact (card_le_card (filter_subset_filter _ (subset_insert i I))).trans (hD s hs)
    obtain ⟨fresh, hfresh, hdisj, hmix⟩ := ih hrootI hsizeI hDI
    let used := I.biUnion (fun j => partialClique r (root j) (fresh j))
    have hfreshV : ∀ j ∈ I, fresh j ⊆ V := fun j hj => ((hfresh j hj).1.trans sdiff_subset).trans hY
    have hwhole : ∀ j ∈ I, (root j ∪ fresh j).card ≤ h + N := by
      intro j hj
      exact (card_union_le _ _).trans (Nat.add_le_add (hsizeI j hj).2 (hfresh j hj).2.1.le)
    have hused : used ⊆ V.powersetCard r := by
      intro e he
      obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he
      obtain ⟨hesub, hecard⟩ := mem_powersetCard.mp (mem_sdiff.mp hej).1
      exact mem_powersetCard.mpr ⟨hesub.trans (union_subset (hrootI j hj) (hfreshV j hj)), hecard⟩
    have hforbidden : ∀ s ⊆ V, s.card = r - 1 →
        subsetDegree (Fset ∪ used) s ≤ F + (2 ^ (r - 1) * T) * (h + N) := by
      intro s hs hsc
      exact (subsetDegree_union_le Fset used s).trans
        (Nat.add_le_add (hF s hs hsc) (hmix.partialClique_degree_le hr hwhole s hsc))
    obtain ⟨S, hSV, hSN, hSE, hcapacity⟩ := exists_partialClique_pool_step_of_budget
      V Y (root i) I root fresh (Fset ∪ used) r N h D (F + (2 ^ (r - 1) * T) * (h + N)) T
      hY (hroot i (mem_insert_self _ _)) (hrootsize i (mem_insert_self _ _)).2
      (union_subset hFset hused) hforbidden hrootI (fun j hj => (hsizeI j hj).1)
      hfreshV (fun j hj => (hfresh j hj).2.1.le) (fun s _ hs => hDI s hs) hbudget
    let fresh' := Function.update fresh i S
    have hnew : fresh' i = S := by simp [fresh']
    have hold (j : ι) (hj : j ∈ I) : fresh' j = fresh j := by
      have hji : j ≠ i := fun hji => hi (hji ▸ hj)
      simp [fresh', hji]
    have hmixold (J U : Finset α) : mixedDegree I root fresh' J U =
        mixedDegree I root fresh J U := by
      unfold mixedDegree
      congr 1
      apply filter_congr
      intro j hj
      rw [hold j hj]
    refine ⟨fresh', ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hnew]
        exact ⟨hSV, hSN, (disjoint_union_right.mp hSE).1⟩
      · rw [hold j hj]
        exact hfresh j hj
    · intro j hj k hk hjk
      by_cases hji : j = i
      · subst j
        have hkI : k ∈ I := (mem_insert.mp hk).resolve_left (Ne.symm hjk)
        rw [hnew, hold k hkI]
        exact ((disjoint_union_right.mp hSE).2).mono_right
          (subset_biUnion_of_mem (fun l => partialClique r (root l) (fresh l)) hkI)
      · have hjI : j ∈ I := (mem_insert.mp hj).resolve_left hji
        by_cases hki : k = i
        · subst k
          rw [hold j hjI, hnew]
          exact (((disjoint_union_right.mp hSE).2).mono_right
            (subset_biUnion_of_mem (fun l => partialClique r (root l) (fresh l)) hjI)).symm
        · have hkI : k ∈ I := (mem_insert.mp hk).resolve_left hki
          rw [hold j hjI, hold k hkI]
          exact hdisj hjI hkI hjk
    · intro J U hJU hcard
      by_cases hU : U = ∅
      · subst U
        have hJcard : J.card = r - 1 := by simpa using hcard
        simpa only [mixedDegree, empty_subset, and_true] using (hD J hJcard).trans hDT
      · rw [mixedDegree_insert hi, hmixold, hnew]
        split_ifs with hnewmem
        · have hstrict := hcapacity J U hJU hcard (nonempty_iff_ne_empty.mpr hU)
            hnewmem.1 hnewmem.2
          omega
        · simpa using hmix J U hJU hcard

end ExistenceOfDesigns.Uniform
