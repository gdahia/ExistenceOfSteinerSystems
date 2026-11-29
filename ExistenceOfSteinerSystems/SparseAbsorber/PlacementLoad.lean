/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import ExistenceOfSteinerSystems.SparseAbsorber.GreedyPlacement
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

/-!
# Controlling the load of private absorber embeddings

The greedy embedding theorem avoids vertices whose current degree exceeds a
threshold. Only prescribed roots can then accumulate additional load. This
keeps maximum degree proportional to the refinement degree.

## Main statements

* `exists_private_pair_embeddings`: private rooted pair graphs embed simultaneously with bounded
  accumulated load.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

private lemma card_high_degree_le {G : Finset (Finset α)}
    (hG : Pseudorandom.IsUniform G 2) (T Z : ℕ) (hT : 0 < T)
    (hsize : 2 * G.card ≤ T * Z) :
    (univ.filter (fun v => T < Pseudorandom.degree G v)).card ≤ Z := by
  let W := univ.filter (fun v => T < Pseudorandom.degree G v)
  have hsum : T * W.card ≤ ∑ v : α, Pseudorandom.degree G v := by
    calc
      T * W.card = ∑ _v ∈ W, T := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ W, Pseudorandom.degree G v := sum_le_sum
        (fun v hv => (mem_filter.mp hv).2.le)
      _ ≤ ∑ v : α, Pseudorandom.degree G v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun _ _ _ => Nat.zero_le _)
  have htotal : ∑ v : α, Pseudorandom.degree G v = 2 * G.card := by
    rw [Pseudorandom.sum_degree_eq]
    simp only [filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl (fun e he => hG e he)]
    simp [Nat.mul_comm]
  rw [htotal] at hsum
  exact Nat.le_of_mul_le_mul_left (hsum.trans hsize) hT

omit [Fintype α] in
/-- Adding a gadget outside the high-degree vertices increases the load only
at its prescribed roots. -/
private lemma degree_union_le_root_load {β : Type*} [Fintype β]
    (f : β ↪ α) {t M T : ℕ}
    (G : Finset (Finset α)) (A : Finset (Finset (β ⊕ Fin t)))
    (g : β ⊕ Fin t ↪ α) (hroot : ∀ a, g (Sum.inl a) = f a)
    (hfresh : ∀ b, Pseudorandom.degree G (g (Sum.inr b)) ≤ T)
    (hcard : A.card ≤ M) (load : α → ℕ)
    (hload : ∀ v, Pseudorandom.degree G v ≤ T + M + M * load v) :
    ∀ v, Pseudorandom.degree (G ∪ A.map (mapEmbedding g).toEmbedding) v ≤
      T + M + M * (load v + if v ∈ univ.map f then 1 else 0) := by
  intro v
  let B := A.map (mapEmbedding g).toEmbedding
  have hB : Pseudorandom.degree B v ≤ M := by
    exact (card_filter_le B _).trans (by simpa [B] using hcard)
  have hu := degree_union_le G B v
  by_cases hvroot : v ∈ univ.map f
  · simp only [hvroot, ↓reduceIte]
    nlinarith [hload v]
  · simp only [hvroot, ↓reduceIte, Nat.add_zero]
    by_cases hv : Pseudorandom.degree B v = 0
    · simpa [hv] using hu.trans (Nat.add_le_add_right (hload v) _)
    · obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero hv)
      obtain ⟨heB, hve⟩ := mem_filter.mp he
      obtain ⟨e, heA, rfl⟩ := mem_map.mp heB
      obtain ⟨a, hae, hav⟩ := mem_map.mp hve
      cases a with
      | inl a =>
        exact False.elim (hvroot (mem_map.mpr ⟨a, mem_univ _,
          (hroot a).symm.trans hav⟩))
      | inr b =>
        have hlow : Pseudorandom.degree G v ≤ T := hav ▸ hfresh b
        nlinarith

/-- Simultaneously embed private rooted pair graphs with a bounded accumulated
load. The numerical assumptions reserve space for the high-degree vertices
and for all neighbours of each new gadget. -/
theorem exists_private_pair_embeddings {ι : Type*} (I : Finset ι) (S : ι → Finset α)
    (t s M T Z D d : ℕ)
    (A : (i : ι) → Finset (Finset ((S i) ⊕ Fin t)))
    (F : Finset (Finset α))
    (hF : Pseudorandom.IsUniform F 2)
    (hFD : ∀ v, Pseudorandom.degree F v ≤ D)
    (hS : ∀ i ∈ I, (S i).card ≤ s)
    (hA : ∀ i ∈ I, Pseudorandom.IsUniform (A i) 2)
    (hAc : ∀ i ∈ I, (A i).card ≤ M)
    (hAf : ∀ i ∈ I, ∀ e ∈ A i, ∃ b, Sum.inr b ∈ e)
    (hT : 0 < T)
    (hbudget : 2 * M * I.card ≤ T * Z)
    (hroots : ∀ v, (I.filter (v ∈ S ·)).card ≤ d)
    (hspace : s + Z + t + 2 * (s + t) * (D + T + M + M * d) < Fintype.card α) :
    ∃ G : ι → Finset (Finset α),
      (∀ i ∈ I, ∃ g : (S i) ⊕ Fin t ↪ α,
        (∀ a, g (Sum.inl a) = a.val) ∧
        G i = (A i).map (mapEmbedding g).toEmbedding) ∧
      (∀ i ∈ I, Disjoint (G i) F) ∧
      (I : Set ι).PairwiseDisjoint G ∧
      ∀ v, Pseudorandom.degree (I.biUnion G) v ≤
        T + M + M * (I.filter (v ∈ S ·)).card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, by simp, by simp, by simp, ?_⟩
    simp [Pseudorandom.degree]
  | @insert i I hi ih =>
    have hbudgetI : 2 * M * I.card ≤ T * Z := by
      exact (Nat.mul_le_mul_left (2 * M) (card_le_card (subset_insert i I))).trans hbudget
    have hrootsI : ∀ v, (I.filter (v ∈ S ·)).card ≤ d := fun v =>
      (card_le_card (filter_subset_filter _ (subset_insert i I))).trans (hroots v)
    obtain ⟨G, hG, hGF, hGG, hload⟩ := ih
      (fun j hj => hS j (mem_insert_of_mem hj))
      (fun j hj => hA j (mem_insert_of_mem hj))
      (fun j hj => hAc j (mem_insert_of_mem hj))
      (fun j hj => hAf j (mem_insert_of_mem hj)) hbudgetI hrootsI
    let U := I.biUnion G
    have hUc : U.card ≤ M * I.card := by
      calc
        U.card ≤ ∑ j ∈ I, (G j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ I, M := by
          apply sum_le_sum
          intro j hj
          obtain ⟨g, _, hg⟩ := hG j hj
          simpa [hg] using hAc j (mem_insert_of_mem hj)
        _ = M * I.card := by simp [Nat.mul_comm]
    have hU : Pseudorandom.IsUniform U 2 := by
      intro e he
      obtain ⟨j, hj, he⟩ := mem_biUnion.mp he
      obtain ⟨g, _, hg⟩ := hG j hj
      rw [hg] at he
      obtain ⟨e, heA, rfl⟩ := mem_map.mp he
      simpa using hA j (mem_insert_of_mem hj) e heA
    let W : Finset α := univ.filter (fun v => T < Pseudorandom.degree U v)
    have hW : W.card ≤ Z := card_high_degree_le hU T Z hT (by
      exact (Nat.mul_le_mul_left 2 hUc).trans (by nlinarith [hbudgetI]))
    have hFU : Pseudorandom.IsUniform (F ∪ U) 2 := by
      intro e he
      rcases mem_union.mp he with he | he
      · exact hF e he
      · exact hU e he
    have hFUD : ∀ v, Pseudorandom.degree (F ∪ U) v ≤ D + T + M + M * d := by
      intro v
      have hu := degree_union_le F U v
      have hr := Nat.mul_le_mul_left M (hrootsI v)
      have hl := hload v
      have hfv := hFD v
      dsimp [U] at *
      omega
    let f : (S i) ↪ α := Function.Embedding.subtype (fun x => x ∈ S i)
    have hsizei : Fintype.card (S i) + W.card + t +
        2 * (Fintype.card (S i) + t) * (D + T + M + M * d) < Fintype.card α := by
      have hsi := hS i (mem_insert_self _ _)
      simp only [Fintype.card_coe]
      have hm := Nat.mul_le_mul_right (2 * (D + T + M + M * d)) hsi
      nlinarith
    obtain ⟨g, hgroot, hgW, hgavoid⟩ := exists_rooted_embedding_avoiding_pairs
      f W (F ∪ U) t (D + T + M + M * d) hFU hFUD hsizei
    let B := (A i).map (mapEmbedding g).toEmbedding
    have hBdisj : Disjoint B (F ∪ U) := by
      apply disjoint_left.mpr
      intro e he heFU
      obtain ⟨e, heA, rfl⟩ := mem_map.mp he
      exact hgavoid e (hAf i (mem_insert_self _ _) e heA) heFU
    let G' := Function.update G i B
    have hG' (j : ι) (hj : j ∈ I) : G' j = G j :=
      Function.update_of_ne (by intro hji; exact hi (hji ▸ hj)) _ _
    have hU' : I.biUnion G' = U := biUnion_congr rfl (fun j hj => hG' j hj)
    have hinsert : (insert i I).biUnion G' = U ∪ B := by
      rw [biUnion_insert, hU']
      simp only [G', Function.update_self, union_comm]
    refine ⟨G', ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨g, hgroot, Function.update_self _ _ _⟩
      · simpa only [hG' j hj] using hG j hj
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa only [G', Function.update_self] using hBdisj.mono_right (subset_union_left)
      · simpa only [hG' j hj] using hGF j hj
    · intro j hj l hl hjl
      change Disjoint (G' j) (G' l)
      by_cases hji : j = i
      · subst j
        have hlI : l ∈ I := (mem_insert.mp hl).resolve_left (Ne.symm hjl)
        rw [show G' i = B from Function.update_self _ _ _, hG' l hlI]
        exact hBdisj.mono_right ((subset_biUnion_of_mem G hlI).trans subset_union_right)
      · have hjI : j ∈ I := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          rw [hG' j hjI, show G' i = B from Function.update_self _ _ _]
          exact (hBdisj.mono_right
            ((subset_biUnion_of_mem G hjI).trans subset_union_right)).symm
        · have hlI : l ∈ I := (mem_insert.mp hl).resolve_left hli
          rw [hG' j hjI, hG' l hlI]
          exact hGG hjI hlI hjl
    · intro v
      rw [hinsert]
      have hlow : ∀ b, Pseudorandom.degree U (g (Sum.inr b)) ≤ T := by
        intro b
        exact le_of_not_gt (fun hb => hgW b (mem_filter.mpr ⟨mem_univ _, hb⟩))
      have hstep := degree_union_le_root_load f U (A i) g hgroot hlow
        (hAc i (mem_insert_self _ _)) (fun v => (I.filter (v ∈ S ·)).card) hload v
      have hf : (univ.map f : Finset α) = S i := by
        ext x
        simp only [mem_map, mem_univ, true_and, f, Function.Embedding.subtype_apply]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      rw [hf] at hstep
      have hc : ((insert i I).filter (v ∈ S ·)).card =
          (I.filter (v ∈ S ·)).card + if v ∈ S i then 1 else 0 := by
        by_cases hv : v ∈ S i
        · simp [filter_insert, hv, hi, card_insert_of_notMem, mem_filter]
        · simp [filter_insert, hv]
      rw [hc]
      exact hstep

end ExistenceOfSteinerSystems
