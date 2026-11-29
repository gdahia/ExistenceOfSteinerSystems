/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hypergraph.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
import ExistenceOfSteinerSystems.Embedding.Private
import ExistenceOfSteinerSystems.FiniteAbsorber.Size
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A bounded positive fake pair

Private copies of a clique with its distinguished pair removed have the
same divisibility signature as one positive pair when the number of copies
is one less than a common multiple of the two design moduli.

## Main definitions

* `fakeEdgeRoot`: the two old vertices of the basic gadget.
* `fakeEdgeBase`: one clique with its old pair removed.

## Main statements

* `exists_positive_fake_edge`: a bounded graph whose old vertices have the signature of one edge,
  whose fresh vertices have divisible degrees, and with no edge entirely old.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- The two old vertices of the basic gadget. -/
def fakeEdgeRoot (k : ℕ) : Finset (Fin 2 ⊕ Fin (k - 2)) :=
  (univ : Finset (Fin 2)).map Function.Embedding.inl

/-- One complete clique with its old pair removed. -/
def fakeEdgeBase (k : ℕ) : Finset (Finset (Fin 2 ⊕ Fin (k - 2))) :=
  (univ.powersetCard 2).erase (fakeEdgeRoot k)

private lemma fakeEdgeRoot_card (k : ℕ) : (fakeEdgeRoot k).card = 2 := by
  simp [fakeEdgeRoot]

private lemma fakeEdgeRoot_mem (k : ℕ) : fakeEdgeRoot k ∈ univ.powersetCard 2 :=
  mem_powersetCard.mpr ⟨subset_univ _, fakeEdgeRoot_card k⟩

private lemma fakeEdgeBase_uniform (k : ℕ) : Pseudorandom.IsUniform (fakeEdgeBase k) 2 := by
  intro e he
  exact (mem_powersetCard.mp (mem_of_mem_erase he)).2

private lemma fakeEdgeBase_fresh (k : ℕ) :
    ∀ e ∈ fakeEdgeBase k, ∃ v, Sum.inr v ∈ e := by
  intro e he
  by_contra h
  have hsub : e ⊆ fakeEdgeRoot k := by
    intro x hx
    cases x with
    | inl a => exact mem_map.mpr ⟨a, mem_univ _, rfl⟩
    | inr v => exact False.elim (h ⟨v, hx⟩)
  have heq : e = fakeEdgeRoot k := eq_of_subset_of_card_le hsub (by
    rw [fakeEdgeRoot_card, fakeEdgeBase_uniform k e he])
  exact (mem_erase.mp he).1 heq

private lemma fakeEdgeBase_card (k : ℕ) (hk : 2 ≤ k) :
    (fakeEdgeBase k).card = k.choose 2 - 1 := by
  rw [fakeEdgeBase, card_erase_of_mem (fakeEdgeRoot_mem k), card_powersetCard, card_univ]
  simp only [Fintype.card_sum, Fintype.card_fin]
  congr 2
  omega

private lemma fakeEdgeBase_degree_old (k : ℕ) (a : Fin 2) :
    Pseudorandom.degree (fakeEdgeBase k) (Sum.inl a) = k - 2 := by
  rw [fakeEdgeBase, ← sdiff_singleton_eq_erase,
    degree_sdiff (singleton_subset_iff.mpr (fakeEdgeRoot_mem k)), degree_pairs]
  simp [Pseudorandom.degree, fakeEdgeRoot, Fintype.card_sum, filter_singleton]

private lemma fakeEdgeBase_degree_fresh (k : ℕ) (hk : 2 ≤ k) (a : Fin (k - 2)) :
    Pseudorandom.degree (fakeEdgeBase k) (Sum.inr a) = k - 1 := by
  rw [fakeEdgeBase, ← sdiff_singleton_eq_erase,
    degree_sdiff (singleton_subset_iff.mpr (fakeEdgeRoot_mem k)), degree_pairs]
  simp [Pseudorandom.degree, fakeEdgeRoot, Fintype.card_sum, filter_singleton]
  omega

private lemma modEq_pred_mul_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ∣ a) :
    Nat.ModEq b ((a - 1) * (b - 1)) 1 := by
  apply Nat.modEq_iff_dvd.mpr
  have hdiv : (b : ℤ) ∣ (a : ℤ) := by exact_mod_cast hba
  have h := dvd_sub (dvd_add hdiv (dvd_refl (b : ℤ))) (dvd_mul_right (b : ℤ) a)
  convert h using 1
  simp only [Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_one]
  ring

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma degree_biUnion_eq_of_disjoint (I : Finset ι) (G : ι → Finset (Finset α))
    (hd : (I : Set ι).PairwiseDisjoint G) (v : α) :
    Pseudorandom.degree (I.biUnion G) v = ∑ i ∈ I, Pseudorandom.degree (G i) v := by
  unfold Pseudorandom.degree
  rw [filter_biUnion]
  apply card_biUnion
  intro i hi j hj hij
  exact (hd hi hj hij).mono (filter_subset _ _) (filter_subset _ _)

omit [DecidableEq α] in
lemma degree_map_eq_zero_of_not_range {β : Type*} [DecidableEq β]
    (G : Finset (Finset α)) (f : α ↪ β) (v : β) (hv : ∀ a, f a ≠ v) :
    Pseudorandom.degree (G.map (mapEmbedding f).toEmbedding) v = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro e he hve
  obtain ⟨e, he, rfl⟩ := mem_map.mp he
  obtain ⟨a, ha, hav⟩ := mem_map.mp hve
  exact hv a hav

/-- Any number of private clique-minus-pair copies, with exact counts. -/
private theorem exists_private_fake_edge_copies (k m : ℕ) (hk : 2 ≤ k) :
    ∃ F : Finset (Finset (Fin 2 ⊕ (Σ _i : Fin m, Fin (k - 2)))),
      Pseudorandom.IsUniform F 2 ∧
      (∀ e ∈ F, ∃ v, Sum.inr v ∈ e) ∧
      F.card = m * (k.choose 2 - 1) ∧
      (∀ a : Fin 2, Pseudorandom.degree F (Sum.inl a) = m * (k - 2)) ∧
      ∀ v : (Σ _i : Fin m, Fin (k - 2)), Pseudorandom.degree F (Sum.inr v) = k - 1 := by
  classical
  let β := fun _i : Fin m => Fin (k - 2)
  let Γ := Σ i : Fin m, β i
  let f : ∀ i : Fin m, (Fin 2 ⊕ Fin (k - 2)) ↪ (Fin 2 ⊕ Γ) := privateEmbedding β
  let G := fun i : Fin m => (fakeEdgeBase k).map (mapEmbedding (f i)).toEmbedding
  let F := univ.biUnion G
  have hdisj : Pairwise (fun i j => Disjoint (G i) (G j)) := fun i j hij =>
    private_graphs_disjoint β (fun _ => fakeEdgeBase k) (fun _ => fakeEdgeBase_fresh k) hij
  have hdegree (v : Fin 2 ⊕ Γ) : Pseudorandom.degree F v = ∑ i, Pseudorandom.degree (G i) v :=
    degree_biUnion_eq_of_disjoint univ G (fun i _ j _ hij => hdisj hij) v
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    obtain ⟨e, hbase, rfl⟩ := mem_map.mp hei
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
      using fakeEdgeBase_uniform k e hbase
  · intro e he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    obtain ⟨e, hbase, rfl⟩ := mem_map.mp hei
    obtain ⟨v, hv⟩ := fakeEdgeBase_fresh k e hbase
    exact ⟨⟨i, v⟩, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · rw [show F.card = ∑ i : Fin m, (G i).card from
      card_biUnion (fun i _ j _ hij => hdisj hij)]
    simp only [G, card_map, fakeEdgeBase_card k hk, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro a
    rw [hdegree]
    have hi (i : Fin m) : Pseudorandom.degree (G i) (Sum.inl a) = k - 2 := by
      change Pseudorandom.degree ((fakeEdgeBase k).map (mapEmbedding (f i)).toEmbedding)
        (f i (Sum.inl a)) = _
      rw [degree_map_embedding, fakeEdgeBase_degree_old k]
    simp only [hi, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · rintro ⟨i, v⟩
    rw [hdegree, sum_eq_single i]
    · change Pseudorandom.degree ((fakeEdgeBase k).map (mapEmbedding (f i)).toEmbedding)
        (f i (Sum.inr v)) = _
      rw [degree_map_embedding, fakeEdgeBase_degree_fresh k hk]
    · intro j hj hji
      apply degree_map_eq_zero_of_not_range
      intro x hx
      exact hji (privateEmbedding_index β hx)
    · simp

/-- A bounded positive fake pair: its old vertices have the signature of
one edge, all fresh vertices have divisible degrees, and no edge is entirely old. It has at most
`k ^ 4` fresh vertices and at most `k ^ 5` edges. -/
theorem exists_positive_fake_edge (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∃ F : Finset (Finset (Fin 2 ⊕ Fin N)),
      Pseudorandom.IsUniform F 2 ∧
      (∀ e ∈ F, ∃ v, Sum.inr v ∈ e) ∧
      Nat.ModEq (k.choose 2) F.card 1 ∧
      (∀ v, Nat.ModEq (k - 1) (Pseudorandom.degree F v)
        (if ∃ a, Sum.inl a = v then 1 else 0)) ∧
      N ≤ k ^ 4 ∧ F.card ≤ k ^ 5 := by
  classical
  let a := (k.choose 2).lcm (k - 1)
  let m := a - 1
  have hc : 0 < k.choose 2 := Nat.choose_pos (by omega)
  have ha : 0 < a := Nat.lcm_pos hc (by omega)
  have hm : m ≤ k ^ 3 := by
    simp only [m, a]
    grw [Nat.sub_le, Nat.lcm_le_mul hc (by omega), Nat.choose_le_pow, Nat.sub_le, ← pow_succ]
  let Γ := Σ _i : Fin m, Fin (k - 2)
  obtain ⟨F, hF, hfresh, hcard, hOld, hNew⟩ := exists_private_fake_edge_copies k m (by omega)
  let N := Fintype.card Γ
  let g : (Fin 2 ⊕ Γ) ≃ (Fin 2 ⊕ Fin N) :=
    Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin Γ)
  let F' := F.map (mapEmbedding g.toEmbedding).toEmbedding
  refine ⟨N, F', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e, hFe, rfl⟩ := mem_map.mp he
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hF e hFe
  · intro e he
    obtain ⟨e, hFe, rfl⟩ := mem_map.mp he
    obtain ⟨v, hv⟩ := hfresh e hFe
    exact ⟨Fintype.equivFin Γ v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · rw [show F'.card = F.card from card_map _, hcard]
    exact modEq_pred_mul_pred (by omega) hc (Nat.dvd_lcm_left _ _)
  · intro v
    obtain ⟨v, rfl⟩ := g.surjective v
    rw [show Pseudorandom.degree F' (g v) = Pseudorandom.degree F v from degree_map_embedding F
      g.toEmbedding v]
    cases v with
    | inl x =>
      have h := modEq_pred_mul_pred (by omega : 1 ≤ a) (by omega : 1 ≤ k - 1)
        (Nat.dvd_lcm_right (k.choose 2) (k - 1))
      simpa [g, hOld, m, Nat.sub_sub] using h
    | inr x =>
      simp only [g, Equiv.sumCongr_apply, Sum.map_inr, Sum.inl_ne_inr, exists_false,
        ite_false, hNew]
      exact Nat.modulus_modEq_zero
  · simp only [N, Γ, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
    grw [hm, Nat.sub_le, ← pow_succ]
  · rw [card_map, hcard]
    grw [hm, Nat.sub_le, Nat.choose_le_pow, ← pow_add]

end ExistenceOfSteinerSystems
