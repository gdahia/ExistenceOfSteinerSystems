/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Multigraph
import ExistenceOfSteinerSystems.SparseAbsorber.PlacementLoad
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.FakeEdge.Relabeling
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.FakeEdge.ReplacementIncidence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Bounded-load replacement of labeled edges by positive fake edges

## Main statements

* `labeled_refiner_replace_with_fake_edges`: a fixed fake-edge template converts every labeled
  refiner satisfying the greedy embedding budgets.
* `exists_fake_edge_replacement_constants`: constants for replacing every auxiliary label by a
  private fake edge.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- Relabel the two roots of one fixed fake-edge template. -/
private theorem fake_edge_template_on_two_vertices {α : Type*} [DecidableEq α] [Fintype α]
    (k N : ℕ) (F : Finset (Finset (Fin 2 ⊕ Fin N)))
    (hF : Pseudorandom.IsUniform F 2) (hfresh : ∀ q ∈ F, ∃ v, Sum.inr v ∈ q)
    (hsig : HasPairEdgeSignature k ((univ : Finset (Fin 2)).map Function.Embedding.inl) F)
    (hα : Fintype.card α = 2) :
    ∃ A : Finset (Finset (α ⊕ Fin N)),
      Pseudorandom.IsUniform A 2 ∧ (∀ q ∈ A, ∃ v, Sum.inr v ∈ q) ∧
      HasPairEdgeSignature k ((univ : Finset α).map Function.Embedding.inl) A ∧
      A.card = F.card := by
  classical
  let e : Fin 2 ≃ α := Fintype.equivOfCardEq (by simpa using hα.symm)
  let g : (Fin 2 ⊕ Fin N) ≃ (α ⊕ Fin N) := Equiv.sumCongr e (Equiv.refl _)
  refine ⟨F.map (mapEmbedding g.toEmbedding).toEmbedding, ?_, ?_, ?_, card_map _⟩
  · intro q hq
    obtain ⟨q, hqF, rfl⟩ := mem_map.mp hq
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using hF q hqF
  · intro q hq
    obtain ⟨q, hqF, rfl⟩ := mem_map.mp hq
    obtain ⟨v, hv⟩ := hfresh q hqF
    exact ⟨v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩
  · have hroot : ((univ : Finset (Fin 2)).map Function.Embedding.inl).map g.toEmbedding =
        (univ : Finset α).map Function.Embedding.inl := by
      have hemb : (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin N).trans g.toEmbedding =
          e.toEmbedding.trans Function.Embedding.inl := rfl
      rw [map_map, hemb, ← map_map, map_univ_equiv]
    simpa only [hroot] using hsig.map g.toEmbedding

private lemma mapped_graph_support_card_le {α β : Type*} [DecidableEq β]
    [Fintype α] (A : Finset (Finset α)) (g : α ↪ β) :
    ((A.map (mapEmbedding g).toEmbedding).biUnion id).card ≤ Fintype.card α := by
  have hsub : (A.map (mapEmbedding g).toEmbedding).biUnion id ⊆ univ.map g := by
    intro v hv
    obtain ⟨e, heA, hve⟩ := mem_biUnion.mp hv
    obtain ⟨e, he, rfl⟩ := mem_map.mp heA
    obtain ⟨a, ha, hav⟩ := mem_map.mp hve
    exact mem_map.mpr ⟨a, mem_univ _, hav⟩
  simpa using card_le_card hsub

private lemma subtype_root_map {α : Type*} (S : Finset α) (N : ℕ)
    (g : S ⊕ Fin N ↪ α) (hg : ∀ a, g (Sum.inl a) = a.val) :
    ((univ : Finset S).map Function.Embedding.inl).map g = S := by
  ext v
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hav⟩
    exact (hg a).symm.trans hav ▸ a.property
  · intro hv
    exact ⟨Sum.inl ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hg ⟨v, hv⟩⟩

variable {ι : Type*} [DecidableEq ι]

/-- A fixed positive fake-edge template gives a finite quantitative conversion
of every labeled refiner satisfying the greedy embedding budgets. -/
theorem labeled_refiner_replace_with_fake_edges
    (k N : ℕ) (F₀ : Finset (Finset (Fin 2 ⊕ Fin N)))
    (hF₀ : Pseudorandom.IsUniform F₀ 2) (hfresh₀ : ∀ q ∈ F₀, ∃ v, Sum.inr v ∈ q)
    (hsig₀ : HasPairEdgeSignature k ((univ : Finset (Fin 2)).map Function.Embedding.inl) F₀)
    (n : ℕ) (p : ι → Finset (Fin n)) (R X : Finset ι) (H : Finset (Finset ι))
    (C T Z d : ℕ) (href : IsLabeledPairRefiner k p R X H)
    (hpairs : ∀ i ∈ X ∪ R, (p i).card = 2) (hp : Set.InjOn p X)
    (hpiece : ∀ Q ∈ H, Q.card ≤ C)
    (hpart : ∀ i ∈ X ∪ R, (H.filter (i ∈ ·)).card ≤ C)
    (hdegree : ∀ v, labeledPairDegree p (X ∪ R) v ≤ d)
    (hT : 0 < T) (hbudget : 2 * F₀.card * R.card ≤ T * Z)
    (hspace : 2 + Z + N + 2 * (2 + N) * (d + T + F₀.card + F₀.card * d) < n) :
    ∃ R' : Finset (Finset (Fin n)), ∃ H' : Finset (Finset (Finset (Fin n))),
      IsPairRefiner k R' (X.image p) H' ∧
      Pseudorandom.IsUniform (X.image p ∪ R') 2 ∧
      R'.card ≤ F₀.card * R.card ∧
      (∀ v, Pseudorandom.degree R' v ≤ T + F₀.card + F₀.card * d) ∧
      (∀ Q ∈ H', (Q.biUnion id).card ≤ C * (N + 2)) ∧
      (∀ v, (H'.filter (fun Q => v ∈ Q.biUnion id)).card ≤ C * (d + T + F₀.card + F₀.card * d)) ∧
      H'.card ≤ H.card := by
  classical
  let M := F₀.card
  let S := p
  let F := X.image p
  have hF : Pseudorandom.IsUniform F 2 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact hpairs i (mem_union_left R hi)
  have hFD : ∀ v, Pseudorandom.degree F v ≤ d := by
    intro v
    calc
      _ ≤ labeledPairDegree p X v := by
        unfold Pseudorandom.degree labeledPairDegree
        rw [filter_image]
        exact card_image_le
      _ ≤ labeledPairDegree p (X ∪ R) v :=
        card_le_card (filter_subset_filter _ subset_union_left)
      _ ≤ d := hdegree v
  have hroots : ∀ v, (R.filter (v ∈ S ·)).card ≤ d := fun v =>
    (card_le_card (filter_subset_filter _ subset_union_right)).trans (hdegree v)
  have htemplates : ∀ i : ι, ∃ A : Finset (Finset ((S i) ⊕ Fin N)), i ∈ R →
      Pseudorandom.IsUniform A 2 ∧ (∀ q ∈ A, ∃ v, Sum.inr v ∈ q) ∧
      HasPairEdgeSignature k ((univ : Finset (S i)).map Function.Embedding.inl) A ∧
      A.card = M := by
    intro i
    by_cases hi : i ∈ R
    · obtain ⟨A, hu, hf, hs, hc⟩ := fake_edge_template_on_two_vertices k N F₀ hF₀ hfresh₀ hsig₀
        (α := S i) (by simpa using hpairs i (mem_union_right X hi))
      exact ⟨A, fun _ => ⟨hu, hf, hs, hc⟩⟩
    · exact ⟨∅, fun h => False.elim (hi h)⟩
  choose A hA using htemplates
  obtain ⟨G, hG, hGF, hGprivate, hGload⟩ := exists_private_pair_embeddings
    R S N 2 M T Z d d A F hF hFD
      (fun i hi => (hpairs i (mem_union_right X hi)).le)
      (fun i hi => (hA i hi).1) (fun i hi => (hA i hi).2.2.2.le)
      (fun i hi => (hA i hi).2.1) hT hbudget hroots (by simpa using hspace)
  let G' : ι → Finset (Finset (Fin n)) := fun i => if i ∈ X then {p i} else G i
  have hX (i : ι) (hi : i ∈ X) : G' i = {p i} := by simp [G', hi]
  have hR (i : ι) (hi : i ∈ R) : G' i = G i := by
    have hnot : i ∉ X := fun hix => disjoint_left.mp href.disjoint hi hix
    simp [G', hnot]
  have hGsig (i : ι) (hi : i ∈ R) : HasPairEdgeSignature k (p i) (G i) := by
    obtain ⟨g, hgroot, hg⟩ := hG i hi
    have hs := ((hA i hi).2.2.1).map g
    rw [subtype_root_map (S i) N g hgroot] at hs
    simpa only [hg] using hs
  have hGu (i : ι) (hi : i ∈ R) : Pseudorandom.IsUniform (G i) 2 := by
    obtain ⟨g, hgroot, hg⟩ := hG i hi
    intro e he
    rw [hg] at he
    obtain ⟨e, heA, rfl⟩ := mem_map.mp he
    simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map] using (hA i hi).1 e heA
  have hG'private : ((X ∪ R : Finset ι) : Set ι).PairwiseDisjoint G' := by
    intro i hi j hj hij
    change Disjoint (G' i) (G' j)
    by_cases hiX : i ∈ X
    · rw [hX i hiX]
      by_cases hjX : j ∈ X
      · rw [hX j hjX]
        exact disjoint_singleton_left.mpr (by
          simp only [mem_singleton]
          exact fun heq => hij (hp hiX hjX heq))
      · have hjR := (mem_union.mp hj).resolve_left hjX
        rw [hR j hjR]
        apply disjoint_singleton_left.mpr
        exact fun he => disjoint_left.mp (hGF j hjR) he (mem_image.mpr ⟨i, hiX, rfl⟩)
    · have hiR := (mem_union.mp hi).resolve_left hiX
      rw [hR i hiR]
      by_cases hjX : j ∈ X
      · rw [hX j hjX]
        apply disjoint_singleton_right.mpr
        exact fun he => disjoint_left.mp (hGF i hiR) he (mem_image.mpr ⟨j, hjX, rfl⟩)
      · have hjR := (mem_union.mp hj).resolve_left hjX
        rw [hR j hjR]
        exact hGprivate hiR hjR hij
  have hG'sig : ∀ i ∈ X ∪ R, HasPairEdgeSignature k (p i) (G' i) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · rw [hX i hi]
      exact HasPairEdgeSignature.singleton k (p i)
    · rw [hR i hi]
      exact hGsig i hi
  let R' := R.biUnion G'
  let H' := H.image (fun Q => Q.biUnion G')
  have hR'eq : R' = R.biUnion G := biUnion_congr rfl (fun i hi => hR i hi)
  have hXu : X.biUnion G' = F := by
    ext e
    simp only [F, mem_biUnion, mem_image]
    constructor
    · rintro ⟨i, hi, hei⟩
      rw [hX i hi, mem_singleton] at hei
      exact ⟨i, hi, hei.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by rw [hX i hi]; simp⟩
  have hEu : (X ∪ R).biUnion G' = F ∪ R' := by rw [union_biUnion, hXu]
  have hRdegree (v : Fin n) : Pseudorandom.degree R' v ≤ T + M + M * d := by
    rw [hR'eq]
    exact (hGload v).trans (Nat.add_le_add_left (Nat.mul_le_mul_left M (hroots v)) _)
  have hEdegree (v : Fin n) : Pseudorandom.degree ((X ∪ R).biUnion G') v ≤ d + T + M + M * d := by
    rw [hEu]
    have h := degree_union_le F R' v
    have h1 := hFD v
    have h2 := hRdegree v
    omega
  have hsupport (i : ι) (hi : i ∈ X ∪ R) : ((G' i).biUnion id).card ≤ N + 2 := by
    rcases mem_union.mp hi with hi | hi
    · rw [hX i hi]
      simpa only [singleton_biUnion, id_eq, hpairs i (mem_union_left R hi)] using
          Nat.le_add_left 2 N
    · rw [hR i hi]
      obtain ⟨g, hgroot, hg⟩ := hG i hi
      rw [hg]
      have h := mapped_graph_support_card_le (A i) g
      simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, S,
        hpairs i (mem_union_right X hi), Nat.add_comm 2 N] using h
  refine ⟨R', H', href.replace G' hG'private hG'sig hX hp, ?_, ?_, hRdegree, ?_, ?_, card_image_le⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · exact hF e he
    · rw [hR'eq] at he
      obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
      exact hGu i hi e hei
  · rw [hR'eq]
    calc
      _ ≤ ∑ i ∈ R, (G i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ R, M := by
        apply sum_le_sum
        intro i hi
        obtain ⟨g, hgroot, hg⟩ := hG i hi
        rw [hg, card_map, (hA i hi).2.2.2]
      _ = M * R.card := by simp [Nat.mul_comm]
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    exact replacement_piece_support_le Q G' C (N + 2) (hpiece Q hQH)
      (fun i hi => hsupport i (href.subset Q hQH hi))
  · intro v
    exact (replacement_vertex_incidence_le (X ∪ R) H G' C hG'private href.subset hpart v).trans
      (Nat.mul_le_mul_left C (hEdegree v))

/-- Constants for replacing every auxiliary label by a private positive fake edge. -/
theorem exists_fake_edge_replacement_constants (k : ℕ) (hk : 3 ≤ k) :
    ∃ N M : ℕ, ∀ (n : ℕ) (p : ι → Finset (Fin n)) (R X : Finset ι)
      (H : Finset (Finset ι)) (C T Z d : ℕ),
      IsLabeledPairRefiner k p R X H →
      (∀ i ∈ X ∪ R, (p i).card = 2) → Set.InjOn p X →
      (∀ Q ∈ H, Q.card ≤ C) →
      (∀ i ∈ X ∪ R, (H.filter (i ∈ ·)).card ≤ C) →
      (∀ v, labeledPairDegree p (X ∪ R) v ≤ d) →
      0 < T → 2 * M * R.card ≤ T * Z →
      2 + Z + N + 2 * (2 + N) * (d + T + M + M * d) < n →
      ∃ R' : Finset (Finset (Fin n)), ∃ H' : Finset (Finset (Finset (Fin n))),
        IsPairRefiner k R' (X.image p) H' ∧
        Pseudorandom.IsUniform (X.image p ∪ R') 2 ∧
        R'.card ≤ M * R.card ∧
        (∀ v, Pseudorandom.degree R' v ≤ T + M + M * d) ∧
        (∀ Q ∈ H', (Q.biUnion id).card ≤ C * (N + 2)) ∧
        (∀ v, (H'.filter (fun Q => v ∈ Q.biUnion id)).card ≤ C * (d + T + M + M * d)) ∧
        H'.card ≤ H.card := by
  obtain ⟨N, F, hF, hfresh, hsig, -⟩ := exists_positive_fake_edge_signature k hk
  exact ⟨N, F.card, labeled_refiner_replace_with_fake_edges k N F hF hfresh hsig⟩

end ExistenceOfSteinerSystems
