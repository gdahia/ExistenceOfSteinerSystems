/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.FiniteAbsorber.Size
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Basic
import ExistenceOfSteinerSystems.PairDecomposition.Map
import ExistenceOfSteinerSystems.SparseAbsorber.PlacementLoad
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Efficient refiners suffice for sparse universal absorbers

This module combines finite absorbers with the bounded-load embedding theorem.
Its finite quantitative criterion isolates the remaining structural task:
construct refiners with bounded pieces and small refinement degree.

## Main statements

* `HasFiniteAbsorbers.absorber_of_bounded_refiner`: a sparse refiner with bounded pieces becomes a
  universal absorber inside the same complete graph.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- A uniform finite bound turns any sufficiently sparse bounded-piece refiner into a universal
absorber inside the same complete graph. Each piece receives an absorber on at most
`2 ^ 11 * k ^ 4 * (C + 1) ^ 2` fresh vertices with at most `(C + N).choose 2` edges. -/
theorem HasFiniteAbsorbers.absorber_of_bounded_refiner {k : ℕ}
    (hfinite : HasFiniteAbsorbers k) (C : ℕ) :
    ∃ N M : ℕ, N ≤ 2 ^ 11 * k ^ 4 * (C + 1) ^ 2 ∧ M ≤ (C + N).choose 2 ∧
      ∀ n : ℕ, ∀ X R : Finset (Finset (Fin n)),
        ∀ H : Finset (Finset (Finset (Fin n))), ∀ T Z D d : ℕ,
        IsPairRefiner k R X H → Pseudorandom.IsUniform (X ∪ R) 2 →
        (∀ Q ∈ H, (Q.biUnion id).card ≤ C) →
        (∀ v, Pseudorandom.degree (X ∪ R) v ≤ D) →
        (∀ v, (H.filter (fun Q => v ∈ Q.biUnion id)).card ≤ d) →
        0 < T → 2 * M * H.card ≤ T * Z →
        C + Z + N + 2 * (C + N) * (D + T + M + M * d) < n →
        ∃ A : Finset (Finset (Fin n)), A ⊆ univ.powersetCard 2 ∧
          IsAbsorber k A X ∧ ∀ v, Pseudorandom.degree A v ≤
            Pseudorandom.degree R v + T + M + M * d := by
  classical
  obtain ⟨N, hNle, hN⟩ : ∃ N : ℕ, N ≤ 2 ^ 11 * k ^ 4 * (C + 1) ^ 2 ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α ≤ C → ∀ L : Finset (Finset α),
        Pseudorandom.IsUniform L 2 → IsPairDivisible k L →
          ∃ A : Finset (Finset (α ⊕ Fin N)), IsRootedPairAbsorber k L A :=
    ⟨_, le_rfl, fun _ _ _ hs _ hL hdiv ↦ hfinite.exists_bounded_rooted hs hL hdiv⟩
  let M := (C + N).choose 2
  refine ⟨N, M, hNle, le_rfl, fun n X R H T Z D d href hunif hC hD hd hT hbudget hspace => ?_⟩
  let S : Finset (Finset (Fin n)) → Finset (Fin n) := fun Q => Q.biUnion id
  have hback (Q : Finset (Finset (Fin n))) :
      (restrictPairGraph Q (S Q)).map
        (mapEmbedding (Function.Embedding.subtype (fun x => x ∈ S Q))).toEmbedding = Q :=
    restrictPairGraph_map Q (S Q) (fun e he => subset_biUnion_of_mem id he)
  have hpieces : ∀ Q : Finset (Finset (Fin n)),
      ∃ A : Finset (Finset ((S Q) ⊕ Fin N)), Q ∈ H →
        IsRootedPairAbsorber k (restrictPairGraph Q (S Q)) A := by
    intro Q
    by_cases hQ : Q ∈ H
    · have hdiv : IsPairDivisible k (restrictPairGraph Q (S Q)) :=
        IsPairDivisible.of_map _ (hback Q ▸ href.divisible Q hQ)
      have hpair : Pseudorandom.IsUniform (restrictPairGraph Q (S Q)) 2 := by
        intro e he
        have heQ : e.map (Function.Embedding.subtype (fun x => x ∈ S Q)) ∈ Q := by
          have hm : e.map (Function.Embedding.subtype (fun x => x ∈ S Q)) ∈
              (restrictPairGraph Q (S Q)).map
                (mapEmbedding (Function.Embedding.subtype (fun x => x ∈ S Q))).toEmbedding :=
            mem_map.mpr ⟨e, he, rfl⟩
          simpa only [hback Q] using hm
        simpa using hunif _ (href.subset Q hQ heQ)
      obtain ⟨A, hA⟩ := hN (S Q) (by simpa using hC Q hQ)
        (restrictPairGraph Q (S Q)) hpair hdiv
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => False.elim (hQ h)⟩
  choose A hA using hpieces
  have hAu : ∀ Q ∈ H, Pseudorandom.IsUniform (A Q) 2 := by
    intro Q hQ
    obtain ⟨B, hB⟩ := (hA Q hQ).off
    exact hB.uniform_pairs
  have hAc : ∀ Q ∈ H, (A Q).card ≤ M := by
    intro Q hQ
    calc
      (A Q).card ≤ (univ.powersetCard 2 : Finset (Finset ((S Q) ⊕ Fin N))).card :=
        card_le_card fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _, hAu Q hQ e he⟩
      _ = ((S Q).card + N).choose 2 := by simp
      _ ≤ M := Nat.choose_le_choose 2 (by grind [hC Q hQ])
  obtain ⟨G, hG, hGbase, hGprivate, hGload⟩ := exists_private_pair_embeddings
    H S N C M T Z D d A (X ∪ R) hunif hD hC hAu hAc
      (fun Q hQ => (hA Q hQ).fresh) hT hbudget hd (by simpa using hspace)
  have hGoff : ∀ Q ∈ H, ∃ B, IsPairDecomposition k (G Q) B := by
    intro Q hQ
    obtain ⟨g, _, hg⟩ := hG Q hQ
    obtain ⟨B, hB⟩ := (hA Q hQ).off
    exact ⟨_, hg ▸ hB.map g⟩
  have hGon : ∀ Q ∈ H, ∃ B, IsPairDecomposition k (G Q ∪ Q) B := by
    intro Q hQ
    obtain ⟨g, hgroot, hg⟩ := hG Q hQ
    have hrootmap :
        ((restrictPairGraph Q (S Q)).map (mapEmbedding Function.Embedding.inl).toEmbedding).map
          (mapEmbedding g).toEmbedding = Q := by
      rw [map_map]
      trans (restrictPairGraph Q (S Q)).map
        (mapEmbedding (Function.Embedding.subtype (fun x => x ∈ S Q))).toEmbedding
      · have hemb : Function.Embedding.inl.trans g =
            Function.Embedding.subtype (fun x => x ∈ S Q) := by
          apply Function.Embedding.ext
          intro a
          exact hgroot a
        congr 1
        apply Function.Embedding.ext
        intro e
        change (e.map Function.Embedding.inl).map g =
          e.map (Function.Embedding.subtype (fun x => x ∈ S Q))
        rw [map_map, hemb]
      · exact hback Q
    obtain ⟨B, hB⟩ := (hA Q hQ).on
    exact ⟨_, by simpa only [map_union, hrootmap, ← hg] using hB.map g⟩
  have habs := href.absorber G hGbase hGprivate hGoff hGon
  refine ⟨R ∪ H.biUnion G, ?_, habs, ?_⟩
  · intro e he
    have hec : e.card = 2 := by
      rcases mem_union.mp he with heR | heG
      · exact hunif e (mem_union_right _ heR)
      · obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp heG
        obtain ⟨B, hB⟩ := hGoff Q hQ
        exact hB.uniform_pairs e heQ
    exact mem_powersetCard.mpr ⟨subset_univ _, hec⟩
  · intro v
    have hdeg := degree_union_le R (H.biUnion G) v
    have hload := hGload v
    have hmul := Nat.mul_le_mul_left M (hd v)
    dsimp [S] at hload
    omega

end ExistenceOfSteinerSystems
