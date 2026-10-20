/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRootedEmbedding
public import ExistenceOfDesigns.UniformRefinedAbsorber
public import ExistenceOfDesigns.UniformAbsorberBounds

/-! # Finite absorbers inside disjoint partial cliques -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- A bounded-piece refiner becomes an absorber inside any family of disjoint
partial cliques rooted at its pieces. The extra degree is bounded by those cliques. -/
theorem HasFiniteAbsorbers.refined_absorber_of_partialCliques {r k : ℕ}
    (hfinite : HasFiniteAbsorbers r k) (hr : 0 < r) (hrk : r ≤ k) (C P : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, ∀ X R : Finset (Finset (Fin n)),
      ∀ H : Finset (Finset (Finset (Fin n))),
      ∀ fresh : Finset (Finset (Fin n)) → Finset (Fin n),
      IsRefiner r k R X H → Pseudorandom.IsUniform (X ∪ R) r →
      (∀ e, Pseudorandom.degree H e ≤ P) →
      (∀ Q ∈ H, (Q.biUnion id).card ≤ C) →
      (∀ Q ∈ H, Disjoint (Q.biUnion id) (fresh Q) ∧ (fresh Q).card = N ∧
        Disjoint (partialClique r (Q.biUnion id) (fresh Q)) (X ∪ R)) →
      (H : Set (Finset (Finset (Fin n)))).PairwiseDisjoint
        (fun Q => partialClique r (Q.biUnion id) (fresh Q)) →
      ∃ A Z : Finset (Finset (Fin n)), A ⊆ univ.powersetCard r ∧
        IsRefinedAbsorber r k (P + 2) A X Z ∧
        ∀ s, subsetDegree A s ≤ subsetDegree R s +
          subsetDegree (H.biUnion (fun Q => partialClique r (Q.biUnion id) (fresh Q))) s := by
  classical
  obtain ⟨N₀, hN⟩ := hfinite.exists_bounded_rooted C
  let N := N₀ + 1
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro n X R H fresh href hunif hpart hC hfresh hprivate
  let S : Finset (Finset (Fin n)) → Finset (Fin n) := fun Q => Q.biUnion id
  have hback (Q : Finset (Finset (Fin n))) :
      (restrictPairGraph Q (S Q)).map
        (mapEmbedding (Function.Embedding.subtype (fun x => x ∈ S Q))).toEmbedding = Q :=
    restrictPairGraph_map Q (S Q) (fun e he => subset_biUnion_of_mem id he)
  have hpieces : ∀ Q : Finset (Finset (Fin n)),
      ∃ A : Finset (Finset ((S Q) ⊕ Fin N)), Q ∈ H →
        IsRootedAbsorber r k (restrictPairGraph Q (S Q)) A := by
    intro Q
    by_cases hQ : Q ∈ H
    · have hdiv : IsDivisible r k (restrictPairGraph Q (S Q)) :=
        IsDivisible.of_map _ (hback Q ▸ href.divisible Q hQ)
      have huni : Pseudorandom.IsUniform (restrictPairGraph Q (S Q)) r := by
        intro e he
        have heQ : e.map (Function.Embedding.subtype (fun x => x ∈ S Q)) ∈ Q := by
          simpa only [hback Q] using
            (show e.map (Function.Embedding.subtype (fun x => x ∈ S Q)) ∈
              (restrictPairGraph Q (S Q)).map
                (mapEmbedding (Function.Embedding.subtype (fun x => x ∈ S Q))).toEmbedding from
                  mem_map.mpr ⟨e, he, rfl⟩)
        simpa using hunif _ (href.subset Q hQ heQ)
      obtain ⟨A, hA⟩ := hN (S Q) (by simpa using hC Q hQ)
        (restrictPairGraph Q (S Q)) huni hdiv
      exact ⟨_, fun _ => hA.map_fresh (Fin.castLEEmb (Nat.le_succ N₀))⟩
    · exact ⟨∅, fun h => (hQ h).elim⟩
  choose A hA using hpieces
  have hAu : ∀ Q ∈ H, Pseudorandom.IsUniform (A Q) r := by
    intro Q hQ
    obtain ⟨B, hB⟩ := (hA Q hQ).off
    exact hB.uniform_edges
  have hmaps : ∀ Q : Finset (Finset (Fin n)), ∃ G : Finset (Finset (Fin n)), Q ∈ H →
      ∃ g : S Q ⊕ Fin N ↪ Fin n, (∀ a, g (Sum.inl a) = a.val) ∧
        G = (A Q).map (mapEmbedding g).toEmbedding ∧ G ⊆ partialClique r (S Q) (fresh Q) := by
    intro Q
    by_cases hQ : Q ∈ H
    · obtain ⟨g, hgroot, hgsafe⟩ := exists_embedding_into_partialClique (S Q) (fresh Q) N
        (hfresh Q hQ).2.1 (hfresh Q hQ).1
      refine ⟨(A Q).map (mapEmbedding g).toEmbedding, fun _ => ⟨g, hgroot, rfl, ?_⟩⟩
      intro e he
      obtain ⟨e, heA, rfl⟩ := mem_map.mp he
      exact hgsafe r e (hAu Q hQ e heA) ((hA Q hQ).fresh e heA)
    · exact ⟨∅, fun h => (hQ h).elim⟩
  choose G hG using hmaps
  have hGsub : ∀ Q ∈ H, G Q ⊆ partialClique r (S Q) (fresh Q) := by
    intro Q hQ
    obtain ⟨_, _, _, hs⟩ := hG Q hQ
    exact hs
  have hGoff : ∀ Q ∈ H, ∃ B, IsDecomposition r k (G Q) B := by
    intro Q hQ
    obtain ⟨g, _, hg, _⟩ := hG Q hQ
    obtain ⟨B, hB⟩ := (hA Q hQ).off
    exact ⟨_, hg ▸ hB.map g⟩
  have hGon : ∀ Q ∈ H, ∃ B, IsDecomposition r k (G Q ∪ Q) B := by
    intro Q hQ
    obtain ⟨g, hgroot, hg, _⟩ := hG Q hQ
    have hrootmap :
        ((restrictPairGraph Q (S Q)).map (mapEmbedding Function.Embedding.inl).toEmbedding).map
          (mapEmbedding g).toEmbedding = Q := by
      rw [map_map]
      trans (restrictPairGraph Q (S Q)).map
        (mapEmbedding (Function.Embedding.subtype (fun x => x ∈ S Q))).toEmbedding
      · have hemb : Function.Embedding.inl.trans g =
            Function.Embedding.subtype (fun x => x ∈ S Q) := by
          apply Function.Embedding.ext
          exact hgroot
        congr 1
        apply Function.Embedding.ext
        intro e
        change (e.map Function.Embedding.inl).map g =
          e.map (Function.Embedding.subtype (fun x => x ∈ S Q))
        rw [map_map, hemb]
      · exact hback Q
    obtain ⟨B, hB⟩ := (hA Q hQ).on
    exact ⟨_, by simpa only [map_union, hrootmap, ← hg] using hB.map g⟩
  have hbase : ∀ Q ∈ H, Disjoint (G Q) (X ∪ R) :=
    fun Q hQ => ((hfresh Q hQ).2.2).mono_left (hGsub Q hQ)
  have hpriv : (H : Set (Finset (Finset (Fin n)))).PairwiseDisjoint G :=
    fun Q hQ T hT hQT => (hprivate hQ hT hQT).mono (hGsub Q hQ) (hGsub T hT)
  obtain ⟨Z, habs⟩ := href.refined_absorber hr hrk hpart G hbase hpriv hGoff hGon
  refine ⟨R ∪ H.biUnion G, Z, ?_, habs, ?_⟩
  · intro e he
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _, ?_⟩
    rcases mem_union.mp he with heR | heG
    · exact hunif e (mem_union_right _ heR)
    · obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp heG
      obtain ⟨B, hB⟩ := hGoff Q hQ
      exact hB.uniform_edges e heQ
  · intro s
    apply (subsetDegree_union_le R (H.biUnion G) s).trans
    apply Nat.add_le_add_left
    apply subsetDegree_mono
    exact biUnion_mono (fun Q hQ => hGsub Q hQ)

end ExistenceOfDesigns.Uniform
