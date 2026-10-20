/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFakeEdgeReplacement
public import ExistenceOfDesigns.UniformRefinerFakeEdgeEmbedding

/-! # Converting a labeled refiner in supplied private partial cliques -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
universe u v

/-- Supplied private partial cliques give a simple refiner. Its support sizes
and family codegrees are inherited from the supplied enlarged piece roots. -/
theorem labeled_refiner_replace_in_partialCliques
    {α : Type u} {ι : Type v} [DecidableEq α] [DecidableEq ι]
    {r k N M C : ℕ} {DR DH : ℝ}
    (hfake : ∀ S T : Finset α, S.card = r → T.card = N → Disjoint S T →
      ∃ G : Finset (Finset α), G ⊆ partialClique r S T ∧
        HasEdgeSignature r k S G ∧ G.card = M)
    {p : ι → Finset α} {R X : Finset ι} {H : Finset (Finset ι)}
    (href : IsLabeledRefiner r k p R X H)
    (hcard : ∀ i ∈ X ∪ R, (p i).card = r) (hp : Set.InjOn p X)
    (fresh : ι → Finset α)
    (hfresh : ∀ i ∈ R, (fresh i).card = N ∧ Disjoint (p i) (fresh i))
    (havoid : ∀ i ∈ R, Disjoint (partialClique r (p i) (fresh i)) (X.image p))
    (hprivate : (R : Set ι).PairwiseDisjoint (fun i => partialClique r (p i) (fresh i)))
    (hdegree : HasCodegreeBound r (R.biUnion (fun i => partialClique r (p i) (fresh i))) DR)
    (root : Finset ι → Finset α)
    (hproot : ∀ Q ∈ H, ∀ i ∈ Q, p i ⊆ root Q)
    (htroot : ∀ Q ∈ H, ∀ i ∈ Q, i ∈ R → fresh i ⊆ root Q)
    (hrootcard : ∀ Q ∈ H, (root Q).card ≤ C)
    (hrootdegree : ∀ s, s.card = r - 1 →
      ((H.filter (fun Q => s ⊆ root Q)).card : ℝ) ≤ DH) :
    ∃ R' : Finset (Finset α), ∃ H' : Finset (Finset (Finset α)),
      IsRefiner r k R' (X.image p) H' ∧ Pseudorandom.IsUniform (X.image p ∪ R') r ∧
      R' ⊆ R.biUnion (fun i => partialClique r (p i) (fresh i)) ∧
      R'.card ≤ M * R.card ∧ (∀ Q ∈ H', (Q.biUnion id).card ≤ C) ∧
      HasCodegreeBound r R' DR ∧
      (∀ s, s.card = r - 1 → ((H'.filter (fun Q => s ⊆ Q.biUnion id)).card : ℝ) ≤ DH) ∧
      H'.card ≤ H.card := by
  classical
  have hex (i : ι) : ∃ G : Finset (Finset α), i ∈ R →
      G ⊆ partialClique r (p i) (fresh i) ∧ HasEdgeSignature r k (p i) G ∧ G.card = M := by
    by_cases hi : i ∈ R
    · obtain ⟨G, hG⟩ := hfake (p i) (fresh i) (hcard i (mem_union_right X hi))
        (hfresh i hi).1 (hfresh i hi).2
      exact ⟨G, fun _ => hG⟩
    · exact ⟨∅, fun h => False.elim (hi h)⟩
  choose G hG using hex
  let E := R.biUnion (fun i => partialClique r (p i) (fresh i))
  have hGE : ∀ i ∈ R, G i ⊆ E := by
    intro i hi e he
    exact mem_biUnion.mpr ⟨i, hi, (hG i hi).1 he⟩
  have hE : Pseudorandom.IsUniform E r := by
    intro e he
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    exact partialClique_uniform r (p i) (fresh i) e he
  have hEX : Disjoint E (X.image p) := by
    apply disjoint_left.mpr
    intro e he hx
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (havoid i hi) he hx
  have hGG : (R : Set ι).PairwiseDisjoint G := by
    intro i hi j hj hij
    exact (hprivate hi hj hij).mono (hG i hi).1 (hG j hj).1
  have hGroot : ∀ Q ∈ H, ∀ i ∈ Q, i ∈ R → (G i).biUnion id ⊆ root Q := by
    intro Q hQ i hiQ hi v hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    have hepartial := (hG i hi).1 he
    exact ((mem_powersetCard.mp (mem_sdiff.mp hepartial).1).1.trans
      (union_subset (hproot Q hQ i hiQ) (htroot Q hQ i hiQ hi))) hve
  obtain ⟨R', H', href', hu, hsub, hc, hsize, hload, hH⟩ :=
    href.replace_bounded (fun i hi => hcard i (mem_union_left R hi)) hp G E hGE hE hEX hGG
      (fun i hi => (hG i hi).2.1) (fun i hi => (hG i hi).2.2.le)
      root hproot hGroot hrootcard hrootdegree
  exact ⟨R', H', href', hu, hsub, hc, hsize, hdegree.mono hsub, hload, hH⟩

/-- All gadget constants are uniform in the ambient vertex and label types. -/
theorem exists_fake_edge_conversion_constants (r k : ℕ) (hrk : r ≤ k) :
    ∃ N M : ℕ, ∀ (α : Type u) (ι : Type v) [DecidableEq α] [DecidableEq ι]
      (p : ι → Finset α) (R X : Finset ι) (H : Finset (Finset ι))
      (fresh : ι → Finset α) (root : Finset ι → Finset α) (C : ℕ) (DR DH : ℝ),
      IsLabeledRefiner r k p R X H →
      (∀ i ∈ X ∪ R, (p i).card = r) → Set.InjOn p X →
      (∀ i ∈ R, (fresh i).card = N ∧ Disjoint (p i) (fresh i)) →
      (∀ i ∈ R, Disjoint (partialClique r (p i) (fresh i)) (X.image p)) →
      (R : Set ι).PairwiseDisjoint (fun i => partialClique r (p i) (fresh i)) →
      HasCodegreeBound r (R.biUnion (fun i => partialClique r (p i) (fresh i))) DR →
      (∀ Q ∈ H, ∀ i ∈ Q, p i ⊆ root Q) →
      (∀ Q ∈ H, ∀ i ∈ Q, i ∈ R → fresh i ⊆ root Q) →
      (∀ Q ∈ H, (root Q).card ≤ C) →
      (∀ s, s.card = r - 1 → ((H.filter (fun Q => s ⊆ root Q)).card : ℝ) ≤ DH) →
      ∃ R' : Finset (Finset α), ∃ H' : Finset (Finset (Finset α)),
        IsRefiner r k R' (X.image p) H' ∧ Pseudorandom.IsUniform (X.image p ∪ R') r ∧
        R' ⊆ R.biUnion (fun i => partialClique r (p i) (fresh i)) ∧
        R'.card ≤ M * R.card ∧ (∀ Q ∈ H', (Q.biUnion id).card ≤ C) ∧
        HasCodegreeBound r R' DR ∧
        (∀ s, s.card = r - 1 → ((H'.filter (fun Q => s ⊆ Q.biUnion id)).card : ℝ) ≤ DH) ∧
        H'.card ≤ H.card := by
  obtain ⟨N, M, hfake⟩ := exists_fake_edge_partialClique_constants.{u} r k hrk
  exact ⟨N, M, fun α ι _ _ p R X H fresh root C DR DH href hcard hp hfresh
    havoid hprivate hdegree hproot htroot hrootcard hrootdegree =>
      labeled_refiner_replace_in_partialCliques (hfake α) href hcard hp fresh hfresh havoid
        hprivate hdegree root hproot htroot hrootcard hrootdegree⟩

/-- A positive fresh-set size is available for embedding theorems requiring it. -/
theorem exists_positive_fake_edge_conversion_constants (r k : ℕ) (hrk : r ≤ k) :
    ∃ N M : ℕ, 0 < N ∧ ∀ (α : Type u) (ι : Type v) [DecidableEq α] [DecidableEq ι]
      (p : ι → Finset α) (R X : Finset ι) (H : Finset (Finset ι))
      (fresh : ι → Finset α) (root : Finset ι → Finset α) (C : ℕ) (DR DH : ℝ),
      IsLabeledRefiner r k p R X H →
      (∀ i ∈ X ∪ R, (p i).card = r) → Set.InjOn p X →
      (∀ i ∈ R, (fresh i).card = N ∧ Disjoint (p i) (fresh i)) →
      (∀ i ∈ R, Disjoint (partialClique r (p i) (fresh i)) (X.image p)) →
      (R : Set ι).PairwiseDisjoint (fun i => partialClique r (p i) (fresh i)) →
      HasCodegreeBound r (R.biUnion (fun i => partialClique r (p i) (fresh i))) DR →
      (∀ Q ∈ H, ∀ i ∈ Q, p i ⊆ root Q) →
      (∀ Q ∈ H, ∀ i ∈ Q, i ∈ R → fresh i ⊆ root Q) →
      (∀ Q ∈ H, (root Q).card ≤ C) →
      (∀ s, s.card = r - 1 → ((H.filter (fun Q => s ⊆ root Q)).card : ℝ) ≤ DH) →
      ∃ R' : Finset (Finset α), ∃ H' : Finset (Finset (Finset α)),
        IsRefiner r k R' (X.image p) H' ∧ Pseudorandom.IsUniform (X.image p ∪ R') r ∧
        R' ⊆ R.biUnion (fun i => partialClique r (p i) (fresh i)) ∧
        R'.card ≤ M * R.card ∧ (∀ Q ∈ H', (Q.biUnion id).card ≤ C) ∧
        HasCodegreeBound r R' DR ∧
        (∀ s, s.card = r - 1 → ((H'.filter (fun Q => s ⊆ Q.biUnion id)).card : ℝ) ≤ DH) ∧
        H'.card ≤ H.card := by
  obtain ⟨N, M, hN, hfake⟩ := exists_positive_fake_edge_partialClique_constants.{u} r k hrk
  exact ⟨N, M, hN, fun α ι _ _ p R X H fresh root C DR DH href hcard hp hfresh
    havoid hprivate hdegree hproot htroot hrootcard hrootdegree =>
      labeled_refiner_replace_in_partialCliques (hfake α) href hcard hp fresh hfresh havoid
        hprivate hdegree root hproot htroot hrootcard hrootdegree⟩

end ExistenceOfDesigns.Uniform
