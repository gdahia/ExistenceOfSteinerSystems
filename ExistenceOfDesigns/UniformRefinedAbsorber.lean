/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module
public import ExistenceOfDesigns.UniformRefinerAssembly
public import ExistenceOfDesigns.UniformMultiplicityPackingCounts
public import ExistenceOfDesigns.UniformProofObligations
public import ExistenceOfDesigns.UniformPartialClique

/-! # Universal absorbers with a fixed bounded-incidence block family -/
@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset Filter

/-- An absorber whose possible blocks form a fixed uniform family with bounded edge incidence. -/
structure IsRefinedAbsorber {α : Type* } [DecidableEq α] (r k C : ℕ)
    (A X Z : Finset (Finset α)) : Prop where
  disjoint : Disjoint A X
  blocks_uniform : Pseudorandom.IsUniform Z k
  blocks_degree : ∀ e, e.card = r → subsetDegree Z e ≤ C
  absorb : ∀ L ⊆ X, IsDivisible r k L → ∃ B ⊆ Z, IsDecomposition r k (A ∪ L) B

/-- Existence of sparse refined absorbers for sufficiently sparse input hypergraphs. -/
def HasRefinedSparseAbsorbers (r k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard r →
      HasCodegreeBound r X (ρ * n) →
      ∃ A Z : Finset (Finset (Fin n)), A ⊆ univ.powersetCard r ∧
        IsRefinedAbsorber r k C A X Z ∧ HasCodegreeBound r A (ε * n)

variable {α : Type* } [DecidableEq α]

lemma IsRefinedAbsorber.toAbsorber {r k C : ℕ} {A X Z : Finset (Finset α)}
    (h : IsRefinedAbsorber r k C A X Z) : IsAbsorber r k A X :=
  ⟨h.disjoint, fun L hLX hL => by obtain ⟨B, _, hB⟩ := h.absorb L hLX hL; exact ⟨B, hB⟩⟩

lemma IsRefiner.refined_absorber {r k C : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    {R X : Finset (Finset α)} {H : Finset (Finset (Finset α))}
    (h : IsRefiner r k R X H) (hpart : ∀ e, Pseudorandom.degree H e ≤ C)
    (G : Finset (Finset α) → Finset (Finset α))
    (hbase : ∀ Q ∈ H, Disjoint (G Q) (X ∪ R))
    (hprivate : (H : Set (Finset (Finset α))).PairwiseDisjoint G)
    (hoff : ∀ Q ∈ H, ∃ B, IsDecomposition r k (G Q) B)
    (hon : ∀ Q ∈ H, ∃ B, IsDecomposition r k (G Q ∪ Q) B) :
    ∃ Z, IsRefinedAbsorber r k (C + 2) (R ∪ H.biUnion G) X Z := by
  classical
  have hchoose (Q : Finset (Finset α)) : ∃ B₀ B₁, Q ∈ H →
      IsDecomposition r k (G Q) B₀ ∧ IsDecomposition r k (G Q ∪ Q) B₁ := by
    by_cases hQ : Q ∈ H
    · obtain ⟨B₀, h₀⟩ := hoff Q hQ
      obtain ⟨B₁, h₁⟩ := hon Q hQ
      exact ⟨B₀, B₁, fun _ => ⟨h₀, h₁⟩⟩
    · exact ⟨∅, ∅, fun hh => (hQ hh).elim⟩
  choose B₀ B₁ hB using hchoose
  let Z := H.biUnion (fun Q => B₀ Q ∪ B₁ Q)
  refine ⟨Z, (h.absorber G hbase hprivate hoff hon).1, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨Q, hQ, hb⟩ := mem_biUnion.mp hb
    rcases mem_union.mp hb with hb | hb
    · exact (hB Q hQ).1.1 b hb
    · exact (hB Q hQ).2.1 b hb
  · intro e he
    have hG : (H.filter (fun Q => e ∈ G Q)).card ≤ 1 := by
      apply card_le_one.mpr
      intro Q hQ T hT
      by_contra hQT
      exact disjoint_left.mp (hprivate (mem_filter.mp hQ).1 (mem_filter.mp hT).1 hQT)
        (mem_filter.mp hQ).2 (mem_filter.mp hT).2
    have hb : subsetDegree Z e ≤ ∑ Q ∈ H, ((if e ∈ G Q then 1 else 0) + 
        (if e ∈ G Q ∪ Q then 1 else 0)) := by
      apply (subsetDegree_biUnion_le H (fun Q => B₀ Q ∪ B₁ Q) e).trans
      apply sum_le_sum
      intro Q hQ
      have hh := subsetDegree_union_le (B₀ Q) (B₁ Q) e
      rwa [(hB Q hQ).1.block_degree hr hrk e he, (hB Q hQ).2.block_degree hr hrk e he] at hh
    have hpoint (Q : Finset (Finset α)) :
        (if e ∈ G Q then 1 else 0) + (if e ∈ G Q ∪ Q then 1 else 0) ≤
          2 * (if e ∈ G Q then 1 else 0) + (if e ∈ Q then 1 else 0) := by
      by_cases hg : e ∈ G Q <;> by_cases hq : e ∈ Q <;> simp [hg, hq]
    have hsum := hb.trans (sum_le_sum (fun Q _ => hpoint Q))
    rw [sum_add_distrib, ← mul_sum] at hsum
    simp only [sum_boole, Nat.cast_id] at hsum
    have hp := hpart e
    change (H.filter (e ∈ ·)).card ≤ C at hp
    omega
  · intro L hLX hL
    obtain ⟨J, hJH, hJdis, hJcover⟩ := h.refine L hLX hL
    let E := fun Q => G Q ∪ if Q ∈ J then Q else ∅
    let blocks := fun Q => if Q ∈ J then B₁ Q else B₀ Q
    have hdec : ∀ Q ∈ H, IsDecomposition r k (E Q) (blocks Q) := by
      intro Q hQ
      by_cases hQJ : Q ∈ J <;> simp only [E, blocks, hQJ, if_pos, if_neg, ite_true, ite_false, union_empty]
      · exact (hB Q hQ).2
      · exact (hB Q hQ).1
    have hdis : (H : Set (Finset (Finset α))).PairwiseDisjoint E := by
      intro Q hQ T hT hQT
      apply disjoint_left.mpr
      intro e heQ heT
      have hm (Q : Finset (Finset α)) (he : e ∈ E Q) :
          e ∈ G Q ∨ Q ∈ J ∧ e ∈ Q := by
        by_cases hQJ : Q ∈ J <;> simpa [E, hQJ] using he
      rcases hm Q heQ with heQ | ⟨hQJ, heQ⟩ <;> rcases hm T heT with heT | ⟨hTJ, heT⟩
      · exact disjoint_left.mp (hprivate hQ hT hQT) heQ heT
      · exact disjoint_left.mp (hbase Q hQ) heQ (h.subset T hT heT)
      · exact disjoint_left.mp (hbase T hT) heT (h.subset Q hQ heQ)
      · exact disjoint_left.mp (hJdis hQJ hTJ hQT) heQ heT
    have hcover : H.biUnion E = (R ∪ H.biUnion G) ∪ L := by
      have hm (e : Finset α) (Q : Finset (Finset α)) : e ∈ E Q ↔ e ∈ G Q ∨ Q ∈ J ∧ e ∈ Q := by
        by_cases hQJ : Q ∈ J <;> simp [E, hQJ]
      have hsplit : H.biUnion E = H.biUnion G ∪ J.biUnion id := by
        ext e
        simp only [mem_biUnion, mem_union, hm]
        constructor
        · rintro ⟨Q, hQ, he | ⟨hQJ, he⟩⟩
          · exact Or.inl ⟨Q, hQ, he⟩
          · exact Or.inr ⟨Q, hQJ, he⟩
        · rintro (⟨Q, hQ, he⟩ | ⟨Q, hQ, he⟩)
          · exact ⟨Q, hQ, Or.inl he⟩
          · exact ⟨Q, hJH hQ, Or.inr ⟨hQ, he⟩⟩
      rw [hsplit, hJcover]
      ac_rfl
    refine ⟨H.biUnion blocks, ?_, hcover ▸ IsDecomposition.biUnion H E blocks hdec hdis⟩
    intro b hb
    obtain ⟨Q, hQ, hb⟩ := mem_biUnion.mp hb
    apply mem_biUnion.mpr
    refine ⟨Q, hQ, ?_⟩
    by_cases hQJ : Q ∈ J
    · exact mem_union_right _ (by simpa only [blocks, if_pos hQJ] using hb)
    · exact mem_union_left _ (by simpa only [blocks, if_neg hQJ] using hb)

end ExistenceOfDesigns.Uniform
