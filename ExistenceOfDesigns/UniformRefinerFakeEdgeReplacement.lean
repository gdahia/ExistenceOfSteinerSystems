/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerFakeEdgeEmbedding
public import ExistenceOfDesigns.UniformSparsity
public import ExistenceOfDesigns.RefinerReplacementBounds

/-! # Finite conversion from labeled refiners to simple refiners -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Enlarged piece roots directly control the incidence of replacement pieces. -/
lemma replacement_subset_incidence_le (H : Finset (Finset ι))
    (G : ι → Finset (Finset α)) (root : Finset ι → Finset α)
    (hroot : ∀ Q ∈ H, (Q.biUnion G).biUnion id ⊆ root Q) (s : Finset α) :
    ((H.image (fun Q => Q.biUnion G)).filter (fun Q => s ⊆ Q.biUnion id)).card ≤
      (H.filter (fun Q => s ⊆ root Q)).card := by
  have hsub : (H.image (fun Q => Q.biUnion G)).filter (fun Q => s ⊆ Q.biUnion id) ⊆
      (H.filter (fun Q => s ⊆ root Q)).image (fun Q => Q.biUnion G) := by
    intro Q hQ
    obtain ⟨hQ, hs⟩ := mem_filter.mp hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    exact mem_image.mpr ⟨Q, mem_filter.mpr ⟨hQH, hs.trans (hroot Q hQH)⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- Private replacement graphs preserve the refiner and all supplied enlarged
root bounds. The reserve degree bound is inherited from the containing graph. -/
theorem IsLabeledRefiner.replace_bounded {r k C M : ℕ} {D : ℝ}
    {p : ι → Finset α} {R X : Finset ι} {H : Finset (Finset ι)}
    (href : IsLabeledRefiner r k p R X H)
    (hcard : ∀ i ∈ X, (p i).card = r) (hp : Set.InjOn p X)
    (G : ι → Finset (Finset α)) (E : Finset (Finset α))
    (hG : ∀ i ∈ R, G i ⊆ E) (hE : Pseudorandom.IsUniform E r)
    (havoid : Disjoint E (X.image p)) (hprivate : (R : Set ι).PairwiseDisjoint G)
    (hsig : ∀ i ∈ R, HasEdgeSignature r k (p i) (G i))
    (hsize : ∀ i ∈ R, (G i).card ≤ M)
    (root : Finset ι → Finset α)
    (hproot : ∀ Q ∈ H, ∀ i ∈ Q, p i ⊆ root Q)
    (hGroot : ∀ Q ∈ H, ∀ i ∈ Q, i ∈ R → (G i).biUnion id ⊆ root Q)
    (hrootcard : ∀ Q ∈ H, (root Q).card ≤ C)
    (hrootdegree : ∀ s, s.card = r - 1 →
      ((H.filter (fun Q => s ⊆ root Q)).card : ℝ) ≤ D) :
    ∃ R' : Finset (Finset α), ∃ H' : Finset (Finset (Finset α)),
      IsRefiner r k R' (X.image p) H' ∧ Pseudorandom.IsUniform (X.image p ∪ R') r ∧
      R' ⊆ E ∧ R'.card ≤ M * R.card ∧
      (∀ Q ∈ H', (Q.biUnion id).card ≤ C) ∧
      (∀ s, s.card = r - 1 → ((H'.filter (fun Q => s ⊆ Q.biUnion id)).card : ℝ) ≤ D) ∧
      H'.card ≤ H.card := by
  classical
  let G' : ι → Finset (Finset α) := fun i => if i ∈ X then {p i} else G i
  have hX (i : ι) (hi : i ∈ X) : G' i = {p i} := if_pos hi
  have hR (i : ι) (hi : i ∈ R) : G' i = G i :=
    if_neg (fun hx => disjoint_left.mp href.disjoint hi hx)
  have hprivate' : ((X ∪ R : Finset ι) : Set ι).PairwiseDisjoint G' := by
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
        exact disjoint_singleton_left.mpr (fun he =>
          disjoint_left.mp havoid (hG j hjR he) (mem_image.mpr ⟨i, hiX, rfl⟩))
    · have hiR := (mem_union.mp hi).resolve_left hiX
      rw [hR i hiR]
      by_cases hjX : j ∈ X
      · rw [hX j hjX]
        exact disjoint_singleton_right.mpr (fun he =>
          disjoint_left.mp havoid (hG i hiR he) (mem_image.mpr ⟨j, hjX, rfl⟩))
      · have hjR := (mem_union.mp hj).resolve_left hjX
        rw [hR j hjR]
        exact hprivate hiR hjR hij
  have hsig' : ∀ i ∈ X ∪ R, HasEdgeSignature r k (p i) (G' i) := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · rw [hX i hi]
      exact HasEdgeSignature.singleton r k (p i)
    · rw [hR i hi]
      exact hsig i hi
  have hRsub : R.biUnion G' ⊆ E := by
    intro e he
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    rw [hR i hi] at he
    exact hG i hi he
  have hroots (Q) (hQ : Q ∈ H) : (Q.biUnion G').biUnion id ⊆ root Q := by
    intro v hv
    obtain ⟨e, heQ, hve⟩ := mem_biUnion.mp hv
    obtain ⟨i, hiQ, hei⟩ := mem_biUnion.mp heQ
    rcases mem_union.mp (href.subset Q hQ hiQ) with hiX | hiR
    · rw [hX i hiX, mem_singleton] at hei
      exact hproot Q hQ i hiQ (hei ▸ hve)
    · rw [hR i hiR] at hei
      exact hGroot Q hQ i hiQ hiR (mem_biUnion.mpr ⟨e, hei, hve⟩)
  refine ⟨R.biUnion G', H.image (fun Q => Q.biUnion G'),
    href.replace G' hprivate' hsig' hX hp, ?_, hRsub, ?_, ?_, ?_, card_image_le⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact hcard i hi
    · exact hE e (hRsub he)
  · calc
      _ ≤ ∑ i ∈ R, (G' i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ R, M := sum_le_sum (fun i hi => by rw [hR i hi]; exact hsize i hi)
      _ = M * R.card := by simp [Nat.mul_comm]
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    exact (card_le_card (hroots Q hQH)).trans (hrootcard Q hQH)
  · intro s hs
    exact (Nat.cast_le.mpr (replacement_subset_incidence_le H G' root hroots s)).trans
      (hrootdegree s hs)

end ExistenceOfDesigns.Uniform
