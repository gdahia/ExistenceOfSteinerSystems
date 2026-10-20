/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerToOmniGlobal

/-! # Degree and multiplicity bounds for private placed absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma labeledSubsetDegree_le_of_multiplicity (p : ι → Finset α) (A : Finset ι)
    (E : Finset (Finset α)) (B : ℕ) (hsub : ∀ a ∈ A, p a ∈ E)
    (hmult : ∀ e, (A.filter (p · = e)).card ≤ B) (s : Finset α) :
    labeledSubsetDegree p A s ≤ B * subsetDegree E s := by
  classical
  have hcover : A.filter (s ⊆ p ·) ⊆
      (E.filter (s ⊆ ·)).biUnion (fun e => A.filter (p · = e)) := by
    intro a ha
    obtain ⟨ha, hs⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨p a, mem_filter.mpr ⟨hsub a ha, hs⟩,
      mem_filter.mpr ⟨ha, rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ e ∈ E.filter (s ⊆ ·), (A.filter (p · = e)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ E.filter (s ⊆ ·), B := sum_le_sum (fun e _ => hmult e)
    _ = _ := by simp [subsetDegree, Nat.mul_comm]

namespace PlacedAbsorberFamily
variable {r k : ℕ} {p : ι → Finset α} {H : Finset (Finset ι)}
  (F : PlacedAbsorberFamily r k p H)

/-- The union of the reserves added by all placed piece absorbers. -/
noncomputable def addedReserve : Finset (ι ⊕ F.NewLabel) := univ.biUnion F.reserve

/-- The union of the partial-clique edges available to the placed piece absorbers. -/
def partialEdges : Finset (Finset α) :=
  univ.biUnion (fun Q => partialClique r (pieceVertex p Q.val) (F.fresh Q))

lemma addedReserve_partial {a : ι ⊕ F.NewLabel} (ha : a ∈ F.addedReserve) :
    F.support a ∈ F.partialEdges := by
  obtain ⟨Q, _, hQ⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨Q, mem_univ _, F.reserve_partial Q hQ⟩

lemma addedReserve_uniform {a : ι ⊕ F.NewLabel} (ha : a ∈ F.addedReserve) :
    (F.support a).card = r := by
  obtain ⟨Q, _, hQ⟩ := mem_biUnion.mp ha
  exact partialClique_uniform r _ _ _ (F.reserve_partial Q hQ)

lemma addedReserve_fresh (P : Finset α) (hfresh : ∀ Q, F.fresh Q ⊆ P)
    {a : ι ⊕ F.NewLabel} (ha : a ∈ F.addedReserve) :
    (F.support a ∩ P).Nonempty := by
  obtain ⟨Q, _, hQ⟩ := mem_biUnion.mp ha
  obtain ⟨v, hva, hvF, _⟩ := partialClique_fresh (F.reserve_partial Q hQ)
  exact ⟨v, mem_inter.mpr ⟨hva, hfresh Q hvF⟩⟩

lemma addedReserve_multiplicity (B : ℕ) (hsize : ∀ Q, F.size Q ≤ B)
    (hdisj : ∀ Q T, Q ≠ T → Disjoint
      (partialClique r (pieceVertex p Q.val) (F.fresh Q))
      (partialClique r (pieceVertex p T.val) (F.fresh T))) (e : Finset α) :
    (F.addedReserve.filter (F.support · = e)).card ≤ B := by
  by_cases hn : (F.addedReserve.filter (F.support · = e)).Nonempty
  · obtain ⟨a, ha, hae⟩ := (show ∃ a ∈ F.addedReserve, F.support a = e by
      simpa only [Finset.Nonempty, mem_filter] using hn)
    obtain ⟨Q, _, haQ⟩ := mem_biUnion.mp ha
    have hsub : F.addedReserve.filter (F.support · = e) ⊆ F.reserve Q := by
      intro b hb
      obtain ⟨hb, hbe⟩ := mem_filter.mp hb
      obtain ⟨T, _, hbT⟩ := mem_biUnion.mp hb
      have hTQ : T = Q := by
        by_contra hne
        have heT := F.reserve_partial T hbT
        have heQ := F.reserve_partial Q haQ
        rw [hbe] at heT
        rw [hae] at heQ
        exact disjoint_left.mp (hdisj T Q hne) heT heQ
      simpa [hTQ] using hbT
    exact (card_le_card hsub).trans ((F.reserve_card_le Q).trans (hsize Q))
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

lemma addedReserve_multiplicity_of_incidence (B L : ℕ) (hsize : ∀ Q, F.size Q ≤ B)
    (hinc : ∀ e, ((univ : Finset H).filter (fun Q =>
      e ∈ partialClique r (pieceVertex p Q.val) (F.fresh Q))).card ≤ L) (e : Finset α) :
    (F.addedReserve.filter (F.support · = e)).card ≤ B*L := by
  let I := (univ : Finset H).filter (fun Q =>
    e ∈ partialClique r (pieceVertex p Q.val) (F.fresh Q))
  have hsub : F.addedReserve.filter (F.support · = e) ⊆ I.biUnion F.reserve := by
    intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨Q, _, haQ⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨mem_univ _, he ▸ F.reserve_partial Q haQ⟩, haQ⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ Q ∈ I, (F.reserve Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ I, B := sum_le_sum (fun Q _ => (F.reserve_card_le Q).trans (hsize Q))
    _ = B * I.card := by simp [Nat.mul_comm]
    _ ≤ B * L := Nat.mul_le_mul_left B (hinc e)

lemma addedReserve_degree_of_incidence (B L : ℕ) (hsize : ∀ Q, F.size Q ≤ B)
    (hinc : ∀ e, ((univ : Finset H).filter (fun Q =>
      e ∈ partialClique r (pieceVertex p Q.val) (F.fresh Q))).card ≤ L) (s : Finset α) :
    labeledSubsetDegree F.support F.addedReserve s ≤ B*L * subsetDegree F.partialEdges s :=
  labeledSubsetDegree_le_of_multiplicity F.support F.addedReserve F.partialEdges (B*L)
    (fun _ ha => F.addedReserve_partial ha)
    (F.addedReserve_multiplicity_of_incidence B L hsize hinc) s

lemma addedReserve_degree (B : ℕ) (hsize : ∀ Q, F.size Q ≤ B)
    (hdisj : ∀ Q T, Q ≠ T → Disjoint
      (partialClique r (pieceVertex p Q.val) (F.fresh Q))
      (partialClique r (pieceVertex p T.val) (F.fresh T))) (s : Finset α) :
    labeledSubsetDegree F.support F.addedReserve s ≤ B * subsetDegree F.partialEdges s :=
  labeledSubsetDegree_le_of_multiplicity F.support F.addedReserve F.partialEdges B
    (fun _ ha => F.addedReserve_partial ha) (F.addedReserve_multiplicity B hsize hdisj) s

lemma addedReserve_ambient (S : Finset α)
    (hroot : ∀ Q : H, pieceVertex p Q.val ⊆ S) (hfresh : ∀ Q, F.fresh Q ⊆ S)
    {a : ι ⊕ F.NewLabel} (ha : a ∈ F.addedReserve) : F.support a ⊆ S := by
  obtain ⟨Q, _, hQ⟩ := mem_biUnion.mp ha
  have hm := (mem_powersetCard.mp (mem_sdiff.mp (F.reserve_partial Q hQ)).1).1
  exact hm.trans (union_subset (hroot Q) (hfresh Q))

lemma totalReserve_degree_le (R : Finset ι) (B : ℕ) (hsize : ∀ Q, F.size Q ≤ B)
    (hdisj : ∀ Q T, Q ≠ T → Disjoint
      (partialClique r (pieceVertex p Q.val) (F.fresh Q))
      (partialClique r (pieceVertex p T.val) (F.fresh T))) (s : Finset α) :
    labeledSubsetDegree F.support (F.totalReserve R) s ≤
      labeledSubsetDegree p R s + B * subsetDegree F.partialEdges s := by
  have hu : labeledSubsetDegree F.support (F.totalReserve R) s ≤
      labeledSubsetDegree F.support (R.map Function.Embedding.inl) s +
        labeledSubsetDegree F.support F.addedReserve s := by
    unfold labeledSubsetDegree totalReserve addedReserve
    rw [filter_union]
    exact card_union_le _ _
  rw [labeledSubsetDegree_map_preserving_support p F.support Function.Embedding.inl
    (fun _ => rfl)] at hu
  exact hu.trans (Nat.add_le_add_left (F.addedReserve_degree B hsize hdisj s) _)

lemma totalReserve_multiplicity (R X : Finset ι) (M B : ℕ)
    (hmult : ∀ e, ((X ∪ R).filter (p · = e)).card ≤ M)
    (hsize : ∀ Q, F.size Q ≤ B)
    (hdisj : ∀ Q T, Q ≠ T → Disjoint
      (partialClique r (pieceVertex p Q.val) (F.fresh Q))
      (partialClique r (pieceVertex p T.val) (F.fresh T))) (e : Finset α) :
    ((X.map Function.Embedding.inl ∪ F.totalReserve R).filter (F.support · = e)).card ≤ M+B := by
  have heq : X.map Function.Embedding.inl ∪ F.totalReserve R =
      (X ∪ R).map Function.Embedding.inl ∪ F.addedReserve := by
    simp only [totalReserve, addedReserve, map_union, union_assoc]
  rw [heq, filter_union]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · rw [filter_map, card_map]
    exact hmult e
  · exact F.addedReserve_multiplicity B hsize hdisj e

end PlacedAbsorberFamily
end ExistenceOfDesigns.Uniform
