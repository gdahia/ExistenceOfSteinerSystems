/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerToOmniBounds
public import ExistenceOfSteinerSystems.RefinerAssembly

/-! # Bounded label participation after private absorption -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma IsLabeledCliqueDecomposition.degree_le_one {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledCliqueDecomposition r k p E H) (i : ι) : Pseudorandom.degree H i ≤ 1 := by
  apply card_le_one.mpr
  intro Q hQ T hT
  obtain ⟨hQ, hiQ⟩ := mem_filter.mp hQ
  obtain ⟨hT, hiT⟩ := mem_filter.mp hT
  by_contra hne
  exact disjoint_left.mp (h.disjoint hQ hT hne) hiQ hiT

lemma IsLabeledCliqueDecomposition.degree_eq_zero {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledCliqueDecomposition r k p E H) (i : ι) (hi : i ∉ E) :
    Pseudorandom.degree H i = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro Q hQ
  exact hi (h.subset (mem_filter.mp hQ).1 (mem_filter.mp hQ).2)

namespace PlacedAbsorberFamily
variable {r k : ℕ} {p : ι → Finset α} {H : Finset (Finset ι)}
  (F : PlacedAbsorberFamily r k p H)

lemma off_old_degree (Q : H) (i : ι) : Pseudorandom.degree (F.off Q) (Sum.inl i) = 0 := by
  apply (F.off_decomposition Q).degree_eq_zero
  intro hi
  obtain ⟨j, hj⟩ := F.reserve_new Q hi
  cases hj

lemma on_old_degree_le (Q : H) (i : ι) :
    Pseudorandom.degree (F.on Q) (Sum.inl i) ≤ if i ∈ Q.val then 1 else 0 := by
  split_ifs with hi
  · exact (F.on_decomposition Q).degree_le_one _
  · apply Nat.le_of_eq
    apply (F.on_decomposition Q).degree_eq_zero
    intro hh
    rcases mem_union.mp hh with hh | hh
    · obtain ⟨j, hj⟩ := F.reserve_new Q hh
      cases hj
    · exact hi (by simpa using hh)

lemma totalCliques_old_degree (i : ι) :
    Pseudorandom.degree F.totalCliques (Sum.inl i) ≤ Pseudorandom.degree H i := by
  calc
    _ ≤ ∑ Q : H, Pseudorandom.degree (F.off Q ∪ F.on Q) (Sum.inl i) :=
      degree_biUnion_le _ _ _
    _ ≤ ∑ Q : H, (if i ∈ Q.val then 1 else 0) := by
      apply sum_le_sum
      intro Q _
      have hh := degree_union_le (F.off Q) (F.on Q) (Sum.inl i)
      rw [F.off_old_degree, zero_add] at hh
      exact hh.trans (F.on_old_degree_le Q i)
    _ = _ := by
      change (∑ Q ∈ H.attach, if i ∈ Q.val then 1 else 0) = _
      rw [sum_attach H (fun Q : Finset ι => if i ∈ Q then 1 else 0)]
      simp [Pseudorandom.degree]

lemma component_new_degree_zero (Q T : H) (j : Fin (F.size T)) (hQT : Q ≠ T) :
    Pseudorandom.degree (F.off Q ∪ F.on Q) (Sum.inr ⟨T, j⟩) = 0 := by
  have hn : Sum.inr ⟨T, j⟩ ∉ F.reserve Q ∪ Q.val.map Function.Embedding.inl := by
    intro hh
    rcases mem_union.mp hh with hh | hh
    · obtain ⟨l, hl⟩ := F.reserve_new Q hh
      exact hQT (congrArg Sigma.fst (Sum.inr.inj hl)).symm
    · simpa using hh
  have hon := (F.on_decomposition Q).degree_eq_zero _ hn
  have hoff := (F.off_decomposition Q).degree_eq_zero _
    (fun hh => hn (mem_union_left _ hh))
  exact Nat.eq_zero_of_le_zero (by simpa [hon, hoff] using
    (degree_union_le (F.off Q) (F.on Q) (Sum.inr ⟨T, j⟩)))

lemma totalCliques_new_degree (a : F.NewLabel) :
    Pseudorandom.degree F.totalCliques (Sum.inr a) ≤ 2 := by
  calc
    _ ≤ ∑ Q : H, Pseudorandom.degree (F.off Q ∪ F.on Q) (Sum.inr a) :=
      degree_biUnion_le _ _ _
    _ = Pseudorandom.degree (F.off a.1 ∪ F.on a.1) (Sum.inr a) := by
      apply sum_eq_single a.1
      · intro Q _ hQ
        exact F.component_new_degree_zero Q a.1 a.2 hQ
      · simp
    _ ≤ _ := (degree_union_le _ _ _).trans (Nat.add_le_add
      ((F.off_decomposition a.1).degree_le_one _) ((F.on_decomposition a.1).degree_le_one _))

lemma totalCliques_degree (C : ℕ) (hC : 2 ≤ C) (hpart : ∀ i, Pseudorandom.degree H i ≤ C)
    (a : ι ⊕ F.NewLabel) : Pseudorandom.degree F.totalCliques a ≤ C := by
  cases a with
  | inl i => exact (F.totalCliques_old_degree i).trans (hpart i)
  | inr a => exact (F.totalCliques_new_degree a).trans hC

lemma totalCliques_old_card (X : Finset ι) (hold : ∀ Q ∈ H, (Q ∩ X).card ≤ 1)
    {B : Finset (ι ⊕ F.NewLabel)} (hB : B ∈ F.totalCliques) :
    (B ∩ X.map Function.Embedding.inl).card ≤ 1 := by
  obtain ⟨Q, _, hB⟩ := mem_biUnion.mp hB
  have hsub : B ⊆ F.reserve Q ∪ Q.val.map Function.Embedding.inl := by
    rcases mem_union.mp hB with hB | hB
    · exact ((F.off_decomposition Q).subset hB).trans subset_union_left
    · exact (F.on_decomposition Q).subset hB
  have hs : B ∩ X.map Function.Embedding.inl ⊆ (Q.val ∩ X).map Function.Embedding.inl := by
    intro a ha
    obtain ⟨haB, haX⟩ := mem_inter.mp ha
    rcases mem_union.mp (hsub haB) with haR | haQ
    · exact False.elim (disjoint_left.mp (F.reserve_disjoint_old Q X) haR haX)
    · rw [map_inter]
      exact mem_inter.mpr ⟨haQ, haX⟩
  exact (card_le_card hs).trans (by simpa using hold Q.val Q.property)

end PlacedAbsorberFamily
end SteinerSystems.Uniform
