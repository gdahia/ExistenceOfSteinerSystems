/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalBounds

/-! # Codegrees of refined families of labeled cliques -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A clique containing a small set has an edge containing it. Thus bounded
participation of labels controls incidence on all subsets up to rank `r`. -/
lemma clique_family_subset_incidence_le {r k B : ℕ} (hrk : r ≤ k)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H : Finset (Finset ι)) (E : Finset ι)
    (hclique : ∀ Q ∈ H, IsLabeledClique r k p Q (t Q))
    (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hpart : ∀ i ∈ E, Pseudorandom.degree H i ≤ B)
    (s : Finset α) (hs : s.card ≤ r) :
    (H.filter (fun Q => s ⊆ t Q)).card ≤ B * labeledSubsetDegree p E s := by
  have hcover : H.filter (fun Q => s ⊆ t Q) ⊆
      (E.filter (fun i => s ⊆ p i)).biUnion (fun i => H.filter (i ∈ ·)) := by
    intro Q hQ
    obtain ⟨hQH, hst⟩ := mem_filter.mp hQ
    obtain ⟨e, hse, het, hecard⟩ := exists_subsuperset_card_eq hst hs
      ((hclique Q hQH).card ▸ hrk)
    have hem : e ∈ Q.image p := by
      rw [(hclique Q hQH).edges]
      exact mem_powersetCard.mpr ⟨het, hecard⟩
    obtain ⟨i, hiQ, rfl⟩ := mem_image.mp hem
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hsub Q hQH hiQ, hse⟩,
      mem_filter.mpr ⟨hQH, hiQ⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ i ∈ E.filter (fun i => s ⊆ p i), (H.filter (i ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ E.filter (fun i => s ⊆ p i), B :=
      sum_le_sum (fun i hi => hpart i (mem_filter.mp hi).1)
    _ = _ := by simp [labeledSubsetDegree, Nat.mul_comm]

omit [DecidableEq ι] in
lemma labeledSubsetDegree_eq_multiplicity {r : ℕ} (p : ι → Finset α)
    (E : Finset ι) (hE : ∀ i ∈ E, (p i).card = r) (s : Finset α) (hs : s.card = r) :
    labeledSubsetDegree p E s = (E.filter (p · = s)).card := by
  unfold labeledSubsetDegree
  congr 1
  apply filter_congr
  intro i hi
  constructor
  · intro hsi
    exact (eq_of_subset_of_card_le hsi (by rw [hE i hi, hs])).symm
  · intro hpi
    rw [hpi]

/-- Above rank `r`, family incidence is constant when multiplicities and
per-label participation are bounded. -/
lemma clique_family_large_subset_incidence_le {r k B μ : ℕ} (hrk : r ≤ k)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H : Finset (Finset ι)) (E : Finset ι)
    (hclique : ∀ Q ∈ H, IsLabeledClique r k p Q (t Q))
    (hsub : ∀ Q ∈ H, Q ⊆ E)
    (hpart : ∀ i ∈ E, Pseudorandom.degree H i ≤ B)
    (hE : ∀ i ∈ E, (p i).card = r)
    (hmult : ∀ e, (E.filter (p · = e)).card ≤ μ)
    (s : Finset α) (hs : r ≤ s.card) :
    (H.filter (fun Q => s ⊆ t Q)).card ≤ B * μ := by
  obtain ⟨e, hes, hecard⟩ := exists_subset_card_eq hs
  have hmono : H.filter (fun Q => s ⊆ t Q) ⊆ H.filter (fun Q => e ⊆ t Q) := by
    intro Q hQ
    exact mem_filter.mpr ⟨(mem_filter.mp hQ).1, hes.trans (mem_filter.mp hQ).2⟩
  have hb := clique_family_subset_incidence_le hrk p t H E hclique hsub hpart e hecard.le
  rw [labeledSubsetDegree_eq_multiplicity p E hE e hecard] at hb
  exact (card_le_card hmono).trans (hb.trans (Nat.mul_le_mul_left B (hmult e)))

/-- A refined lower clique can contain at most `r` old vertices when every
reserve edge meets the fresh pool and there is at most one input edge. -/
lemma IsLabeledClique.old_vertices_le {r k : ℕ} (hr : 0 < r)
    {p : ι → Finset α} {Q : Finset ι} {t : Finset α}
    (h : IsLabeledClique r k p Q t) (X A : Finset ι) (Y : Finset α)
    (hsub : Q ⊆ X ∪ A) (hfresh : ∀ i ∈ A, ¬ p i ⊆ Y)
    (hold : (Q ∩ X).card ≤ 1) : (t ∩ Y).card ≤ r := by
  have hcover : (t ∩ Y).powersetCard r ⊆ (Q ∩ X).image p := by
    intro e he
    obtain ⟨hetY, hecard⟩ := mem_powersetCard.mp he
    have heQ : e ∈ Q.image p := by
      rw [h.edges]
      exact mem_powersetCard.mpr ⟨hetY.trans inter_subset_left, hecard⟩
    obtain ⟨i, hiQ, rfl⟩ := mem_image.mp heQ
    have hiX : i ∈ X := by
      rcases mem_union.mp (hsub hiQ) with hiX | hiA
      · exact hiX
      · exact False.elim (hfresh i hiA (hetY.trans inter_subset_right))
    exact mem_image.mpr ⟨i, mem_inter.mpr ⟨hiQ, hiX⟩, rfl⟩
  have hc : (t ∩ Y).card.choose r ≤ 1 := by
    rw [← card_powersetCard]
    exact (card_le_card hcover).trans ((card_image_le).trans hold)
  by_contra hn
  have hle : r ≤ (t ∩ Y).card := by omega
  have hp := Nat.choose_pos hle
  have hone : (t ∩ Y).card.choose r = 1 := by omega
  have hor := Nat.choose_eq_one_iff.mp hone
  omega

lemma IsLabeledClique.old_vertices_input {r k : ℕ}
    {p : ι → Finset α} {Q : Finset ι} {t : Finset α}
    (h : IsLabeledClique r k p Q t) (X A : Finset ι) (Y : Finset α)
    (hsub : Q ⊆ X ∪ A) (hfresh : ∀ i ∈ A, ¬ p i ⊆ Y)
    (hold : (t ∩ Y).card = r) : ∃ i ∈ X, p i = t ∩ Y := by
  have heQ : t ∩ Y ∈ Q.image p := by
    rw [h.edges]
    exact mem_powersetCard.mpr ⟨inter_subset_left, hold⟩
  obtain ⟨i, hiQ, hpi⟩ := mem_image.mp heQ
  refine ⟨i, ?_, hpi⟩
  rcases mem_union.mp (hsub hiQ) with hiX | hiA
  · exact hiX
  · exact False.elim (hfresh i hiA (hpi ▸ inter_subset_right))

/-- A clique's face lying entirely in the old pool must be represented by an
input label. Consequently the incidence bound uses only input multiplicity. -/
lemma clique_family_old_face_incidence_le {r k B μ : ℕ}
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H : Finset (Finset ι)) (X A : Finset ι) (Y : Finset α)
    (hclique : ∀ Q ∈ H, IsLabeledClique r k p Q (t Q))
    (hsub : ∀ Q ∈ H, Q ⊆ X ∪ A)
    (hfresh : ∀ a ∈ A, ¬ p a ⊆ Y)
    (hpart : ∀ a ∈ X, Pseudorandom.degree H a ≤ B)
    (hmult : ∀ e, (X.filter (p · = e)).card ≤ μ)
    (s : Finset α) (hs : s.card = r) (hsY : s ⊆ Y) :
    (H.filter (fun Q => s ⊆ t Q)).card ≤ B * μ := by
  have hcover : H.filter (fun Q => s ⊆ t Q) ⊆
      (X.filter (p · = s)).biUnion (fun a => H.filter (a ∈ ·)) := by
    intro Q hQ
    obtain ⟨hQH, hst⟩ := mem_filter.mp hQ
    have hsQ : s ∈ Q.image p := by
      rw [(hclique Q hQH).edges]
      exact mem_powersetCard.mpr ⟨hst, hs⟩
    obtain ⟨a, haQ, has⟩ := mem_image.mp hsQ
    have haX : a ∈ X := by
      rcases mem_union.mp (hsub Q hQH haQ) with haX | haA
      · exact haX
      · exact False.elim (hfresh a haA (has ▸ hsY))
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨haX, has⟩,
      mem_filter.mpr ⟨hQH, haQ⟩⟩
  calc
    _ ≤ ((X.filter (p · = s)).biUnion (fun a => H.filter (a ∈ ·))).card :=
      card_le_card hcover
    _ ≤ ∑ a ∈ X.filter (p · = s), (H.filter (a ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _a ∈ X.filter (p · = s), B :=
      sum_le_sum (fun a ha => hpart a (mem_filter.mp ha).1)
    _ = B * (X.filter (p · = s)).card := by simp [Nat.mul_comm]
    _ ≤ B * μ := Nat.mul_le_mul_left _ (hmult s)

end ExistenceOfDesigns.Uniform
