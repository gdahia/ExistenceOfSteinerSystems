/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerLabelMap
public import ExistenceOfSteinerSystems.UniformRefinerFakeEdgeRelabeling

/-! # Replacing reserve labels while retaining parallel input edges -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

lemma labeledSubsetDegree_biUnion_eq (p : κ → Finset α) (I : Finset ι)
    (T : ι → Finset κ) (hT : (I : Set ι).PairwiseDisjoint T) (s : Finset α) :
    labeledSubsetDegree p (I.biUnion T) s = ∑ i ∈ I, labeledSubsetDegree p (T i) s := by
  unfold labeledSubsetDegree
  rw [filter_biUnion]
  exact card_biUnion (fun i hi j hj hij =>
    (hT hi hj hij).mono (filter_subset _ _) (filter_subset _ _))

lemma IsLabeledDivisible.replace_labels {r k : ℕ} {p : ι → Finset α}
    {Q : Finset ι} (h : IsLabeledDivisible r k p Q)
    (q : κ → Finset α) (T : ι → Finset κ)
    (hT : (Q : Set ι).PairwiseDisjoint T)
    (hsig : ∀ i ∈ Q, ∀ s : Finset α, s.card < r →
      Nat.ModEq ((k-s.card).choose (r-s.card)) (labeledSubsetDegree q (T i) s)
        (if s ⊆ p i then 1 else 0)) :
    IsLabeledDivisible r k q (Q.biUnion T) := by
  intro s hs
  rw [labeledSubsetDegree_biUnion_eq q Q T hT]
  have hm := Nat.ModEq.sum (fun i hi => hsig i hi s hs)
  apply Nat.modEq_zero_iff_dvd.mp
  exact hm.trans (by simpa only [← card_filter, labeledSubsetDegree] using (h s hs).modEq_zero_nat)

/-- Only reserve labels are replaced; original input labels remain distinct even
when they have equal vertex supports. -/
theorem IsLabeledRefiner.replace_labels {r k : ℕ} {p : ι → Finset α}
    {R X : Finset ι} {H : Finset (Finset ι)} (h : IsLabeledRefiner r k p R X H)
    (q : κ → Finset α) (f : ι ↪ κ) (hf : ∀ i, q (f i) = p i)
    (T : ι → Finset κ)
    (hT : ((X ∪ R : Finset ι) : Set ι).PairwiseDisjoint T)
    (hsig : ∀ i ∈ X ∪ R, ∀ s : Finset α, s.card < r →
      Nat.ModEq ((k-s.card).choose (r-s.card)) (labeledSubsetDegree q (T i) s)
        (if s ⊆ p i then 1 else 0))
    (hX : ∀ i ∈ X, T i = {f i}) :
    IsLabeledRefiner r k q (R.biUnion T) (X.map f) (H.image (fun Q => Q.biUnion T)) := by
  have himage (Q : Finset ι) (hQ : Q ⊆ X) : Q.biUnion T = Q.map f := by
    ext j
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨i, hi, hji⟩
      rw [hX i (hQ hi), mem_singleton] at hji
      exact ⟨i, hi, hji.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by rw [hX i (hQ hi)]; exact mem_singleton_self _⟩
  constructor
  · rw [← himage X Subset.rfl]
    exact biUnion_disjoint_of_label_disjoint (X ∪ R) T hT
      subset_union_right subset_union_left h.disjoint
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    exact (h.divisible Q hQH).replace_labels q T
      (fun i hi j hj hij => hT (h.subset Q hQH hi) (h.subset Q hQH hj) hij)
      (fun i hi => hsig i (h.subset Q hQH hi))
  · intro Q hQ j hj
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
    rcases mem_union.mp (h.subset Q hQH hi) with hiX | hiR
    · apply mem_union_left
      rw [hX i hiX, mem_singleton] at hji
      exact mem_map.mpr ⟨i, hiX, hji.symm⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hiR, hji⟩)
  · intro L hLX hLdiv
    obtain ⟨L₀, hL₀X, hL₀⟩ := subset_map_iff.mp hLX
    have hLdiv₀ : IsLabeledDivisible r k p L₀ :=
      (labeledDivisible_map_iff r k p q f hf L₀).mp (hL₀ ▸ hLdiv)
    obtain ⟨J, hJH, hJdisj, hJcover⟩ := h.refine L₀ hL₀X hLdiv₀
    refine ⟨J.image (fun Q => Q.biUnion T), image_subset_image hJH, ?_, ?_⟩
    · intro U hU V hV hUV
      obtain ⟨U, hUJ, rfl⟩ := mem_image.mp hU
      obtain ⟨V, hVJ, rfl⟩ := mem_image.mp hV
      have huv : U ≠ V := fun huv => hUV (congrArg (fun Q => Q.biUnion T) huv)
      exact biUnion_disjoint_of_label_disjoint (X ∪ R) T hT
        (h.subset U (hJH hUJ)) (h.subset V (hJH hVJ)) (hJdisj hUJ hVJ huv)
    · rw [biUnion_image_biUnion, hJcover, union_biUnion, himage L₀ hL₀X, hL₀]

end SteinerSystems.Uniform
