/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalReserve
public import ExistenceOfDesigns.UniformRefinerLink
public import ExistenceOfDesigns.UniformRefinerLabelMap

/-! # Extending a lower-uniformity omni-absorber to a local refiner -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
lemma IsLabeledDivisible.congr_on {r k : ℕ} {p p' : ι → Finset α}
    {E : Finset ι} (h : IsLabeledDivisible r k p E)
    (hp : ∀ i ∈ E, p i = p' i) : IsLabeledDivisible r k p' E := by
  intro s hs
  have heq : labeledSubsetDegree p' E s = labeledSubsetDegree p E s := by
    unfold labeledSubsetDegree
    congr 1
    apply filter_congr
    intro i hi
    rw [hp i hi]
  rw [heq]
  exact h s hs

/-- Local refinement only requires divisibility of the link at the center. -/
structure IsLocalRefiner (r k : ℕ) (S : Finset α) (p : ι → Finset α)
    (R X Y : Finset ι) (H : Finset (Finset ι)) : Prop where
  disjoint : Disjoint R X
  remainder_subset : Y ⊆ R
  reserve_divisible : IsLabeledDivisible r k p R
  divisible : ∀ Q ∈ H, IsLabeledDivisible r k p Q
  subset : ∀ Q ∈ H, Q ⊆ X ∪ R
  refine : ∀ L ⊆ X, IsLabeledDivisible (r - S.card) (k - S.card)
      (fun i => p i \ S) L →
    ∃ J ⊆ H, (J : Set (Finset ι)).PairwiseDisjoint id ∧
      J.biUnion id ⊆ L ∪ R ∧ (L ∪ R) \ J.biUnion id ⊆ Y

/-- A globally divisible input has the locally divisible link required here. -/
lemma IsLocalRefiner.toRefinerWithRemainder {r k : ℕ} {S : Finset α}
    {p : ι → Finset α} {R X Y : Finset ι} {H : Finset (Finset ι)}
    (h : IsLocalRefiner r k S p R X Y H) (hS : ∀ i ∈ X, S ⊆ p i) :
    IsLabeledRefinerWithRemainder r k p R X Y H := by
  refine ⟨h.disjoint, h.remainder_subset.trans subset_union_right,
    h.reserve_divisible, h.divisible, h.subset, ?_⟩
  intro L hLX hL
  have hlink := hL.link S
  have heq : labeledLinkEdges p L S = L := filter_eq_self.mpr (fun i hi => hS i (hLX hi))
  rw [heq] at hlink
  exact h.refine L hLX hlink

/-- The local refinement pieces using auxiliary copy index zero. -/
def localRefinerFamily (r M : ℕ) (S : Finset α) (t : Finset ι → Finset α)
    (H : Finset (Finset ι)) : Finset (Finset (LocalRefinerLabel α ι M)) :=
  H.image (fun Q => localRefinerPiece r M S t Q 0)

/-- The local reserve labels whose supports do not contain the center. -/
def localRefinerRemainder (r M : ℕ) (S : Finset α) (p : ι → Finset α)
    (t : Finset ι → Finset α) (H J₀ : Finset (Finset ι)) :
    Finset (LocalRefinerLabel α ι M) :=
  (localRefinerReserve r M S t H J₀).filter
    (fun a => ¬ S ⊆ localRefinerSupport S p M a)

lemma localRefinerFamily_union (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (J : Finset (Finset ι)) :
    (localRefinerFamily r M S t J).biUnion id =
      J.biUnion (fun Q => localRefinerPiece r M S t Q 0) := by
  rw [localRefinerFamily, image_biUnion]
  rfl

lemma localRefinerFamily_disjoint (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) {J : Finset (Finset ι)}
    (hJ : (J : Set (Finset ι)).PairwiseDisjoint id) :
    ((localRefinerFamily r M S t J : Finset (Finset (LocalRefinerLabel α ι M))) :
      Set (Finset (LocalRefinerLabel α ι M))).PairwiseDisjoint id := by
  intro Q hQ P hP hQP
  obtain ⟨Q, hQJ, rfl⟩ := mem_image.mp hQ
  obtain ⟨P, hPJ, rfl⟩ := mem_image.mp hP
  have hne : Q ≠ P := fun heq => hQP (congrArg (fun Q => localRefinerPiece r M S t Q 0) heq)
  exact localRefinerPiece_disjoint S t (hJ hQJ hPJ hne) hne 0 0

lemma localRefinerReserve_inr_no_center {r M : ℕ} (S : Finset α)
    (t : Finset ι → Finset α) {H J₀ : Finset (Finset ι)}
    {a : (Finset ι × Finset α) × Fin (M + 1)}
    (ha : Sum.inr a ∈ localRefinerReserve r M S t H J₀) : ¬ S ⊆ a.1.2 := by
  rcases mem_union.mp ha with hbase | hlast
  · have haux := ((inr_mem_localRefinerBase _ _ _ _).mp hbase).1
    exact (mem_filter.mp ((mem_localRefinerAuxiliary _ _ _ _ _ _).mp haux).2).2
  · obtain ⟨Q, hQ, haQ⟩ := mem_biUnion.mp hlast
    exact (mem_filter.mp ((inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp haQ).1).2

/-- The construction needs only a lower-uniformity clique partition for every
allowed subset, with all lower vertices disjoint from the center. -/
theorem localRefiner_of_lower_omni {r k M : ℕ} (S : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    {A X : Finset ι} {H J₀ : Finset (Finset ι)}
    (hSr : S.card ≤ r) (hSk : S.card ≤ k) (hM : 0 < M)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (h : IsLabeledRefiner (r - S.card) (k - S.card) p A X H)
    (hclique : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (hSt : ∀ Q ∈ H, Disjoint S (t Q))
    (hSX : ∀ i ∈ X, Disjoint S (p i))
    (hJH : J₀ ⊆ H) (hJdisj : (J₀ : Set (Finset ι)).PairwiseDisjoint id)
    (hJcover : J₀.biUnion id = A) :
    IsLocalRefiner r k S (localRefinerSupport S p M)
      (localRefinerReserve r M S t H J₀) (X.map Function.Embedding.inl)
      (localRefinerRemainder r M S p t H J₀) (localRefinerFamily r M S t H) := by
  constructor
  · apply disjoint_left.mpr
    intro a ha haX
    obtain ⟨i, hi, rfl⟩ := mem_map.mp haX
    have hiA := (inl_mem_localRefinerReserve _ _ _ _ _ _ _).mp ha
    rw [hJcover] at hiA
    exact disjoint_left.mp h.disjoint hiA hi
  · exact filter_subset _ _
  · exact localRefinerReserve_divisible S p t H J₀ hSr hSk hmod hJH hJdisj hclique hSt
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    exact (localRefinerPiece_clique S p t Q hSr hSk (hSt Q hQH) (hclique Q hQH) 0).divisible
  · intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_image.mp hQ
    apply localRefinerPiece_subset_reserve hM S t hQH
    rw [hJcover]
    exact h.subset Q hQH
  · intro L hLX hL
    obtain ⟨U, hUX, hUL⟩ := subset_map_iff.mp hLX
    have hUdiv : IsLabeledDivisible (r - S.card) (k - S.card) p U := by
      have hm := (labeledDivisible_map_iff (r - S.card) (k - S.card)
        (fun i => (S ∪ p i) \ S) (fun a => localRefinerSupport S p M a \ S)
        Function.Embedding.inl (fun _ => rfl) U).mp (hUL ▸ hL)
      apply hm.congr_on
      intro i hi
      simpa only [union_sdiff_left] using sdiff_eq_left.mpr (hSX i (hUX hi)).symm
    obtain ⟨J, hJH', hJd, hJA⟩ := h.refine U hUX hUdiv
    refine ⟨localRefinerFamily r M S t J, image_subset_image hJH',
      localRefinerFamily_disjoint r M S t hJd, ?_, ?_⟩
    · rw [localRefinerFamily_union]
      intro a ha
      obtain ⟨Q, hQ, haQ⟩ := mem_biUnion.mp ha
      have hQU : Q ⊆ U ∪ J₀.biUnion id := by
        rw [hJcover, union_comm, ← hJA]
        exact subset_biUnion_of_mem id hQ
      have hs := localRefinerPiece_subset_reserve (r := r) hM S t (hJH' hQ) hQU
      rw [← hUL] at hs
      exact hs haQ
    · intro a ha
      obtain ⟨haLR, haJ⟩ := mem_sdiff.mp ha
      have hinr : ∃ b, a = Sum.inr b := by
        cases a with
        | inr b => exact ⟨b, rfl⟩
        | inl i =>
          exfalso
          apply haJ
          rw [localRefinerFamily_union]
          have hiUA : i ∈ J.biUnion id := by
            rw [hJA]
            rcases mem_union.mp haLR with hiL | hiR
            · rw [hUL] at hiL
              exact mem_union_right _ (by simpa using hiL)
            · exact mem_union_left _ (hJcover ▸
                (inl_mem_localRefinerReserve _ _ _ _ _ _ _).mp hiR)
          obtain ⟨Q, hQ, hiQ⟩ := mem_biUnion.mp hiUA
          exact mem_biUnion.mpr ⟨Q, hQ, (inl_mem_localRefinerPiece _ _ _ _ _ _ _).mpr hiQ⟩
      obtain ⟨b, rfl⟩ := hinr
      have hbR : Sum.inr b ∈ localRefinerReserve r M S t H J₀ := by
        rcases mem_union.mp haLR with hbL | hbR
        · have hbX := hLX hbL
          simp at hbX
        · exact hbR
      exact mem_filter.mpr ⟨hbR, localRefinerReserve_inr_no_center S t hbR⟩

end ExistenceOfDesigns.Uniform
