/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalLabels
public import ExistenceOfDesigns.UniformRefinerComponentUnion

/-! # A divisible reserve for a general local refiner -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Embed the first `M` auxiliary edge copies into the local refiner label space. -/
def localRefinerBaseEmbedding (M : ℕ) :
    ((Finset ι × Finset α) × Fin M) ↪ LocalRefinerLabel α ι M where
  toFun a := Sum.inr (a.1, a.2.castSucc)
  inj' := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    have h' : a = b ∧ i = j := by simpa using h
    exact Prod.ext h'.1 h'.2

/-- The first `M` copies of the prescribed auxiliary piece-edge pairs. -/
def localRefinerBase (M : ℕ) (G : Finset (Finset ι × Finset α)) :
    Finset (LocalRefinerLabel α ι M) :=
  (G ×ˢ (univ : Finset (Fin M))).map (localRefinerBaseEmbedding M)

omit [DecidableEq α] [DecidableEq ι] in
@[simp] lemma inl_notMem_localRefinerBase (M : ℕ)
    (G : Finset (Finset ι × Finset α)) (i : ι) :
    Sum.inl i ∉ localRefinerBase M G := by
  simp [localRefinerBase, localRefinerBaseEmbedding]

omit [DecidableEq α] [DecidableEq ι] in
@[simp] lemma inr_mem_localRefinerBase (M : ℕ)
    (G : Finset (Finset ι × Finset α)) (a : Finset ι × Finset α) (j : Fin (M + 1)) :
    Sum.inr (a, j) ∈ localRefinerBase M G ↔ a ∈ G ∧ j.val < M := by
  constructor
  · intro h
    obtain ⟨⟨b, i⟩, hbi, heq⟩ := mem_map.mp h
    have heq' : b = a ∧ i.castSucc = j := by simpa [localRefinerBaseEmbedding] using heq
    refine ⟨heq'.1 ▸ (mem_product.mp hbi).1, ?_⟩
    rw [← heq'.2]
    exact i.isLt
  · rintro ⟨ha, hj⟩
    refine mem_map.mpr ⟨(a, ⟨j.val, hj⟩), mem_product.mpr ⟨ha, mem_univ _⟩, ?_⟩
    change Sum.inr (a, (⟨j.val, hj⟩ : Fin M).castSucc) = Sum.inr (a, j)
    congr 2

omit [DecidableEq ι] in
lemma localRefinerBase_degree (M : ℕ) (G : Finset (Finset ι × Finset α))
    (S : Finset α) (p : ι → Finset α) (s : Finset α) :
    labeledSubsetDegree (localRefinerSupport S p M) (localRefinerBase M G) s =
      (G.filter (fun a => s ⊆ a.2)).card * M := by
  unfold localRefinerBase labeledSubsetDegree
  rw [filter_map, card_map]
  have hf : (G ×ˢ (univ : Finset (Fin M))).filter
      ((fun a => s ⊆ localRefinerSupport S p M a) ∘ localRefinerBaseEmbedding M) =
      G.filter (fun a => s ⊆ a.2) ×ˢ univ := by
    ext a
    constructor
    · intro ha
      obtain ⟨haG, has⟩ := mem_filter.mp ha
      exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp haG).1, has⟩, mem_univ _⟩
    · intro ha
      obtain ⟨haG, _⟩ := mem_product.mp ha
      obtain ⟨haG, has⟩ := mem_filter.mp haG
      exact mem_filter.mpr ⟨mem_product.mpr ⟨haG, mem_univ _⟩, has⟩
  rw [hf, card_product, card_univ, Fintype.card_fin]

omit [DecidableEq ι] in
lemma localRefinerBase_divisible (r k M : ℕ)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (G : Finset (Finset ι × Finset α)) (S : Finset α) (p : ι → Finset α) :
    IsLabeledDivisible r k (localRefinerSupport S p M) (localRefinerBase M G) := by
  intro s hs
  rw [localRefinerBase_degree]
  exact dvd_mul_of_dvd_right (hmod s.card hs) _

/-- All pairs of a refinement piece and one of its missing edges. -/
def localRefinerAuxiliary (r : ℕ) (S : Finset α) (t : Finset ι → Finset α)
    (H : Finset (Finset ι)) : Finset (Finset ι × Finset α) :=
  H.biUnion (fun Q => (localRefinerMissing r S (t Q)).map
    ⟨fun e => (Q, e), fun _ _ h => (Prod.mk.inj h).2⟩)

@[simp] lemma mem_localRefinerAuxiliary (r : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (H : Finset (Finset ι)) (Q : Finset ι) (e : Finset α) :
    (Q, e) ∈ localRefinerAuxiliary r S t H ↔
      Q ∈ H ∧ e ∈ localRefinerMissing r S (t Q) := by
  constructor
  · intro h
    obtain ⟨P, hP, hPe⟩ := mem_biUnion.mp h
    obtain ⟨f, hf, hfe⟩ := mem_map.mp hPe
    change (P, f) = (Q, e) at hfe
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfe
    exact ⟨hP, hf⟩
  · rintro ⟨hQ, he⟩
    exact mem_biUnion.mpr ⟨Q, hQ, mem_map.mpr ⟨e, he, rfl⟩⟩

lemma localRefinerBase_disjoint_last (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (G : Finset (Finset ι × Finset α))
    (J : Finset (Finset ι)) :
    Disjoint (localRefinerBase M G)
      (J.biUnion (fun Q => localRefinerPiece r M S t Q (Fin.last M))) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨Q, hQ, haQ⟩ := mem_biUnion.mp hb
  cases a with
  | inl i => exact inl_notMem_localRefinerBase M G i ha
  | inr a =>
    have haM := (inr_mem_localRefinerBase M G a.1 a.2).mp ha
    have hj := ((inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp haQ).2.2
    rw [hj] at haM
    exact Nat.lt_irrefl _ haM.2

/-- The base auxiliary edges together with the final copies of the selected pieces. -/
def localRefinerReserve (r M : ℕ) (S : Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) : Finset (LocalRefinerLabel α ι M) :=
  localRefinerBase M (localRefinerAuxiliary r S t H) ∪
    J₀.biUnion (fun Q => localRefinerPiece r M S t Q (Fin.last M))

@[simp] lemma inl_mem_localRefinerReserve (r M : ℕ) (S : Finset α)
    (t : Finset ι → Finset α) (H J₀ : Finset (Finset ι)) (i : ι) :
    Sum.inl i ∈ localRefinerReserve r M S t H J₀ ↔ i ∈ J₀.biUnion id := by
  simp [localRefinerReserve]

lemma localRefinerReserve_divisible {r k M : ℕ} (S : Finset α)
    (p : ι → Finset α) (t : Finset ι → Finset α)
    (H J₀ : Finset (Finset ι)) (hSr : S.card ≤ r) (hSk : S.card ≤ k)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (hJH : J₀ ⊆ H) (hdisj : (J₀ : Set (Finset ι)).PairwiseDisjoint id)
    (hclique : ∀ Q ∈ H, IsLabeledClique (r - S.card) (k - S.card) p Q (t Q))
    (hSt : ∀ Q ∈ H, Disjoint S (t Q)) :
    IsLabeledDivisible r k (localRefinerSupport S p M)
      (localRefinerReserve r M S t H J₀) := by
  apply (localRefinerBase_divisible r k M hmod _ S p).union
  · exact IsLabeledDivisible.biUnion_indexed J₀ _
      (fun Q hQ => (localRefinerPiece_clique S p t Q hSr hSk
        (hSt Q (hJH hQ)) (hclique Q (hJH hQ)) _).divisible)
      (fun Q hQ P hP hQP => localRefinerPiece_disjoint S t
        (hdisj hQ hP hQP) hQP _ _)
  · exact localRefinerBase_disjoint_last r M S t _ J₀

lemma localRefinerPiece_subset_reserve {r M : ℕ} (hM : 0 < M) (S : Finset α)
    (t : Finset ι → Finset α) {H J₀ : Finset (Finset ι)} {X Q : Finset ι}
    (hQ : Q ∈ H) (hQX : Q ⊆ X ∪ J₀.biUnion id) :
    localRefinerPiece r M S t Q 0 ⊆ X.map Function.Embedding.inl ∪ localRefinerReserve r M S t
        H J₀ := by
  intro a ha
  cases a with
  | inl i =>
    rcases mem_union.mp (hQX ((inl_mem_localRefinerPiece _ _ _ _ _ _ _).mp ha)) with hiX | hiA
    · exact mem_union_left _ (mem_map.mpr ⟨i, hiX, rfl⟩)
    · exact mem_union_right _ ((inl_mem_localRefinerReserve _ _ _ _ _ _ _).mpr hiA)
  | inr a =>
    obtain ⟨he, hQa, hj⟩ := (inr_mem_localRefinerPiece _ _ _ _ _ _ _ _ _).mp ha
    apply mem_union_right
    apply mem_union_left
    apply (inr_mem_localRefinerBase _ _ _ _).mpr
    refine ⟨?_, by simpa [hj] using hM⟩
    have haa : a.1 = (Q, a.1.2) := Prod.ext hQa rfl
    rw [haa, mem_localRefinerAuxiliary]
    exact ⟨hQ, he⟩

end ExistenceOfDesigns.Uniform
