/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Labels
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Remainder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma

/-!
# The divisible reserve for a local star

Take a multiple of both design divisors of every internal pair. A disjoint
family of last-copy cliques supplies all reserve star edges and gives a
divisible baseline independent of the later choice of input subset.

## Main definitions

* `localStarBase`: the first `M` labeled copies of the prescribed internal edges.
* `localStarReserve`: the base internal edges together with the final copies of the selected
  pieces.

## Main statements

* `localStarReserve_disjoint_input`: the reserve avoids the input labels.
* `localStarPiece_subset_reserve`: every local piece lies in the input and the reserve.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {β : Type} [DecidableEq β]

/-- Embed the first `M` copies of internal edges into the local star labels. -/
@[expose] def localStarBaseEmbedding (M : ℕ) :
    (Finset β × Fin M) ↪ LocalStarLabel β M where
  toFun e := Sum.inr (e.1, e.2.castSucc)
  inj' := by
    rintro ⟨e, i⟩ ⟨f, j⟩ h
    have h' : e = f ∧ i = j := by simpa using h
    exact Prod.ext h'.1 h'.2

/-- The first `M` labeled copies of the prescribed internal edges. -/
@[expose] def localStarBase (M : ℕ) (G : Finset (Finset β)) : Finset (LocalStarLabel β M) :=
  (G ×ˢ (univ : Finset (Fin M))).map (localStarBaseEmbedding M)

omit [DecidableEq β] in
@[simp] lemma not_inl_mem_localStarBase (M : ℕ) (G : Finset (Finset β)) (v : β) :
    Sum.inl v ∉ localStarBase M G := by
  simp [localStarBase, localStarBaseEmbedding]

omit [DecidableEq β] in
@[simp] lemma inr_mem_localStarBase {M : ℕ} (G : Finset (Finset β)) (e : Finset β)
    (j : Fin (M + 1)) :
    Sum.inr (e, j) ∈ localStarBase M G ↔ e ∈ G ∧ j.val < M := by
  constructor
  · intro h
    obtain ⟨⟨f, i⟩, hfi, heq⟩ := mem_map.mp h
    have heq' : f = e ∧ i.castSucc = j := by simpa [localStarBaseEmbedding] using heq
    refine ⟨heq'.1 ▸ (mem_product.mp hfi).1, ?_⟩
    rw [← heq'.2]
    exact i.isLt
  · rintro ⟨he, hj⟩
    refine mem_map.mpr ⟨(e, ⟨j.val, hj⟩), mem_product.mpr ⟨he, mem_univ _⟩, ?_⟩
    change Sum.inr (e, (⟨j.val, hj⟩ : Fin M).castSucc) = Sum.inr (e, j)
    congr 2

omit [DecidableEq β] in
private lemma localStarBase_card (M : ℕ) (G : Finset (Finset β)) :
    (localStarBase M G).card = G.card * M := by
  simp [localStarBase]

private lemma localStarBase_center_degree (M : ℕ) (G : Finset (Finset β)) :
    labeledPairDegree (localStarSupport M) (localStarBase M G) none = 0 := by
  rw [localStarBase, labeledPairDegree_map]
  simp [localStarBaseEmbedding, localStarSupport]

private lemma localStarBase_leaf_degree (M : ℕ) (G : Finset (Finset β)) (v : β) :
    labeledPairDegree (localStarSupport M) (localStarBase M G) (some v) =
      degree G v * M := by
  rw [localStarBase, labeledPairDegree_map]
  have hfilter : (G ×ˢ (univ : Finset (Fin M))).filter
      (fun i => some v ∈ localStarSupport M (localStarBaseEmbedding M i)) =
      G.filter (v ∈ ·) ×ˢ (univ : Finset (Fin M)) := by
    ext i
    simp [localStarSupport, localStarBaseEmbedding]
  rw [hfilter, card_product, card_univ, Fintype.card_fin]
  rfl

private lemma localStarBase_divisible {k M : ℕ} (hMcard : k.choose 2 ∣ M)
    (hMdegree : k - 1 ∣ M) (G : Finset (Finset β)) :
    IsLabeledPairDivisible k (localStarSupport M) (localStarBase M G) := by
  constructor
  · rw [localStarBase_card]
    exact dvd_mul_of_dvd_right hMcard _
  · intro v
    cases v with
    | none => simp [localStarBase_center_degree]
    | some v =>
      rw [localStarBase_leaf_degree]
      exact dvd_mul_of_dvd_right hMdegree _

lemma localStarPiece_injective {M : ℕ} (j : Fin (M + 1)) :
    Function.Injective (fun T : Finset β => localStarPiece M T j) := by
  intro T U h
  ext v
  have := congrArg (fun E => Sum.inl v ∈ E) h
  simpa using this

lemma inl_mem_localStarPiece_union {M : ℕ} (J : Finset (Finset β))
    (j : Fin (M + 1)) (v : β) :
    Sum.inl v ∈ J.biUnion (fun T => localStarPiece M T j) ↔ v ∈ J.biUnion id := by
  simp only [mem_biUnion, inl_mem_localStarPiece, id_eq]

private lemma localStarPiece_union_divisible {k M : ℕ} (hk : 2 ≤ k)
    {J : Finset (Finset β)} (hJ : IsMatching J) (hJsize : IsUniform J (k - 1))
    (j : Fin (M + 1)) :
    IsLabeledPairDivisible k (localStarSupport M) (J.biUnion (fun T => localStarPiece M T j)) := by
  have hdiv : ∀ Q ∈ J.image (fun T => localStarPiece M T j),
      IsLabeledPairDivisible k (localStarSupport M) Q := by
    intro Q hQ
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
    exact localStarPiece_divisible hk (hJsize T hT) j
  have hdis : (↑(J.image (fun T => localStarPiece M T j)) :
      Set (Finset (LocalStarLabel β M))).PairwiseDisjoint id := by
    intro Q hQ P hP hQP
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hQ
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hP
    exact localStarPiece_disjoint
      (hJ T hT U hU (fun h => hQP (congrArg (fun T => localStarPiece M T j) h))) j j
  have h := IsLabeledPairDivisible.biUnion hdiv hdis
  simpa only [image_biUnion, Function.comp_def, id_eq] using h

private lemma localStarBase_disjoint_last_pieces (M : ℕ) (G J : Finset (Finset β)) :
    Disjoint (localStarBase M G) (J.biUnion (fun T => localStarPiece M T (Fin.last M))) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨T, _, hxT⟩ := mem_biUnion.mp hy
  cases x with
  | inl v => exact not_inl_mem_localStarBase M G v hx
  | inr e =>
    have hbase := (inr_mem_localStarBase G e.1 e.2).mp hx
    have hlast := (inr_mem_localStarPiece T (Fin.last M) e.2 e.1).mp hxT
    rw [hlast.2] at hbase
    exact Nat.lt_irrefl _ hbase.2

/-- The base internal edges together with the final copies of the selected pieces. -/
@[expose] def localStarReserve (M : ℕ) (H J₀ : Finset (Finset β)) :
    Finset (LocalStarLabel β M) :=
  localStarBase M (H.biUnion (powersetCard 2)) ∪
    J₀.biUnion (fun T => localStarPiece M T (Fin.last M))

lemma localStarReserve_divisible {k M : ℕ} (hk : 2 ≤ k)
    (hMcard : k.choose 2 ∣ M) (hMdegree : k - 1 ∣ M)
    (H : Finset (Finset β)) {J₀ : Finset (Finset β)}
    (hJ₀ : IsMatching J₀) (hJ₀size : IsUniform J₀ (k - 1)) :
    IsLabeledPairDivisible k (localStarSupport M) (localStarReserve M H J₀) :=
  (localStarBase_divisible hMcard hMdegree _).union
    (localStarPiece_union_divisible hk hJ₀ hJ₀size (Fin.last M))
    (localStarBase_disjoint_last_pieces M _ _)

lemma inl_mem_localStarReserve (M : ℕ) (H J₀ : Finset (Finset β)) (v : β) :
    Sum.inl v ∈ localStarReserve M H J₀ ↔ v ∈ J₀.biUnion id := by
  simp only [localStarReserve, mem_union, not_inl_mem_localStarBase, false_or,
    inl_mem_localStarPiece_union]

lemma localStarReserve_disjoint_input {M : ℕ} (H : Finset (Finset β)) {J₀ : Finset (Finset β)}
    {X : Finset β} (hX : Disjoint (J₀.biUnion id) X) :
    Disjoint (localStarReserve M H J₀) (X.map Function.Embedding.inl) := by
  apply disjoint_left.mpr
  intro x hx hXx
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hXx
  exact disjoint_left.mp hX ((inl_mem_localStarReserve M H J₀ v).mp hx) hv

lemma localStarPiece_subset_reserve {M : ℕ} (hM : 0 < M) {H J₀ : Finset (Finset β)}
    {X T : Finset β} (hT : T ∈ H) (hTX : T ⊆ X ∪ J₀.biUnion id) :
    localStarPiece M T 0 ⊆ X.map Function.Embedding.inl ∪ localStarReserve M H J₀ := by
  intro x hx
  cases x with
  | inl v =>
    rcases mem_union.mp (hTX ((inl_mem_localStarPiece (M := M) T 0 v).mp hx)) with hvX | hvR
    · exact mem_union_left _ (mem_map.mpr ⟨v, hvX, rfl⟩)
    · exact mem_union_right _ ((inl_mem_localStarReserve M H J₀ v).mpr hvR)
  | inr e =>
    have he := (inr_mem_localStarPiece T 0 e.2 e.1).mp hx
    apply mem_union_right
    apply mem_union_left
    apply (inr_mem_localStarBase _ e.1 e.2).mpr
    exact ⟨mem_biUnion.mpr ⟨T, hT, he.1⟩, by simpa [he.2] using hM⟩

end ExistenceOfSteinerSystems
