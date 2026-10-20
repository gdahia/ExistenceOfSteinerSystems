/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledPrivate
public import ExistenceOfDesigns.UniformFiniteLabeledAlgebra
public import ExistenceOfDesigns.UniformRefinerLabelMap

/-! # Turning a divisible labeled system into a simple complement -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Extend the original support map by interpreting new edge labels as their own supports. -/
def extendedEdgeSupport (p : ι → Finset α) : (ι ⊕ Finset α) → Finset α :=
  Sum.elim p id

/-- One original edge label together with the specified complementary edge labels. -/
def complementPiece (i : ι) (G : Finset (Finset α)) : Finset (ι ⊕ Finset α) :=
  insert (Sum.inl i) (G.map Function.Embedding.inr)

lemma complementPiece_clique {r k : ℕ} (p : ι → Finset α) (i : ι)
    (t : Finset α) (ht : t.card = k) (hp : p i ∈ t.powersetCard r) :
    IsLabeledClique r k (extendedEdgeSupport p)
      (complementPiece i ((t.powersetCard r).erase (p i))) t := by
  refine ⟨ht, ?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · rfl
    · obtain ⟨e, he, rfl⟩ := mem_map.mp hb
      exact ((mem_erase.mp he).1 hab.symm).elim
    · obtain ⟨e, he, rfl⟩ := mem_map.mp ha
      exact ((mem_erase.mp he).1 hab).elim
    · obtain ⟨e, he, rfl⟩ := mem_map.mp ha
      obtain ⟨f, hf, rfl⟩ := mem_map.mp hb
      exact congrArg Sum.inr hab
  · unfold complementPiece
    rw [image_insert]
    have himage : (((t.powersetCard r).erase (p i)).map
        (Function.Embedding.inr : Finset α ↪ ι ⊕ Finset α)).image
          (extendedEdgeSupport p) = (t.powersetCard r).erase (p i) := by
      simp [map_eq_image, image_image, extendedEdgeSupport, Function.comp_def]
    rw [himage]
    exact insert_erase hp

lemma complementPiece_disjoint {i j : ι} (hij : i ≠ j)
    {G H : Finset (Finset α)} (hGH : Disjoint G H) :
    Disjoint (complementPiece i G) (complementPiece j H) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with hb | hb
  · exact hij (Sum.inl.inj hb)
  · obtain ⟨e, _, he⟩ := mem_map.mp hb
    cases he
  · obtain ⟨e, _, rfl⟩ := mem_map.mp ha
    cases hb
  · obtain ⟨e, he, rfl⟩ := mem_map.mp ha
    have hf : e ∈ H := by simpa using hb
    exact disjoint_left.mp hGH he hf

lemma complementPiece_biUnion (X : Finset ι)
    (G : X → Finset (Finset α)) :
    univ.biUnion (fun i : X => complementPiece i.val (G i)) =
      X.map Function.Embedding.inl ∪ (univ.biUnion G).map Function.Embedding.inr := by
  ext a
  cases a with
  | inl i => simp [complementPiece]
  | inr e => simp [complementPiece]

lemma privateComplement_decomposition {r k : ℕ} (hrk : r ≤ k)
    (p : ι → Finset α) (X : Finset ι) (hp : ∀ i ∈ X, (p i).card = r) :
    ∃ H, IsLabeledCliqueDecomposition r k
      (extendedEdgeSupport (fun i => (p i).map
        (Function.Embedding.inl : α ↪ PrivateComplementVertex (α := α) r k X)))
      (X.map Function.Embedding.inl ∪
        (univ.biUnion (privateComplementGraph r k p X)).map Function.Embedding.inr) H := by
  let G := privateComplementGraph r k p X
  let Q := fun i : X => complementPiece i.val (G i)
  have hc (i : X) : IsLabeledClique r k
      (extendedEdgeSupport (fun j => (p j).map
        (Function.Embedding.inl : α ↪ PrivateComplementVertex (α := α) r k X)))
      (Q i) (privateComplementBlock r k p X i) := by
    dsimp [Q, G]
    rw [privateComplementGraph_eq]
    apply complementPiece_clique
    · simpa only [privateComplementBlock, card_map] using complementBlock_card hrk (hp i.val
      i.property)
    · rw [privateComplementBlock, powersetCard_map]
      apply mem_map.mpr
      exact ⟨(p i.val).map Function.Embedding.inl,
        complementBlock_root_mem (hp i.val i.property), map_old_privateEmbedding _ i _⟩
  have hd : ((univ : Finset X) : Set X).PairwiseDisjoint Q := by
    intro i _ j _ hij
    exact complementPiece_disjoint (fun heq => hij (Subtype.ext heq))
      (privateComplementGraph_disjoint hp hij)
  have h := IsLabeledCliqueDecomposition.of_indexed univ _ Q _ (fun i _ => hc i) hd
  rw [show univ.biUnion Q = X.map Function.Embedding.inl ∪
      (univ.biUnion G).map Function.Embedding.inr from complementPiece_biUnion X G] at h
  exact ⟨_, h⟩

lemma privateComplement_divisible [Finite α] {r k : ℕ} (hrk : r ≤ k)
    (p : ι → Finset α) (X : Finset ι) (hp : ∀ i ∈ X, (p i).card = r)
    (hdiv : IsLabeledDivisible r k p X) :
    IsDivisible r k (univ.biUnion (privateComplementGraph r k p X)) := by
  classical
  let := Fintype.ofFinite α
  let G := univ.biUnion (privateComplementGraph r k p X)
  let p₀ := fun i => (p i).map
    (Function.Embedding.inl : α ↪ PrivateComplementVertex (α := α) r k X)
  let q := extendedEdgeSupport p₀
  have hX : IsLabeledDivisible r k q (X.map Function.Embedding.inl) :=
    (labeledDivisible_map_iff r k p₀ q Function.Embedding.inl (fun _ => rfl) X).mpr
      (hdiv.map_vertices Function.Embedding.inl)
  obtain ⟨H, hH⟩ := privateComplement_decomposition hrk p X hp
  have hG := hH.divisible.sdiff hX (subset_union_left :
    X.map Function.Embedding.inl ⊆ X.map Function.Embedding.inl ∪ G.map Function.Embedding.inr)
  have hdisj : Disjoint (G.map (Function.Embedding.inr :
      Finset (PrivateComplementVertex (α := α) r k X) ↪ _)) (X.map Function.Embedding.inl) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨e, _, rfl⟩ := mem_map.mp ha
    obtain ⟨i, _, hi⟩ := mem_map.mp hb
    cases hi
  rw [union_sdiff_left, sdiff_eq_left.mpr hdisj] at hG
  have hG' : IsLabeledDivisible r k id G :=
    (labeledDivisible_map_iff r k id q Function.Embedding.inr (fun _ => rfl) G).mp hG
  change IsDivisible r k G
  have hh := (labeledDivisible_iff_image id G (fun _ _ _ _ h => h)).mp hG'
  simpa only [image_id] using hh

end ExistenceOfDesigns.Uniform
