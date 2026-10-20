/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledAlgebra
public import ExistenceOfDesigns.PrivateGadgets

/-! # Private clique complements for labeled edges -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Add the required fresh vertices to one root edge. -/
def complementBlock (r k : ℕ) (e : Finset α) : Finset (α ⊕ Fin (k-r)) :=
  e.map Function.Embedding.inl ∪ univ.map Function.Embedding.inr

lemma complementBlock_card {r k : ℕ} (hrk : r ≤ k) {e : Finset α}
    (he : e.card = r) : (complementBlock r k e).card = k := by
  have hd : Disjoint (e.map (Function.Embedding.inl : α ↪ α ⊕ Fin (k-r)))
      (univ.map Function.Embedding.inr) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨a, _, rfl⟩ := mem_map.mp hv
    obtain ⟨b, _, hb⟩ := mem_map.mp hw
    cases hb
  rw [complementBlock, card_union_of_disjoint hd]
  simp only [card_map, card_univ, Fintype.card_fin, he]
  omega

lemma complementBlock_root_mem {r k : ℕ} {e : Finset α} (he : e.card = r) :
    e.map Function.Embedding.inl ∈ (complementBlock r k e).powersetCard r :=
  mem_powersetCard.mpr ⟨subset_union_left, by simpa using he⟩

lemma complementBlock_fresh {r k : ℕ} {e : Finset α} (he : e.card = r) :
    ∀ q ∈ ((complementBlock r k e).powersetCard r).erase (e.map Function.Embedding.inl),
      ∃ v, Sum.inr v ∈ q := by
  intro q hq
  by_contra! hnone
  have hqr := (mem_powersetCard.mp (mem_erase.mp hq).2).2
  have hsub : q ⊆ e.map Function.Embedding.inl := by
    intro v hv
    cases v with
    | inl a =>
      have ht := (mem_powersetCard.mp (mem_erase.mp hq).2).1 hv
      rcases mem_union.mp ht with ht | ht
      · exact ht
      · obtain ⟨b, _, hb⟩ := mem_map.mp ht
        cases hb
    | inr b => exact (hnone b hv).elim
  exact (mem_erase.mp hq).1 (eq_of_subset_of_card_le hsub (by simpa [he, hqr]))

/-- Old vertices together with a private set of `k - r` vertices for each input label. -/
abbrev PrivateComplementVertex (r k : ℕ) (X : Finset ι) :=
  α ⊕ (Σ _i : X, Fin (k-r))

/-- The complement block of an input edge embedded with private auxiliary vertices. -/
def privateComplementBlock (r k : ℕ) (p : ι → Finset α) (X : Finset ι) (i : X) :
    Finset (PrivateComplementVertex (α := α) r k X) :=
  (complementBlock r k (p i.val)).map (privateEmbedding (fun _ : X => Fin (k-r)) i)

/-- The private complement block's edges other than the original input edge. -/
def privateComplementGraph (r k : ℕ) (p : ι → Finset α) (X : Finset ι) (i : X) :
    Finset (Finset (PrivateComplementVertex (α := α) r k X)) :=
  (((complementBlock r k (p i.val)).powersetCard r).erase
    ((p i.val).map Function.Embedding.inl)).map
      (mapEmbedding (privateEmbedding (fun _ : X => Fin (k-r)) i)).toEmbedding

lemma privateComplementGraph_eq (r k : ℕ) (p : ι → Finset α) (X : Finset ι) (i : X) :
    privateComplementGraph r k p X i =
      ((privateComplementBlock r k p X i).powersetCard r).erase
        ((p i.val).map Function.Embedding.inl) := by
  rw [privateComplementGraph, map_erase, ← powersetCard_map]
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  rw [show ((p i.val).map Function.Embedding.inl).map
      (privateEmbedding (fun _ : X => Fin (k-r)) i) =
      (p i.val).map Function.Embedding.inl from map_old_privateEmbedding _ i _]
  rfl

omit [DecidableEq ι] in
lemma privateComplementGraph_disjoint {r k : ℕ} {p : ι → Finset α} {X : Finset ι}
    (hp : ∀ i ∈ X, (p i).card = r) {i j : X} (hij : i ≠ j) :
    Disjoint (privateComplementGraph r k p X i) (privateComplementGraph r k p X j) :=
  private_graphs_disjoint (fun _ : X => Fin (k-r)) _
    (fun i => complementBlock_fresh (hp i.val i.property)) hij

omit [DecidableEq ι] in
lemma privateComplementGraph_fresh {r k : ℕ} {p : ι → Finset α} {X : Finset ι}
    (hp : ∀ i ∈ X, (p i).card = r) (i : X) :
    ∀ e ∈ privateComplementGraph r k p X i, ∃ v, Sum.inr v ∈ e := by
  intro e he
  unfold privateComplementGraph at he
  obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
  obtain ⟨v, hv⟩ := complementBlock_fresh (hp i.val i.property) e₀ he₀
  exact ⟨⟨i, v⟩, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩

end ExistenceOfDesigns.Uniform
