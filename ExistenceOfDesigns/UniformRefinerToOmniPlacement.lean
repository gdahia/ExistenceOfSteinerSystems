/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerToOmniTemplates
public import ExistenceOfDesigns.UniformRefinerToOmniAssembly
public import ExistenceOfDesigns.UniformPartialCliquePoolExistence

/-! # Placing finite labeled absorbers inside prescribed partial cliques -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma IsLabeledCliqueDecomposition.uniform_edges {r k : ℕ} {p : ι → Finset α}
    {E : Finset ι} {H : Finset (Finset ι)}
    (h : IsLabeledCliqueDecomposition r k p E H) : ∀ i ∈ E, (p i).card = r := by
  intro i hi
  rw [← h.cover] at hi
  obtain ⟨Q, hQ, hiQ⟩ := mem_biUnion.mp hi
  obtain ⟨t, ht⟩ := h.cliques Q hQ
  exact ht.uniform i hiQ

omit [DecidableEq α] in
lemma exists_root_fresh_embedding (R S : Finset α) (hRS : Disjoint R S)
    (N : ℕ) (hN : N ≤ S.card) :
    ∃ f : R ⊕ Fin N ↪ α,
      (∀ a : R, f (Sum.inl a) = a.val) ∧ (∀ j, f (Sum.inr j) ∈ S) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card S by simpa using hN)
  let f : R ⊕ Fin N ↪ α :=
    ⟨Sum.elim Subtype.val (fun j => (g j).val), by
      intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext hab)
        | inr b =>
          change a.val = (g b).val at hab
          exact (disjoint_left.mp hRS a.property (hab.symm ▸ (g b).property)).elim
      | inr a =>
        cases b with
        | inl b =>
          change (g a).val = b.val at hab
          exact (disjoint_left.mp hRS b.property (hab ▸ (g a).property)).elim
        | inr b => exact congrArg Sum.inr (g.injective (Subtype.ext hab))⟩
  exact ⟨f, fun _ => rfl, fun j => (g j).property⟩

/-- A local absorber after its fresh vertices have been embedded. -/
structure PlacedPieceAbsorber (r k : ℕ) (p : ι → Finset α) (Q : Finset ι)
    (S : Finset α) (m : ℕ) where
  /-- The vertex set represented by each label. -/
  support : (Q ⊕ Fin m) → Finset α
  /-- The reserve labels used by the construction. -/
  reserve : Finset (Q ⊕ Fin m)
  roots : ∀ i : Q, support (Sum.inl i) = p i.val
  new_labels : ∀ a ∈ reserve, ∃ j, a = Sum.inr j
  partial_mem : ∀ a ∈ reserve, support a ∈ partialClique r (pieceVertex p Q) S
  off : ∃ H, IsLabeledCliqueDecomposition r k support reserve H
  on : ∃ H, IsLabeledCliqueDecomposition r k support
    (reserve ∪ univ.map Function.Embedding.inl) H

lemma IsRootedLabeledAbsorber.place {r k N m : ℕ} (p : ι → Finset α) (Q : Finset ι)
    (S : Finset α) (hS : Disjoint (pieceVertex p Q) S) (hN : N ≤ S.card)
    {q : (Q ⊕ Fin m) → Finset (pieceVertex p Q ⊕ Fin N)} {A : Finset (Q ⊕ Fin m)}
    (h : IsRootedLabeledAbsorber r k (pieceSupport p Q) univ N m q A) :
    Nonempty (PlacedPieceAbsorber r k p Q S m) := by
  classical
  obtain ⟨f, hold, hfresh⟩ := exists_root_fresh_embedding (pieceVertex p Q) S hS N hN
  have hroot (i : Q) : (q (Sum.inl i)).map f = p i.val := by
    rw [h.roots, map_map]
    have heq : Function.Embedding.inl.trans f =
        Function.Embedding.subtype (· ∈ pieceVertex p Q) := by
      ext a
      exact hold a
    rw [heq, pieceSupport_map]
  obtain ⟨HO, hHO⟩ := h.off
  obtain ⟨HI, hHI⟩ := h.on
  refine ⟨⟨fun a => (q a).map f, A, hroot, h.new_labels, ?_,
    ⟨HO, hHO.map_vertices f⟩, ⟨HI, hHI.map_vertices f⟩⟩⟩
  intro a ha
  apply mem_sdiff.mpr
  refine ⟨mem_powersetCard.mpr ⟨?_, by simpa using hHO.uniform_edges a ha⟩, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    cases u with
    | inl u => rw [hold]; exact mem_union_left _ u.property
    | inr j => exact mem_union_right _ (hfresh j)
  · intro hpure
    obtain ⟨j, hj⟩ := h.fresh a ha
    have hin := (mem_powersetCard.mp hpure).1 (mem_map.mpr ⟨Sum.inr j, hj, rfl⟩)
    exact disjoint_left.mp hS hin (hfresh j)

end ExistenceOfDesigns.Uniform
