/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformPartialClique
public import ExistenceOfSteinerSystems.UniformAbsorberBounds
public import ExistenceOfSteinerSystems.UniformRefinerAssembly

/-! # Embedding bounded rooted gadgets inside partial cliques -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma IsDivisible.of_map {r k : ℕ} {E : Finset (Finset α)} (f : α ↪ β)
    (h : IsDivisible r k (E.map (mapEmbedding f).toEmbedding)) : IsDivisible r k E := by
  intro s hs
  have hd := h (s.map f) (by simpa only [card_map] using hs)
  simpa only [card_map, subsetDegree_map] using hd

/-- The root is fixed pointwise, while every fresh edge lands in the partial clique. -/
theorem exists_embedding_into_partialClique (S T : Finset α) (N : ℕ)
    (hT : T.card = N) (hST : Disjoint S T) :
    ∃ g : S ⊕ Fin N ↪ α, (∀ a, g (Sum.inl a) = a.val) ∧
      ∀ (r : ℕ) (e : Finset (S ⊕ Fin N)), e.card = r →
        (∃ b, Sum.inr b ∈ e) → e.map g ∈ partialClique r S T := by
  classical
  let gT : Fin N ↪ α := (T.equivFinOfCardEq hT).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun x => x ∈ T))
  have hgT (b : Fin N) : gT b ∈ T := ((T.equivFinOfCardEq hT).symm b).property
  have hcross (a : S) (b : Fin N) : a.val ≠ gT b := by
    intro hab
    exact disjoint_left.mp hST (hab ▸ a.property) (hgT b)
  let g : S ⊕ Fin N ↪ α := ⟨Sum.elim Subtype.val gT, by
    intro a b hab
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext hab)
      | inr b => exact False.elim (hcross a b hab)
    | inr a => cases b with
      | inl b => exact False.elim (hcross b a hab.symm)
      | inr b => exact congrArg Sum.inr (gT.injective hab)⟩
  refine ⟨g, fun _ => rfl, ?_⟩
  intro r e her hef
  apply mem_sdiff.mpr
  refine ⟨mem_powersetCard.mpr ⟨?_, by simpa using her⟩, ?_⟩
  · intro v hv
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hv
    cases v with
    | inl a => exact mem_union_left _ a.property
    | inr b => exact mem_union_right _ (hgT b)
  · intro heS
    obtain ⟨b, hb⟩ := hef
    have hbS := (mem_powersetCard.mp heS).1 (mem_map.mpr ⟨Sum.inr b, hb, rfl⟩)
    exact disjoint_left.mp hST hbS (hgT b)

/-- Empty pieces can be discarded from a refiner. -/
lemma IsRefiner.erase_empty {r k : ℕ} {R X : Finset (Finset α)}
    {H : Finset (Finset (Finset α))} (h : IsRefiner r k R X H) :
    IsRefiner r k R X (H.erase ∅) := by
  refine ⟨h.disjoint, fun Q hQ => h.divisible Q (mem_of_mem_erase hQ),
    fun Q hQ => h.subset Q (mem_of_mem_erase hQ), ?_⟩
  intro L hLX hL
  obtain ⟨J, hJ, hd, hc⟩ := h.refine L hLX hL
  refine ⟨J.erase ∅, erase_subset_erase _ hJ,
    fun Q hQ T hT hQT => hd (mem_of_mem_erase hQ) (mem_of_mem_erase hT) hQT, ?_⟩
  rw [← hc]
  ext e
  simp only [mem_biUnion, mem_erase, id_eq]
  constructor
  · rintro ⟨Q, ⟨_, hQ⟩, heQ⟩
    exact ⟨Q, hQ, heQ⟩
  · rintro ⟨Q, hQ, heQ⟩
    exact ⟨Q, ⟨ne_empty_of_mem heQ, hQ⟩, heQ⟩

end SteinerSystems.Uniform
