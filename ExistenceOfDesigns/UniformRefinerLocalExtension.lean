/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalMap
public import ExistenceOfDesigns.UniformRefinerLocalBounds
public import ExistenceOfDesigns.RefinerParticipationAssembly

/-! # Normalizing the labels of a cone extension -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Finite extension labels together with indexed auxiliary edges of local refinement pieces. -/
abbrev LocalExtensionAux (α ι : Type*) (m M : ℕ) :=
  Fin m ⊕ ((Finset (ι ⊕ Fin m) × Finset α) × Fin (M + 1))

noncomputable instance localExtensionAuxDecidableEq (m M : ℕ) :
    DecidableEq (LocalExtensionAux α ι m M) := Classical.decEq _

/-- Reassociate the local refiner labels as original labels plus auxiliary extension labels. -/
def localExtensionEmbedding (α ι : Type*) (m M : ℕ) :
    LocalRefinerLabel α (ι ⊕ Fin m) M ↪ (ι ⊕ LocalExtensionAux α ι m M) :=
  (Equiv.sumAssoc _ _ _).toEmbedding

/-- The support map on original labels and local auxiliary extension labels. -/
def localExtensionSupport (S : Finset α) (p : ι → Finset α)
    {m : ℕ} (q : ι ⊕ Fin m → Finset α) (M : ℕ) :
    ι ⊕ LocalExtensionAux α ι m M → Finset α
  | Sum.inl i => p i
  | Sum.inr (Sum.inl j) => S ∪ q (Sum.inr j)
  | Sum.inr (Sum.inr a) => a.1.2

omit [DecidableEq α] [DecidableEq ι] in
lemma localExtensionEmbedding_input (X : Finset ι) (m M : ℕ) :
    ((X.map (Function.Embedding.inl : ι ↪ ι ⊕ Fin m)).map Function.Embedding.inl).map
      (localExtensionEmbedding α ι m M) = X.map Function.Embedding.inl := by
  rw [map_map, map_map]
  rfl

lemma localExtensionReserve_new {r m M : ℕ} (S : Finset α)
    (t : Finset (ι ⊕ Fin m) → Finset α)
    (H J₀ : Finset (Finset (ι ⊕ Fin m))) (A : Finset (ι ⊕ Fin m))
    (hcover : J₀.biUnion id = A) (hnew : ∀ a ∈ A, ∃ j, a = Sum.inr j) :
    ∀ a ∈ (localRefinerReserve r M S t H J₀).map (localExtensionEmbedding α ι m M),
      ∃ j, a = Sum.inr j := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  cases b with
  | inr b => exact ⟨Sum.inr b, rfl⟩
  | inl b =>
    have hbA : b ∈ A := hcover ▸ (inl_mem_localRefinerReserve r M S t H J₀ b).mp hb
    obtain ⟨j, rfl⟩ := hnew b hbA
    exact ⟨Sum.inl j, rfl⟩

lemma localExtensionSupport_active {r m M : ℕ} (S : Finset α) (p : ι → Finset α)
    (q : ι ⊕ Fin m → Finset α) (X : Finset ι)
    (t : Finset (ι ⊕ Fin m) → Finset α)
    (H J₀ : Finset (Finset (ι ⊕ Fin m))) (A : Finset (ι ⊕ Fin m))
    (hroots : ∀ i, q (Sum.inl i) = p i \ S) (hSX : ∀ i ∈ X, S ⊆ p i)
    (hcover : J₀.biUnion id = A) (hnew : ∀ a ∈ A, ∃ j, a = Sum.inr j) :
    ∀ a ∈ (X.map (Function.Embedding.inl : ι ↪ ι ⊕ Fin m)).map Function.Embedding.inl ∪
      localRefinerReserve r M S t H J₀,
      localExtensionSupport S p q M (localExtensionEmbedding α ι m M a) =
        localRefinerSupport S q M a := by
  intro a ha
  cases a with
  | inr a => rfl
  | inl a =>
    cases a with
    | inr j => rfl
    | inl i =>
      have hiX : i ∈ X := by
        rcases mem_union.mp ha with hiX | hiR
        · simpa using hiX
        · have hiA : Sum.inl i ∈ A :=
            hcover ▸ (inl_mem_localRefinerReserve r M S t H J₀ (Sum.inl i)).mp hiR
          obtain ⟨j, hj⟩ := hnew _ hiA
          cases hj
      change p i = S ∪ q (Sum.inl i)
      rw [hroots, union_sdiff_of_subset (hSX i hiX)]

lemma localRefiner_normalize_extension {r k m M : ℕ} (S : Finset α)
    (p : ι → Finset α) (q : ι ⊕ Fin m → Finset α) (X : Finset ι)
    (t : Finset (ι ⊕ Fin m) → Finset α)
    (H J₀ : Finset (Finset (ι ⊕ Fin m))) (A : Finset (ι ⊕ Fin m))
    (hroots : ∀ i, q (Sum.inl i) = p i \ S) (hSX : ∀ i ∈ X, S ⊆ p i)
    (hcover : J₀.biUnion id = A) (hnew : ∀ a ∈ A, ∃ j, a = Sum.inr j)
    (h : IsLocalRefiner r k S (localRefinerSupport S q M)
      (localRefinerReserve r M S t H J₀)
      ((X.map (Function.Embedding.inl : ι ↪ ι ⊕ Fin m)).map Function.Embedding.inl)
      (localRefinerRemainder r M S q t H J₀) (localRefinerFamily r M S t H)) :
    IsLocalRefiner r k S (localExtensionSupport S p q M)
      ((localRefinerReserve r M S t H J₀).map (localExtensionEmbedding α ι m M))
      (X.map Function.Embedding.inl)
      ((localRefinerRemainder r M S q t H J₀).map (localExtensionEmbedding α ι m M))
      ((localRefinerFamily r M S t H).map
        (mapEmbedding (localExtensionEmbedding α ι m M)).toEmbedding) := by
  have hm := h.map_labels_on (localExtensionSupport S p q M) (localExtensionEmbedding α ι m M)
    (localExtensionSupport_active S p q X t H J₀ A hroots hSX hcover hnew)
  simpa only [localExtensionEmbedding_input] using hm

end ExistenceOfDesigns.Uniform
