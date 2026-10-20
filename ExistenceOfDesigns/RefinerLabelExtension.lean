/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.RefinerParticipationAssembly
public import ExistenceOfDesigns.FiniteExtension
public import ExistenceOfDesigns.RefinerLabelMap

/-!
# Normalizing finite label extensions

Fresh finite label types can be appended to the auxiliary labels while fixing
every original edge label. The structural and participation certificates
transport together.
-/

@[expose] public section

namespace ExistenceOfDesigns

open Finset

/-- Flatten two successive finite label extensions into a single finite extension. -/
noncomputable def normalizeLabelExtension (α : Type*) (m : ℕ) (γ : Type*)
    [Fintype γ] : (α ⊕ Fin m) ⊕ γ ≃ α ⊕ Fin (m + Fintype.card γ) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin γ)).trans
    (flattenExtension α m (Fintype.card γ))

@[simp] lemma normalizeLabelExtension_old (α : Type*) (m : ℕ) (γ : Type*)
    [Fintype γ] (a : α) :
    normalizeLabelExtension α m γ (Sum.inl (Sum.inl a)) = Sum.inl a := rfl

@[simp] lemma normalizeLabelExtension_aux (α : Type*) (m : ℕ) (γ : Type*)
    [Fintype γ] (a : Fin m) :
    normalizeLabelExtension α m γ (Sum.inl (Sum.inr a)) =
      Sum.inr (Fin.castAdd (Fintype.card γ) a) := rfl

lemma normalizeLabelExtension_map_old (α : Type*) (m : ℕ) (γ : Type*)
    [Fintype γ] (X : Finset α) :
    ((X.map Function.Embedding.inl).map Function.Embedding.inl).map
      (normalizeLabelExtension α m γ).toEmbedding = X.map Function.Embedding.inl := by
  rw [map_map, map_map]
  rfl

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Fintype γ] {m k C : ℕ}

/-- Normalize a stage's label extension and both of its certificates at once. -/
theorem normalizeLabelExtension_refiner
    (p : (α ⊕ Fin m) ⊕ γ → Finset β)
    (R X Y : Finset ((α ⊕ Fin m) ⊕ γ))
    (H : Finset (Finset ((α ⊕ Fin m) ⊕ γ)))
    (hr : IsLabeledPairRefinerWithRemainder k p R X Y H)
    (hc : HasRefinementParticipation C R X Y H) :
    let e := normalizeLabelExtension α m γ
    IsLabeledPairRefinerWithRemainder k (p ∘ e.symm)
      (R.map e.toEmbedding) (X.map e.toEmbedding) (Y.map e.toEmbedding)
      (H.map (mapEmbedding e.toEmbedding).toEmbedding) ∧
    HasRefinementParticipation C
      (R.map e.toEmbedding) (X.map e.toEmbedding) (Y.map e.toEmbedding)
      (H.map (mapEmbedding e.toEmbedding).toEmbedding) := by
  dsimp only
  let e := normalizeLabelExtension α m γ
  exact ⟨hr.map_labels (p ∘ e.symm) e.toEmbedding (fun i => by simp),
    hc.map_labels e.toEmbedding⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
lemma normalizeLabelExtension_support_old
    (p : (α ⊕ Fin m) ⊕ γ → Finset β) (a : α) :
    p ((normalizeLabelExtension α m γ).symm (Sum.inl a)) =
      p (Sum.inl (Sum.inl a)) := by
  have h := (normalizeLabelExtension α m γ).symm_apply_apply (Sum.inl (Sum.inl a))
  exact congrArg p h

end ExistenceOfDesigns
