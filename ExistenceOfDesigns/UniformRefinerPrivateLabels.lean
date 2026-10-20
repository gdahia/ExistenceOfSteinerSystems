/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalMap

/-! # Sharing input labels while keeping local reserve labels private -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} {κ : τ → Type*}

/-- Each component retains the original labels and tags its auxiliary labels. -/
def privateRefinerLabelEmbedding (t : τ) : (ι ⊕ κ t) ↪ (ι ⊕ Sigma κ) where
  toFun := Sum.map id (fun a => ⟨t, a⟩)
  inj' := by
    intro a b hab
    cases a <;> cases b <;> simp_all

@[simp] lemma privateRefinerLabelEmbedding_inl (t : τ) (a : ι) :
    privateRefinerLabelEmbedding (κ := κ) t (Sum.inl a) = Sum.inl a := rfl

@[simp] lemma privateRefinerLabelEmbedding_inr (t : τ) (a : κ t) :
    privateRefinerLabelEmbedding (ι := ι) t (Sum.inr a) = Sum.inr ⟨t, a⟩ := rfl

variable [DecidableEq α] [DecidableEq ι] [DecidableEq τ] [∀ t, DecidableEq (κ t)]

/-- The global support map reads auxiliary supports in their own component. -/
def privateRefinerSupport (p : ι → Finset α) (q : ∀ t, ι ⊕ κ t → Finset α) :
    ι ⊕ Sigma κ → Finset α :=
  Sum.elim p (fun a => q a.1 (Sum.inr a.2))

omit [DecidableEq ι] [DecidableEq τ] [(t : τ) → DecidableEq (κ t)] in
lemma privateRefinerLabelEmbedding_input (t : τ) (X : Finset ι) :
    (X.map Function.Embedding.inl).map (privateRefinerLabelEmbedding (κ := κ) t) =
      X.map Function.Embedding.inl := by
  rw [map_map]
  rfl

omit [DecidableEq ι] [DecidableEq τ] [(t : τ) → DecidableEq (κ t)] in
lemma privateRefiner_reserve_disjoint_input (t : τ) (R : Finset (ι ⊕ κ t))
    (hnew : ∀ a ∈ R, ∃ b, a = Sum.inr b) (X : Finset ι) :
    Disjoint (R.map (privateRefinerLabelEmbedding t)) (X.map Function.Embedding.inl) := by
  apply disjoint_left.mpr
  intro a haR haX
  obtain ⟨a, ha, rfl⟩ := mem_map.mp haR
  obtain ⟨b, rfl⟩ := hnew a ha
  obtain ⟨c, hc, hcb⟩ := mem_map.mp haX
  cases hcb

lemma privateRefiner_components_disjoint (t u : τ) (htu : t ≠ u)
    (X Y : Finset ι) (R : Finset (ι ⊕ κ t)) (T : Finset (ι ⊕ κ u))
    (hXY : Disjoint X Y) (hR : ∀ a ∈ R, ∃ b, a = Sum.inr b)
    (hT : ∀ a ∈ T, ∃ b, a = Sum.inr b) :
    Disjoint (X.map Function.Embedding.inl ∪ R.map (privateRefinerLabelEmbedding t))
      (Y.map Function.Embedding.inl ∪ T.map (privateRefinerLabelEmbedding u)) := by
  apply disjoint_union_left.mpr
  constructor
  · apply disjoint_union_right.mpr
    exact ⟨by simpa only [disjoint_map] using hXY,
      (privateRefiner_reserve_disjoint_input u T hT X).symm⟩
  · apply disjoint_union_right.mpr
    refine ⟨privateRefiner_reserve_disjoint_input t R hR Y, ?_⟩
    apply disjoint_left.mpr
    intro a haR haT
    obtain ⟨b, hb, hba⟩ := mem_map.mp haR
    obtain ⟨c, hc, hca⟩ := mem_map.mp haT
    obtain ⟨b, rfl⟩ := hR b hb
    obtain ⟨c, rfl⟩ := hT c hc
    have heq : (⟨t, b⟩ : Sigma κ) = ⟨u, c⟩ := Sum.inr.inj (hba.trans hca.symm)
    exact htu (congrArg Sigma.fst heq)

lemma IsLocalRefiner.private_labels {r k : ℕ} {S : Finset α} (t : τ)
    (p : ι → Finset α) (q : ∀ t, ι ⊕ κ t → Finset α)
    (X : Finset ι) (R Y : Finset (ι ⊕ κ t)) (H : Finset (Finset (ι ⊕ κ t)))
    (h : IsLocalRefiner r k S (q t) R (X.map Function.Embedding.inl) Y H)
    (hroots : ∀ a ∈ X, q t (Sum.inl a) = p a)
    (hnew : ∀ a ∈ R, ∃ b, a = Sum.inr b) :
    IsLocalRefiner r k S (privateRefinerSupport p q)
      (R.map (privateRefinerLabelEmbedding t)) (X.map Function.Embedding.inl)
      (Y.map (privateRefinerLabelEmbedding t))
      (H.map (mapEmbedding (privateRefinerLabelEmbedding t)).toEmbedding) := by
  have hm := h.map_labels_on (privateRefinerSupport p q) (privateRefinerLabelEmbedding t)
    (by
      intro a ha
      rcases mem_union.mp ha with haX | haR
      · obtain ⟨b, hbX, hab⟩ := mem_map.mp haX
        subst a
        exact (hroots b hbX).symm
      · obtain ⟨a, rfl⟩ := hnew a haR
        rfl)
  simpa only [privateRefinerLabelEmbedding_input] using hm

end ExistenceOfDesigns.Uniform
