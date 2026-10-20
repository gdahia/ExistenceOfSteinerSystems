/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalPreparationTransport
public import ExistenceOfDesigns.UniformRefinerPreparedPhase

/-! # Private labels for prepared local components -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {r k i C K U C₀ D DL : ℕ} {V Y Z : Finset α}
  {p : ι → Finset α} {X : Finset ι}

omit [DecidableEq ι] in
lemma labeledLinkEdges_map_inl {β : Type}  (q : ι ⊕ β → Finset α)
    (hq : ∀ e, q (Sum.inl e) = p e) (S : Finset α) :
    labeledLinkEdges q (X.map Function.Embedding.inl) S =
      (labeledLinkEdges p X S).map Function.Embedding.inl := by
  unfold labeledLinkEdges
  rw [filter_map]
  congr 1
  apply filter_congr
  intro e he
  simp only [Function.comp_apply, Function.Embedding.inl_apply, hq]

/-- The common support reads each private label in its original component. -/
noncomputable def privatePreparedComponent
    (κ : ↥((V \ Z).powersetCard i) → Type) [∀ S, DecidableEq (κ S)]
    (F : ∀ S : ↥((V \ Z).powersetCard i),
      PreparedLocalRefiner α ι (κ S) r k i C K U C₀ DL S Y Z p (labeledLinkEdges p X S))
    (S : ↥((V \ Z).powersetCard i)) :
    PreparedLocalRefiner α ι (Sigma κ) r k i C K U C₀ DL S Y Z p (labeledLinkEdges p X S) :=
  (F S).mapAux (privateRefinerLabelEmbedding S)
    (privateRefinerSupport p (fun S => (F S).support)) (fun _ => rfl)
    (fun _ => rfl) (fun a => ⟨⟨S, a⟩, rfl⟩) (by
      intro a
      cases a with
      | inl a => exact ((F S).roots a).symm
      | inr a => rfl)

end ExistenceOfDesigns.Uniform
