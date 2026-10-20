/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerCertificate
public import ExistenceOfDesigns.UniformRefinerFlatIteration
public import ExistenceOfDesigns.UniformRefinerMultiplicityIteration

/-! # Closing an iterated refiner while preserving a prescribed pool -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype α] [Fintype ι] in
lemma RefinedRefinerCertificate.enlarge {r k C C' M M' m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S P : Finset α} {D D' : ℝ}
    {p' : ι ⊕ Fin m → Finset α} {R : Finset (ι ⊕ Fin m)}
    {H : Finset (Finset (ι ⊕ Fin m))}
    (h : RefinedRefinerCertificate r k C M p X S P D m p' R H)
    (hC : C ≤ C') (hM : M ≤ M') (hD : D ≤ D') :
    RefinedRefinerCertificate r k C' M' p X S P D' m p' R H :=
  { h with
    piece_card := fun Q hQ => (h.piece_card Q hQ).trans hC
    participation := fun e => (h.participation e).trans hC
    multiplicity := h.multiplicity.mono_bound hM
    reserve_degree := fun s hs => (h.reserve_degree s hs).trans hD
    family_degree := fun s hs => (h.family_degree s hs).trans hD }

omit [Fintype α] [Fintype ι] in
/-- After one step into the prescribed pool, the rest of the iteration stays
inside that pool. Its bounded remainder can be closed without old labels. -/
theorem WeakRefinementCertificate.finish_with_tail {r k C μ B M N m : ℕ}
    {p : ι → Finset α} {X : Finset ι} {S P Z : Finset α} {a b : ℝ}
    {p₁ : ι ⊕ Fin m → Finset α} {R Y : Finset (ι ⊕ Fin m)}
    {H : Finset (Finset (ι ⊕ Fin m))}
    (hr : 0 < r) (hPS : P ⊆ S)
    (h : WeakRefinementCertificate r k C μ p X S P a m p₁ R Y H Z)
    (hμ : HasSupportMultiplicity p X μ) (hM : HasSupportMultiplicity p₁ R M)
    (t : BoundedRefinement r k C B p₁ Y Z b)
    (hN : HasSupportMultiplicity t.support t.reserve N) :
    ∃ m', ∃ p' : ι ⊕ Fin m' → Finset α, ∃ R' H',
      RefinedRefinerCertificate r k (terminalRefinerConstant C B) (μ + (M + N))
        p X S P (a + b + (2 ^ B : ℕ)) m' p' R' H' := by
  have hs : ∀ e ∈ X.map Function.Embedding.inl ∪ R, p₁ e ∈ S.powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨h.ambient e he, h.uniform e he⟩
  have hZS := h.remainder_pool.trans hPS
  let t' := t.prepend p₁ R Y H h.roots h.new_labels h.refiner h.participation hs hZS
    h.reserve_degree h.family_degree
  have hflat := t.prepend_flat p₁ R Y H h.roots h.new_labels h.refiner h.participation
    hs hZS h.reserve_degree h.family_degree P h.remainder_pool hr h.fresh
  have hnew := t.prepend_remainder_new p₁ R Y H h.roots h.new_labels h.refiner
    h.participation hs hZS h.reserve_degree h.family_degree h.remainder_new
  have hmult := t.prepend_multiplicity p₁ R Y H h.roots h.new_labels h.refiner
    h.participation hs hZS h.reserve_degree h.family_degree hM hN
  exact ⟨t'.m, t'.support, t'.reserve, _,
    t'.finish_certificate hμ hmult hflat hnew⟩

end ExistenceOfDesigns.Uniform
