/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformFiniteLabeledTransport
public import ExistenceOfDesigns.UniformFiniteLabeledAbsorber

/-! # Uniform bounds for finite labeled absorbers -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
universe u v

/-- Finitely many support maps and label subsets admit common absorber bounds. -/
theorem exists_finite_labeled_absorber_bound_fin (r k C : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    ∃ B : ℕ, ∀ n ≤ C, ∀ l ≤ C, ∀ p : Fin l → Finset (Fin n), ∀ X : Finset (Fin l),
      (∀ i ∈ X, (p i).card = r) → IsLabeledDivisible r k p X →
      ∃ N ≤ B, ∃ m ≤ B, ∃ p' : (Fin l ⊕ Fin m) → Finset (Fin n ⊕ Fin N), ∃ A,
        IsRootedLabeledAbsorber r k p X N m p' A := by
  classical
  let T := Σ n : Fin (C+1), Σ l : Fin (C+1),
    {z : (Fin l.val → Finset (Fin n.val)) × Finset (Fin l.val) //
      (∀ i ∈ z.2, (z.1 i).card = r) ∧ IsLabeledDivisible r k z.1 z.2}
  have hT : ∀ z : T, ∃ N m : ℕ,
      ∃ p' : (Fin z.2.1.val ⊕ Fin m) → Finset (Fin z.1.val ⊕ Fin N), ∃ A,
        IsRootedLabeledAbsorber r k z.2.2.val.1 z.2.2.val.2 N m p' A := by
    intro z
    exact exists_finite_labeled_absorber r k hr hrk _ _ z.2.2.property.1 z.2.2.property.2
  choose n m p' A hA using hT
  obtain ⟨B, hB⟩ := Finite.exists_le (fun z : T => n z + m z)
  refine ⟨B, ?_⟩
  intro n₀ hn l₀ hl p X hp hdiv
  let z : T := ⟨⟨n₀, by omega⟩, ⟨l₀, by omega⟩, ⟨(p, X), hp, hdiv⟩⟩
  refine ⟨n z, ?_, m z, ?_, p' z, A z, hA z⟩ <;> have := hB z <;> omega

/-- Both fresh vertices and fresh labels have a bound determined by the sizes
of the original vertex and label types. -/
theorem exists_bounded_finite_labeled_absorber (r k C : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    ∃ B : ℕ, ∀ (α : Type u) (ι : Type v) [Fintype α] [Fintype ι]
      [DecidableEq α] [DecidableEq ι],
      Fintype.card α ≤ C → Fintype.card ι ≤ C →
      ∀ p : ι → Finset α, ∀ X : Finset ι,
      (∀ i ∈ X, (p i).card = r) → IsLabeledDivisible r k p X →
      ∃ N ≤ B, ∃ m ≤ B, ∃ p' : (ι ⊕ Fin m) → Finset (α ⊕ Fin N), ∃ A,
        IsRootedLabeledAbsorber r k p X N m p' A := by
  classical
  obtain ⟨B, hB⟩ := exists_finite_labeled_absorber_bound_fin r k C hr hrk
  refine ⟨B, ?_⟩
  intro α ι _ _ _ _ hα hι p X hp hdiv
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q : Fin (Fintype.card ι) → Finset (Fin (Fintype.card α)) :=
    fun i => (p (f.symm i)).map e.toEmbedding
  let Y := X.map f.toEmbedding
  have hq : ∀ i, q (f i) = (p i).map e.toEmbedding := by simp [q]
  have hY : ∀ i ∈ Y, (q i).card = r := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    change (q (f j)).card = r
    rw [hq, card_map]
    exact hp j hj
  have hYdiv : IsLabeledDivisible r k q Y :=
    (labeledDivisible_map_iff r k (fun i => (p i).map e.toEmbedding) q f.toEmbedding hq X).mpr
      (hdiv.map_vertices e.toEmbedding)
  obtain ⟨N, hN, m, hm, q', A, hA⟩ :=
    hB (Fintype.card α) hα (Fintype.card ι) hι q Y hY hYdiv
  have hqback : ∀ i, p (f.symm i) = (q i).map e.symm.toEmbedding := by
    intro i
    simp [q, map_map]
  obtain ⟨p', A', hA'⟩ := hA.map_equivs e.symm f.symm p hqback
  have hYback : Y.map f.symm.toEmbedding = X := by simp [Y, map_map]
  rw [hYback] at hA'
  exact ⟨N, hN, m, hm, p', A', hA'⟩

end ExistenceOfDesigns.Uniform
