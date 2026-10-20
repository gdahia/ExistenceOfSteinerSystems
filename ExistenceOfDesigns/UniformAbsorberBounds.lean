/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformAbsorber
public import ExistenceOfDesigns.AbsorberEmbedding

/-!
# Uniform size bounds for finite uniform-hypergraph absorbers

A finite collection of possible roots admits a common bound on the number of
additional vertices. The conclusions only require the finite absorber interface.
-/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset

/-- Finitely many root graphs permit a common finite bound on absorber size. -/
theorem HasFiniteAbsorbers.exists_uniform_size {r k : ℕ} (h : HasFiniteAbsorbers r k)
    (s : ℕ) : ∃ N : ℕ, ∀ L : Finset (Finset (Fin s)),
      L ⊆ univ.powersetCard r → IsDivisible r k L →
        ∃ A : Finset (Finset (Fin s ⊕ Fin N)), IsRootedAbsorber r k L A := by
  classical
  let T := {L : Finset (Finset (Fin s)) //
    L ⊆ univ.powersetCard r ∧ IsDivisible r k L}
  have hT : ∀ L : T, ∃ N : ℕ, ∃ A : Finset (Finset (Fin s ⊕ Fin N)),
      IsRootedAbsorber r k L.val A := by
    intro L
    exact h s L.val L.property.1 L.property.2
  choose n A hA using hT
  obtain ⟨N, hN⟩ := Finite.exists_le n
  refine ⟨N, fun L hL hdiv => ?_⟩
  let Q : T := ⟨L, hL, hdiv⟩
  let f : Fin (n Q) ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (hN Q)⟩,
    fun i j hij => Fin.ext (congrArg (fun x : Fin N => x.val) hij)⟩
  exact ⟨_, (hA Q).map_fresh f⟩

/-- A single bound works for all root-set sizes up to a fixed constant. -/
theorem HasFiniteAbsorbers.exists_uniform_size_le {r k : ℕ} (h : HasFiniteAbsorbers r k)
    (s : ℕ) : ∃ N : ℕ, ∀ m ≤ s, ∀ L : Finset (Finset (Fin m)),
      L ⊆ univ.powersetCard r → IsDivisible r k L →
        ∃ A : Finset (Finset (Fin m ⊕ Fin N)), IsRootedAbsorber r k L A := by
  classical
  have hs := fun m : Fin (s + 1) => h.exists_uniform_size m.val
  choose n hn using hs
  obtain ⟨N, hN⟩ := Finite.exists_le n
  refine ⟨N, fun m hm L hL hdiv => ?_⟩
  let j : Fin (s + 1) := ⟨m, by omega⟩
  obtain ⟨A, hA⟩ := hn j L hL hdiv
  let f : Fin (n j) ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (hN j)⟩,
    fun i j hij => Fin.ext (congrArg (fun x : Fin N => x.val) hij)⟩
  exact ⟨_, hA.map_fresh f⟩

/-- Uniformly bounded absorbers are available on any finite type of roots. -/
theorem HasFiniteAbsorbers.exists_bounded_rooted {r k : ℕ} (h : HasFiniteAbsorbers r k)
    (s : ℕ) : ∃ N : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α],
      Fintype.card α ≤ s → ∀ L : Finset (Finset α),
      Pseudorandom.IsUniform L r → IsDivisible r k L →
        ∃ A : Finset (Finset (α ⊕ Fin N)), IsRootedAbsorber r k L A := by
  classical
  obtain ⟨N, hN⟩ := h.exists_uniform_size_le s
  refine ⟨N, fun α _ _ hs L hL hdiv => ?_⟩
  let f : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let L' := L.map (mapEmbedding f.toEmbedding).toEmbedding
  have hL' : L' ⊆ univ.powersetCard r := by
    intro e he
    obtain ⟨e, heL, rfl⟩ := mem_map.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa using hL e heL⟩
  obtain ⟨A, hA⟩ := hN (Fintype.card α) hs L' hL' (hdiv.map f.toEmbedding)
  have hback : L'.map (mapEmbedding f.symm.toEmbedding).toEmbedding = L := by
    ext e
    simp only [L', mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      simpa [map_map] using hr
    · intro he
      refine ⟨e.map f.toEmbedding, ⟨e, he, rfl⟩, ?_⟩
      simp [map_map]
  exact ⟨_, hback ▸ hA.map_roots f.symm.toEmbedding⟩

/-- At uniformity two, the rooted absorber definitions agree. -/
lemma isRootedAbsorber_two_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {k : ℕ} {L : Finset (Finset α)} {A : Finset (Finset (α ⊕ β))} :
    IsRootedAbsorber 2 k L A ↔ ExistenceOfDesigns.IsRootedPairAbsorber k L A := by
  constructor
  · intro h
    exact ⟨h.fresh, h.off, h.on⟩
  · intro h
    exact ⟨h.fresh, h.off, h.on⟩

/-- The finite absorber interface specializes exactly to the pair interface. -/
lemma hasFiniteAbsorbers_two_iff (k : ℕ) :
    HasFiniteAbsorbers 2 k ↔ ExistenceOfDesigns.HasFiniteAbsorbers k := by
  constructor
  · intro h n L hL hdiv
    obtain ⟨N, A, hA⟩ := h n L hL (isDivisible_two_iff.mpr hdiv)
    exact ⟨N, A, hA.fresh, hA.off, hA.on⟩
  · intro h n L hL hdiv
    obtain ⟨N, A, hfresh, hoff, hon⟩ := h n L hL (isDivisible_two_iff.mp hdiv)
    exact ⟨N, A, ⟨hfresh, hoff, hon⟩⟩

end ExistenceOfDesigns.Uniform
