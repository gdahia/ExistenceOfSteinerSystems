/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerLocalMap
public import ExistenceOfDesigns.UniformRefinerVertexMap

/-! # Independently permuting private local refinement components -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

/-- A reserve label is moved by its unique component's vertex permutation;
labels outside the reserves retain their supports. -/
noncomputable def componentVertexSupport (p : ι → Finset α) (I : Finset τ)
    (R : τ → Finset ι) (f : τ → Equiv.Perm α) (a : ι) : Finset α :=
  if h : ∃ i ∈ I, a ∈ R i then
    (p a).map (f h.choose).toEmbedding
  else p a

omit [DecidableEq α] in
omit [DecidableEq τ] in
lemma componentVertexSupport_reserve (p : ι → Finset α) (I : Finset τ)
    (R : τ → Finset ι) (f : τ → Equiv.Perm α)
    (hprivate : (I : Set τ).PairwiseDisjoint R)
    {i : τ} (hi : i ∈ I) {a : ι} (ha : a ∈ R i) :
    componentVertexSupport p I R f a = (p a).map (f i).toEmbedding := by
  classical
  have hex : ∃ j ∈ I, a ∈ R j := ⟨i, hi, ha⟩
  unfold componentVertexSupport
  rw [dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact disjoint_left.mp (hprivate hex.choose_spec.1 hi hne) hex.choose_spec.2 ha
  rw [heq]

omit [DecidableEq α] [DecidableEq τ] in
lemma componentVertexSupport_input (p : ι → Finset α) (I : Finset τ)
    (R : τ → Finset ι) (f : τ → Equiv.Perm α) (X : Finset ι)
    (hnew : Disjoint (I.biUnion R) X) {a : ι} (ha : a ∈ X) :
    componentVertexSupport p I R f a = p a := by
  classical
  unfold componentVertexSupport
  apply dite_eq_right
  rintro ⟨i, hi, hai⟩
  exact disjoint_left.mp hnew (mem_biUnion.mpr ⟨i, hi, hai⟩) ha

omit [DecidableEq α] in
omit [DecidableEq τ] in
lemma componentVertexSupport_component (p : ι → Finset α) (I : Finset τ)
    (R : τ → Finset ι) (f : τ → Equiv.Perm α) (X : Finset ι) (inputs : τ → Finset ι)
    (hnew : Disjoint (I.biUnion R) X) (hprivate : (I : Set τ).PairwiseDisjoint R)
    (hinput : ∀ i ∈ I, inputs i ⊆ X)
    (hfix : ∀ i ∈ I, ∀ a ∈ inputs i, (p a).map (f i).toEmbedding = p a)
    {i : τ} (hi : i ∈ I) {a : ι} (ha : a ∈ inputs i ∪ R i) :
    componentVertexSupport p I R f a = (p a).map (f i).toEmbedding := by
  classical
  rcases mem_union.mp ha with haX | haR
  · rw [componentVertexSupport_input p I R f X hnew (hinput i hi haX), hfix i hi a haX]
  · exact componentVertexSupport_reserve p I R f hprivate hi haR

omit [DecidableEq τ] in
lemma IsLocalRefiner.permute_components {r k : ℕ}
    (p : ι → Finset α) (I : Finset τ) (center : τ → Finset α)
    (X : Finset ι) (inputs R Y : τ → Finset ι) (H : τ → Finset (Finset ι))
    (f : τ → Equiv.Perm α)
    (hlocal : ∀ i ∈ I, IsLocalRefiner r k (center i) p (R i) (inputs i) (Y i) (H i))
    (hnew : Disjoint (I.biUnion R) X) (hprivate : (I : Set τ).PairwiseDisjoint R)
    (hinput : ∀ i ∈ I, inputs i ⊆ X)
    (hfix : ∀ i ∈ I, ∀ a ∈ inputs i, (p a).map (f i).toEmbedding = p a)
    (hcenter : ∀ i ∈ I, (center i).map (f i).toEmbedding = center i) :
    ∀ i ∈ I, IsLocalRefiner r k (center i) (componentVertexSupport p I R f)
      (R i) (inputs i) (Y i) (H i) := by
  classical
  intro i hi
  have hm := (hlocal i hi).equiv_vertices (f i)
  rw [hcenter i hi] at hm
  exact hm.congr_on (fun a ha =>
    (componentVertexSupport_component p I R f X inputs hnew hprivate hinput hfix hi ha).symm)

omit [DecidableEq τ] in
lemma componentVertexSupport_piece (p : ι → Finset α) (I : Finset τ)
    (R : τ → Finset ι) (f : τ → Equiv.Perm α) (X : Finset ι) (inputs : τ → Finset ι)
    (hnew : Disjoint (I.biUnion R) X) (hprivate : (I : Set τ).PairwiseDisjoint R)
    (hinput : ∀ i ∈ I, inputs i ⊆ X)
    (hfix : ∀ i ∈ I, ∀ a ∈ inputs i, (p a).map (f i).toEmbedding = p a)
    {i : τ} (hi : i ∈ I) {Q : Finset ι} (hQ : Q ⊆ inputs i ∪ R i) :
    Q.biUnion (componentVertexSupport p I R f) = (Q.biUnion p).map (f i).toEmbedding := by
  classical
  rw [map_eq_image, biUnion_image]
  apply biUnion_congr rfl
  intro a ha
  simpa only [map_eq_image] using
    componentVertexSupport_component p I R f X inputs hnew hprivate hinput hfix hi (hQ ha)

end ExistenceOfDesigns.Uniform
