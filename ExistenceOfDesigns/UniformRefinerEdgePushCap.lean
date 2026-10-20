/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerEdgePushPoolExistence
public import ExistenceOfDesigns.UniformRefinerCapBounds
public import ExistenceOfDesigns.UniformRefinerFlatNormalize
public import ExistenceOfDesigns.UniformRefinerCliqueBounds

/-! # Capping and normalizing the first flatness phase -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The participation bound for the capped edge-push construction. -/
def edgePushCapParticipation (r k M : ℕ) : ℕ := max (k.choose r + 1) (2 * 2 ^ (2 * M + 1))
/-- The support multiplicity bound for the capped edge-push construction. -/
def edgePushCapMultiplicity (μ M B : ℕ) : ℕ := M * B + M * (μ + M * B)
/-- The subset-degree bound for the capped edge-push construction. -/
def edgePushCapDegree (r k M K : ℕ) : ℕ :=
  max ((M + 1) * (M * (k - r + 1) * K) + M)
    (K + (2 * 2 ^ (2 * M + 1)) * (M + 1) * (1 + M * (k - r + 1) * K))

omit [Fintype α] [Fintype ι] in
omit [DecidableEq ι] in
lemma supportMultiplicity_of_rank_degree {r B : ℕ} (p : ι → Finset α) (R : Finset ι)
    (hR : ∀ a ∈ R, (p a).card = r)
    (hdegree : ∀ s, s.card = r → labeledSubsetDegree p R s ≤ B) :
    HasSupportMultiplicity p R B := by
  intro e
  by_cases he : e.card = r
  · rw [← labeledSubsetDegree_eq_multiplicity p R hR e he]
    exact hdegree e he
  · have hz : R.filter (p · = e) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haR, hae⟩ := mem_filter.mp ha
      exact he (hae ▸ hR a haR)
    simp [hz]

omit [Fintype α] [Fintype ι] in
/-- A pool phase followed by the parallel-class cap gives the normalized
first flatness step, with constants displayed explicitly. -/
theorem HasEdgePushPoolPhase.cap [Finite ι] [Finite α] {r k M μ K B D : ℕ}
    (hr : 0 < r) (hM : 0 < M) (hMμ : M ≤ μ)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    {p : ι → Finset α} {X : Finset ι} {V U Z : Finset α}
    (hUZ : U ⊆ Z) (hμ : HasSupportMultiplicity p X μ)
    (hD : ∀ s, s.card = r - 1 → labeledSubsetDegree p X s ≤ D)
    (hp : HasEdgePushPoolPhase r k M p X V U (K * D) B) :
    ∃ m, ∃ p' : ι ⊕ Fin m → Finset α, ∃ R T H,
      FlatRefinementCertificate r k r (edgePushCapParticipation r k M) μ
        (edgePushCapMultiplicity μ M B) p X V Z ((edgePushCapDegree r k M K * D : ℕ) : ℝ)
        m p' R T H := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  let : DecidableEq (GlobalEdgePushLabel α ι M) := inferInstance
  let : DecidableEq (MultiplicityLabel (GlobalEdgePushLabel α ι M) M) := inferInstance
  obtain ⟨R, Y, H, h, _, hc, hnew, hs, hpool, hd, hfull, hfamily, _, _, _⟩ := hp
  let q := globalEdgePushSupport p M
  have hYR := h.remainder_subset
  have hYsupport : ∀ a ∈ Y, (q a).card = r ∧ q a ⊆ V :=
    fun a ha => hs a (hYR ha)
  have hXmult : HasSupportMultiplicity q (X.map Function.Embedding.inl) μ :=
    hμ.map_labels q Function.Embedding.inl (fun _ => rfl)
  have hRmult : HasSupportMultiplicity q R (M * B) :=
    supportMultiplicity_of_rank_degree q R
      (fun a ha => (hs a (mem_union_right _ ha)).1) hfull
  have hflat (a : GlobalEdgePushLabel α ι M) (ha : a ∈ R ∪ Y) : (q a ∩ Z).Nonempty := by
    obtain ⟨v, hv, hvU⟩ := hpool a ha
    exact ⟨v, mem_inter.mpr ⟨hv, hUZ hvU⟩⟩
  have hYflat : IsFlat q Y Z (r - 1) := by
    intro a ha
    have hh := card_sdiff_add_card_inter (q a) Z
    have hp := card_pos.mpr (hflat a (mem_union_right _ ha))
    have hu := (hYsupport a ha).1
    omega
  obtain ⟨T, J, hcap, hcCap, hT, hTmult, hJ⟩ := cap_refiner_remainder q R
    (X.map Function.Embedding.inl) Y H h hc hM hmod
  let R' : Finset (MultiplicityLabel (GlobalEdgePushLabel α ι M) M) := R.map
      Function.Embedding.inl ∪ multiplicityReserve Y M
  let H' : Finset (Finset (MultiplicityLabel (GlobalEdgePushLabel α ι M) M)) := H.map
      (mapEmbedding Function.Embedding.inl).toEmbedding ∪ J
  have hcapSupport : ∀ a ∈ ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ R',
      (multiplicitySupport q M a).card = r ∧ multiplicitySupport q M a ⊆ V := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact hs b (mem_union_left _ hb)
    · rcases mem_union.mp ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
        exact hs b (mem_union_right _ hb)
      · obtain ⟨b, hb, heq⟩ := multiplicityReserve_support (p := q) ha
        rw [heq]
        exact hYsupport b hb
  refine normalize_flat_extension (κ := ι × (Fin M × Finset α))
    (τ := GlobalEdgePushLabel α ι M × Fin M) p X V Z _ (multiplicitySupport q M) R' T H'
    (fun _ => rfl) ?_ hcap hcCap (fun a ha => (hcapSupport a ha).1)
    (fun a ha => (hcapSupport a ha).2) ?_ ?_ ?_
    (fun e => (hTmult e).trans hMμ) (capped_reserve_multiplicity hXmult hRmult hYR M) ?_ ?_
  · intro a ha i hai
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, hba⟩ := mem_map.mp ha
      have hb' : b = Sum.inl i := Sum.inl.inj (hba.trans hai)
      exact hnew i (hb' ▸ hb)
    · obtain ⟨j, hj⟩ := multiplicityReserve_new ha
      cases hj.symm.trans hai
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact hflat b (mem_union_left _ hb)
    · obtain ⟨b, hb, heq⟩ := multiplicityReserve_support (p := q) ha
      rw [heq]
      exact hflat b (mem_union_right _ hb)
  · intro a ha
    exact hYflat.multiplicityReserve M a (hT ha)
  · intro a ha i hai
    obtain ⟨j, hj⟩ := multiplicityReserve_new (hT ha)
    cases hj.symm.trans hai
  · intro s hsr
    have hbound := capped_reserve_degree_le (p := q) h.disjoint hYR M s
    have hRdegree := hd s hsr
    have hXdegree : labeledSubsetDegree q (X.map Function.Embedding.inl) s ≤ D := by
      rw [labeledSubsetDegree_map_preserving_support p q Function.Embedding.inl (fun _ => rfl)]
      exact hD s hsr
    have hnum : labeledSubsetDegree (multiplicitySupport q M) R' s ≤ ((M + 1) * (M * (k - r +
        1) * K) + M) * D := by
      apply hbound.trans
      calc
        _ ≤ (M + 1) * (M * (k - r + 1) * (K * D)) + M * D :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hRdegree) (Nat.mul_le_mul_left _ hXdegree)
        _ = _ := by ring
    exact_mod_cast hnum.trans (Nat.mul_le_mul_right D (le_max_left _ _))
  · intro s hsr
    have hbound := capped_family_degree_le (p := q) h.disjoint hYR M ((2 * 2 ^ (2 * M + 1)) *
        (M + 1)) H J hJ s
    have hRdegree := hd s hsr
    have hXdegree : labeledSubsetDegree q (X.map Function.Embedding.inl) s ≤ D := by
      rw [labeledSubsetDegree_map_preserving_support p q Function.Embedding.inl (fun _ => rfl)]
      exact hD s hsr
    have hnum : refinementSubsetDegree (multiplicitySupport q M) H' s ≤ (K + (2 * 2 ^ (2 * M +
        1)) * (M + 1) * (1 + M * (k - r + 1) * K)) * D := by
      apply hbound.trans
      calc
        _ ≤ K * D + ((2 * 2 ^ (2 * M + 1)) * (M + 1)) * (D + M * (k - r + 1) * (K * D)) :=
          Nat.add_le_add (hfamily s hsr) (Nat.mul_le_mul_left _ (Nat.add_le_add hXdegree hRdegree))
        _ = _ := by ring
    exact_mod_cast hnum.trans (Nat.mul_le_mul_right D (le_max_right _ _))

end ExistenceOfDesigns.Uniform
