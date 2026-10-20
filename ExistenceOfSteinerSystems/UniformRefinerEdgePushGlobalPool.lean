/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformRefinerEdgePushGlobal
public import ExistenceOfSteinerSystems.UniformRefinerEdgePushGlobalBounds
public import ExistenceOfSteinerSystems.UniformRefinerCompletionBounds

/-! # Pushing a labeled uniform hypergraph into a prescribed pool -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

lemma globalEdgePushReserve_support_subset (r : ℕ) {M : ℕ} (p S : ι → Finset α)
    (I : Finset ι) (W : Finset α) (hS : ∀ i ∈ I, S i ⊆ W) :
    ∀ j ∈ globalEdgePushReserve r M p S I, globalEdgePushSupport p M j ⊆ W := by
  intro j hj
  obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hji
  rw [globalEdgePushSupport_embedding]
  cases x with
  | none => exact False.elim (none_notMem_edgePushReserve r M (S i) (p i) hx)
  | some x =>
    exact (mem_powersetCard.mp (mem_erase.mp ((mem_edgePushReserve r).mp hx)).2).1.trans (hS i hi)

/-- Any bounded-incidence completion family gives a pool phase with bounded
codegree and support multiplicity, preserving all original labels. -/
theorem edgePush_pool_refiner_of_completions (r k M : ℕ) (hr : 0 < r) (hk : r ≤ k)
    (hM : 0 < M) (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M)
    (p S : ι → Finset α) (I X : Finset ι) (V U : Finset α) (A B : ℕ)
    (hIX : I ⊆ X) (hX : ∀ i ∈ X, (p i).card = r) (hXV : ∀ i ∈ X, p i ⊆ V)
    (hUV : U ⊆ V) (hScard : ∀ i ∈ I, (S i).card = k)
    (hroot : ∀ i ∈ I, p i ⊆ S i) (hpool : ∀ i ∈ I, S i ⊆ p i ∪ U)
    (huntouched : ∀ i ∈ X \ I, ∃ v ∈ p i, v ∈ U)
    (hload : ∀ s, s.card = r - 1 → (I.filter (fun i => s ⊆ S i)).card ≤ A)
    (hfull : ∀ s, s.card = r → (I.filter (fun i => s ⊆ S i)).card ≤ B) :
    ∃ R Y : Finset (GlobalEdgePushLabel α ι M),
    ∃ H : Finset (Finset (GlobalEdgePushLabel α ι M)),
      IsLabeledRefinerWithRemainder r k (globalEdgePushSupport p M)
        R (X.map Function.Embedding.inl) Y H ∧
      RefinesEverySubset R (X.map Function.Embedding.inl) Y H ∧
      HasRefinementParticipation (k.choose r + 1) R (X.map Function.Embedding.inl) Y H ∧
      (∀ i, Sum.inl i ∉ R) ∧
      (∀ j ∈ X.map Function.Embedding.inl ∪ R,
        (globalEdgePushSupport p M j).card = r ∧ globalEdgePushSupport p M j ⊆ V) ∧
      (∀ j ∈ R ∪ Y, ∃ v ∈ globalEdgePushSupport p M j, v ∈ U) ∧
      (∀ s, s.card = r - 1 → labeledSubsetDegree (globalEdgePushSupport p M) R s ≤
        M * (k - r + 1) * A) ∧
      (∀ s, s.card = r → labeledSubsetDegree (globalEdgePushSupport p M) R s ≤ M * B) ∧
      (∀ s, s.card = r - 1 →
        (H.filter (fun Q => s ⊆ Q.biUnion (globalEdgePushSupport p M))).card ≤ A) ∧
      (∀ s, s.card = r →
        (H.filter (fun Q => s ⊆ Q.biUnion (globalEdgePushSupport p M))).card ≤ B) ∧
      R.card ≤ M * k.choose r * X.card ∧ H.card ≤ X.card := by
  have heI : ∀ i ∈ I, (p i).card = r := fun i hi => hX i (hIX hi)
  have hredge : ∀ i ∈ I, p i ∈ (S i).powersetCard r :=
    fun i hi => mem_powersetCard.mpr ⟨hroot i hi, heI i hi⟩
  have hSV : ∀ i ∈ I, S i ⊆ V :=
    fun i hi => (hpool i hi).trans (union_subset (hXV i (hIX hi)) hUV)
  obtain ⟨href, hall⟩ := global_edgePush_refiner r hM p S I X hIX hScard hredge hmod
  have hpart := global_edgePush_participation r hM p S I X hIX hScard hredge hmod
  refine ⟨globalEdgePushReserve r M p S I,
    globalEdgePushReserve r M p S I ∪ (X \ I).map Function.Embedding.inl,
    globalEdgePushFamily r hM p S I, href, hall, hpart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact disjoint_left.mp (globalEdgePushReserve_disjoint_input r M p S I {i}) hi (by simp)
  · intro j hj
    rcases mem_union.mp hj with hjX | hjR
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hjX
      exact ⟨hX i hi, hXV i hi⟩
    · exact ⟨globalEdgePushReserve_uniform r p S I j hjR,
        globalEdgePushReserve_support_subset r p S I V hSV j hjR⟩
  · intro j hj
    have hj' : j ∈ globalEdgePushReserve r M p S I ∪ (X \ I).map Function.Embedding.inl := by
      simpa only [← union_assoc, union_self] using hj
    rcases mem_union.mp hj' with hjR | hjX
    · exact globalEdgePushReserve_meets_pool r p S I U heI hpool j hjR
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hjX
      exact huntouched i hi
  · intro s hs
    have h := globalEdgePushReserve_degree_le r (M := M) p S I hScard s (by omega)
    rw [hs, show r - (r - 1) = 1 by omega, Nat.choose_one_right,
      show k - (r - 1) = k - r + 1 by omega] at h
    exact h.trans (Nat.mul_le_mul_left _ (hload s hs))
  · intro s hs
    have h := globalEdgePushReserve_degree_le r (M := M) p S I hScard s hs.le
    rw [hs, Nat.sub_self, Nat.choose_zero_right, Nat.mul_one] at h
    exact h.trans (Nat.mul_le_mul_left _ (hfull s hs))
  · intro s hs
    exact (globalEdgePushFamily_vertex_incidence_le r hM p S I hredge s).trans (hload s hs)
  · intro s hs
    exact (globalEdgePushFamily_vertex_incidence_le r hM p S I hredge s).trans (hfull s hs)
  · exact (globalEdgePushReserve_card_le r p S I hScard).trans
      (Nat.mul_le_mul_left _ (card_le_card hIX))
  · exact card_image_le.trans (card_le_card hIX)

end SteinerSystems.Uniform
