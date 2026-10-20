/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerToOmniParticipation
public import ExistenceOfDesigns.UniformRefinerToOmniNormalize
public import ExistenceOfDesigns.UniformRefinerToOmniBounds

/-! # Quantitative certificates obtained from placed absorber families -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
namespace PlacedAbsorberFamily

lemma normalizedCertificate {r k C M B m : ℕ} {p : ι → Finset α}
    {q : ι ⊕ Fin m → Finset α} {X : Finset ι} {R : Finset (ι ⊕ Fin m)}
    {H : Finset (Finset (ι ⊕ Fin m))} (F : PlacedAbsorberFamily r k q H)
    (S P : Finset α) (D E : ℝ)
    (hroot : ∀ i, q (Sum.inl i) = p i)
    (hnew : ∀ a ∈ R, ∃ j, a = Sum.inr j)
    (h : IsLabeledRefiner r k q R (X.map Function.Embedding.inl) H)
    (hC : 2 ≤ C) (hpart : ∀ a, Pseudorandom.degree H a ≤ C)
    (hold : ∀ Q ∈ H, (Q ∩ X.map Function.Embedding.inl).card ≤ 1)
    (hsupport : ∀ a ∈ X.map Function.Embedding.inl ∪ R, (q a).card = r ∧ q a ⊆ S)
    (hflat : ∀ a ∈ R, (q a ∩ P).Nonempty)
    (hPS : P ⊆ S) (hfresh : ∀ Q, F.fresh Q ⊆ P)
    (hmult : ∀ e, ((X.map Function.Embedding.inl ∪ R).filter (q · = e)).card ≤ M)
    (haddedmult : ∀ e, (F.addedReserve.filter (F.support · = e)).card ≤ B)
    (hdegree : ∀ s, s.card = r - 1 → (labeledSubsetDegree q R s : ℝ) ≤ D)
    (haddeddegree : ∀ s, s.card = r - 1 →
      (labeledSubsetDegree F.support F.addedReserve s : ℝ) ≤ E) :
    ∃ m', ∃ p' : ι ⊕ Fin m' → Finset α, ∃ A H',
      RefinedOmniCertificate r k C (M+B) p X S P (D+E) m' p' A H' := by
  classical
  have hwhole : ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ F.totalReserve R =
      (X.map Function.Embedding.inl ∪ R).map Function.Embedding.inl ∪ F.addedReserve := by
    simp only [totalReserve, addedReserve, map_union, union_assoc]
  have hbase : ∀ a ∈ ((X.map Function.Embedding.inl).map Function.Embedding.inl) ∪ F.totalReserve R,
      (F.support a).card = r ∧ F.support a ⊆ S := by
    intro a ha
    rw [hwhole] at ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact hsupport b hb
    · refine ⟨F.addedReserve_uniform ha, F.addedReserve_ambient S ?_ ?_ ha⟩
      · intro Q v hv
        obtain ⟨a, ha, hv⟩ := mem_biUnion.mp hv
        exact (hsupport a (h.subset Q.val Q.property ha)).2 hv
      · intro Q
        exact (hfresh Q).trans hPS
  refine ⟨m + Fintype.card F.NewLabel, ?_⟩
  refine normalize_refinedOmni_extension p X S P (D+E)
    F.support (F.totalReserve R) F.totalCliques (fun i => hroot i) ?_
    (F.toOmni h) (fun a ha => (hbase a ha).1) (fun a ha => (hbase a ha).2) ?_
    (fun _ hQ => F.totalCliques_old_card _ hold hQ) (F.totalCliques_degree C hC hpart) ?_ ?_
  · intro a ha i hai
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, hbA⟩ := mem_map.mp ha
      obtain ⟨j, rfl⟩ := hnew b hb
      cases hbA.trans hai
    · obtain ⟨Q, _, haQ⟩ := mem_biUnion.mp ha
      obtain ⟨j, hj⟩ := F.reserve_new Q haQ
      cases hj.symm.trans hai
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact hflat b hb
    · exact F.addedReserve_fresh P hfresh ha
  · intro e
    rw [hwhole, filter_union]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · rw [filter_map, card_map]
      exact hmult e
    · exact haddedmult e
  · intro s hs
    have hle : labeledSubsetDegree F.support (F.totalReserve R) s ≤
        labeledSubsetDegree q R s + labeledSubsetDegree F.support F.addedReserve s := by
      have hb : labeledSubsetDegree F.support (F.totalReserve R) s ≤
          labeledSubsetDegree F.support (R.map Function.Embedding.inl) s +
            labeledSubsetDegree F.support F.addedReserve s := by
        unfold labeledSubsetDegree totalReserve addedReserve
        rw [filter_union]
        exact card_union_le _ _
      rw [labeledSubsetDegree_map_preserving_support q F.support Function.Embedding.inl
        (fun _ => rfl)] at hb
      exact hb
    exact (Nat.cast_le.mpr hle).trans (by
      rw [Nat.cast_add]
      exact add_le_add (hdegree s hs) (haddeddegree s hs))

end PlacedAbsorberFamily
end ExistenceOfDesigns.Uniform
