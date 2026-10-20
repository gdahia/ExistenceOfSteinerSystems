/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.RefinerParticipation
public import ExistenceOfDesigns.RefinerComponentUnion
public import ExistenceOfDesigns.UniformRefinerClique
public import ExistenceOfDesigns.UniformRefinerRemainder

/-!
# Pushing an input edge into a clique completion

Reserve a common multiple of copies of every other edge of a clique. The
reserve is divisible. An optional input edge can then be covered by one clique,
leaving only reserve edges. Distinct labels keep all copies separate.
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset

variable {α : Type*} [DecidableEq α]

/-- Labels for the original edge and the indexed reserve edges. -/
abbrev EdgePushLabel (α : Type*) (M : ℕ) := Option (Fin M × Finset α)

/-- The vertex support of an edge-push label. -/
def edgePushSupport (M : ℕ) (e : Finset α) : EdgePushLabel α M → Finset α
  | none => e
  | some x => x.2

/-- Indexed copies of all clique edges except the original edge. -/
def edgePushReserve (r : ℕ) (M : ℕ) (s e : Finset α) : Finset (EdgePushLabel α M) :=
  (univ ×ˢ (s.powersetCard r).erase e).map Function.Embedding.some

@[simp] lemma mem_edgePushReserve (r : ℕ) {M : ℕ} {s e : Finset α} {x : Fin M × Finset α} :
    some x ∈ edgePushReserve r M s e ↔ x.2 ∈ (s.powersetCard r).erase e := by
  simp [edgePushReserve]

@[simp] lemma none_notMem_edgePushReserve (r : ℕ) (M : ℕ) (s e : Finset α) :
    none ∉ edgePushReserve r M s e := by simp [edgePushReserve]

lemma edgePushReserve_card (r : ℕ) (M : ℕ) (s e : Finset α) :
    (edgePushReserve r M s e).card = M * ((s.powersetCard r).erase e).card := by
  simp [edgePushReserve]

lemma edgePushReserve_degree (r : ℕ) (M : ℕ) (s e : Finset α) (v : Finset α) :
    labeledSubsetDegree (edgePushSupport M e) (edgePushReserve r M s e) v =
      M * subsetDegree ((s.powersetCard r).erase e) v := by
  unfold labeledSubsetDegree edgePushReserve
  rw [filter_map, card_map]
  have hf : (univ ×ˢ (s.powersetCard r).erase e).filter
      ((fun i => v ⊆ edgePushSupport M e i) ∘ Function.Embedding.some) =
      (univ : Finset (Fin M)) ×ˢ (((s.powersetCard r).erase e).filter (v ⊆ ·)) := by
    ext x
    simp [edgePushSupport]
  rw [hf, card_product]
  simp only [card_univ, Fintype.card_fin, subsetDegree]

lemma edgePushReserve_divisible (r k M : ℕ) (s e : Finset α)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M) :
    IsLabeledDivisible r k (edgePushSupport M e) (edgePushReserve r M s e) := by
  intro v hv
  rw [edgePushReserve_degree]
  exact (hmod v.card hv).mul_right _

/-- The root edge uses the old label; every other face uses its first copy. -/
def edgePushCliqueLabel {M : ℕ} (hM : 0 < M) (e : Finset α) :
    Finset α ↪ EdgePushLabel α M where
  toFun f := if f = e then none else some (⟨0, hM⟩, f)
  inj' := by
    intro f g h
    by_cases hf : f = e <;> by_cases hg : g = e
    · exact hf.trans hg.symm
    · simp [hf, hg] at h
    · simp [hf, hg] at h
    · simpa [hf, hg] using congrArg (Option.map Prod.snd) h

@[simp] lemma edgePushSupport_cliqueLabel {M : ℕ} (hM : 0 < M) (e f : Finset α) :
    edgePushSupport M e (edgePushCliqueLabel hM e f) = f := by
  by_cases hf : f = e <;> simp [edgePushCliqueLabel, edgePushSupport, hf]

/-- A labeled clique containing the original edge and one copy of each other edge. -/
def edgePushClique (r : ℕ) {M : ℕ} (hM : 0 < M) (s e : Finset α) : Finset (EdgePushLabel α M) :=
  (s.powersetCard r).map (edgePushCliqueLabel hM e)

lemma edgePushClique_subset (r : ℕ) {M : ℕ} (hM : 0 < M) (s e : Finset α) :
    edgePushClique r hM s e ⊆ {none} ∪ edgePushReserve r M s e := by
  intro i hi
  obtain ⟨f, hf, rfl⟩ := mem_map.mp hi
  by_cases hfe : f = e
  · simp [edgePushCliqueLabel, hfe]
  · apply mem_union_right
    simp [edgePushCliqueLabel, hfe, hf]

lemma edgePushClique_support_injective (r : ℕ) {M : ℕ} (hM : 0 < M) (s e : Finset α) :
    Set.InjOn (edgePushSupport M e) (edgePushClique r hM s e) := by
  intro i hi j hj hij
  obtain ⟨f, hf, rfl⟩ := mem_map.mp hi
  obtain ⟨g, hg, rfl⟩ := mem_map.mp hj
  simp only [edgePushSupport_cliqueLabel] at hij
  exact congrArg (edgePushCliqueLabel hM e) hij

lemma edgePushClique_image (r : ℕ) {M : ℕ} (hM : 0 < M) (s e : Finset α) :
    (edgePushClique r hM s e).image (edgePushSupport M e) = s.powersetCard r := by
  ext f
  simp only [edgePushClique, mem_image, mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hgf⟩
    simp only [edgePushSupport_cliqueLabel] at hgf
    exact hgf ▸ hg
  · intro hf
    exact ⟨edgePushCliqueLabel hM e f, ⟨f, hf, rfl⟩, edgePushSupport_cliqueLabel hM e f⟩

lemma edgePushClique_divisible (r : ℕ) {k M : ℕ} (hM : 0 < M) (s e : Finset α)
    (hs : s.card = k) :
    IsLabeledDivisible r k (edgePushSupport M e) (edgePushClique r hM s e) := by
  exact (show IsLabeledClique r k (edgePushSupport M e) (edgePushClique r hM s e) s from
    ⟨hs, edgePushClique_support_injective r hM s e, edgePushClique_image r hM s e⟩).divisible

/-- The one-edge push works for every input subset. -/
theorem edgePush_refines_every_subset (r : ℕ) {M : ℕ} (hM : 0 < M) (s e : Finset α)
    (he : e ∈ s.powersetCard r) :
    RefinesEverySubset (edgePushReserve r M s e) {none} (edgePushReserve r M s e)
      {edgePushClique r hM s e} := by
  have hcsub := edgePushClique_subset r hM s e
  intro L hL
  by_cases hnone : none ∈ L
  · have hLeq : L = {none} := eq_singleton_iff_unique_mem.mpr
      ⟨hnone, fun i hi => mem_singleton.mp (hL hi)⟩
    subst L
    refine ⟨{edgePushClique r hM s e}, Subset.refl _, ?_, ?_, ?_⟩
    · intro Q hQ P hP hQP
      exact False.elim (hQP ((mem_singleton.mp hQ).trans (mem_singleton.mp hP).symm))
    · simpa using hcsub
    · intro i hi
      obtain ⟨hi, hnot⟩ := mem_sdiff.mp hi
      rcases mem_union.mp hi with hi | hi
      · obtain rfl := mem_singleton.mp hi
        apply False.elim
        apply hnot
        simp only [singleton_biUnion, id_eq]
        exact mem_map.mpr ⟨e, he, by simp [edgePushCliqueLabel]⟩
      · exact hi
  · have hLeq : L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := mem_singleton.mp (hL hi)
      exact hnone (this ▸ hi)
    subst L
    exact ⟨∅, empty_subset _, by simp, by simp, by simp⟩

/-- The reserve absorbs the choice of one input edge into a bounded clique;
its remainder consists only of reserve labels. -/
theorem edgePush_refiner (r : ℕ) {k M : ℕ} (hM : 0 < M) (s e : Finset α)
    (hs : s.card = k) (he : e ∈ s.powersetCard r)
    (hmod : ∀ j < r, (k - j).choose (r - j) ∣ M) :
    IsLabeledRefinerWithRemainder r k (edgePushSupport M e)
      (edgePushReserve r M s e) {none} (edgePushReserve r M s e) {edgePushClique r hM s e} := by
  have hcsub := edgePushClique_subset r hM s e
  refine ⟨by simp [disjoint_singleton_right], subset_union_right,
    edgePushReserve_divisible r k M s e hmod, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain rfl := mem_singleton.mp hQ
    exact edgePushClique_divisible r hM s e hs
  · intro Q hQ
    obtain rfl := mem_singleton.mp hQ
    exact hcsub
  · intro L hL _
    exact edgePush_refines_every_subset r hM s e he L hL

lemma edgePush_participation (r : ℕ) {k M : ℕ} (hM : 0 < M) (s e : Finset α)
    (hs : s.card = k) :
    HasRefinementParticipation (k.choose r + 1) (edgePushReserve r M s e) {none}
      (edgePushReserve r M s e) {edgePushClique r hM s e} := by
  have hdeg (i : EdgePushLabel α M) :
      Pseudorandom.degree {edgePushClique r hM s e} i ≤ 1 := by
    exact (card_filter_le _ _).trans (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain rfl := mem_singleton.mp hQ
    simp only [edgePushClique, card_map, card_powersetCard, hs]
    omega
  · intro Q _
    exact (card_le_card (inter_subset_right : Q ∩ {none} ⊆ {none})).trans (by simp)
  · intro Q _
    have he : ({none} : Finset (EdgePushLabel α M)) ∩ edgePushReserve r M s e = ∅ := by
      simp
    rw [he]
    exact disjoint_empty_right Q
  · intro i _; exact (hdeg i).trans (by omega)
  · intro i _; exact (hdeg i).trans (by omega)
  · intro i _; exact (hdeg i).trans (by omega)

lemma edgePush_support_subset (r : ℕ) {M : ℕ} (s e : Finset α)
    (he : e ∈ s.powersetCard r) {i : EdgePushLabel α M}
    (hi : i ∈ {none} ∪ edgePushReserve r M s e) : edgePushSupport M e i ⊆ s := by
  cases i with
  | none => exact (mem_powersetCard.mp he).1
  | some x =>
    have hx : x.2 ∈ (s.powersetCard r).erase e := by simpa using hi
    exact (mem_powersetCard.mp (mem_erase.mp hx).2).1

/-- Every reserve edge meets the completion pool if the original clique is
contained in the input edge and that pool. -/
lemma edgePushReserve_meets_pool (r : ℕ) {M : ℕ} (s e Y : Finset α)
    (he : e.card = r) (hs : s ⊆ e ∪ Y) {i : EdgePushLabel α M}
    (hi : i ∈ edgePushReserve r M s e) : ∃ v ∈ edgePushSupport M e i, v ∈ Y := by
  cases i with
  | none => exact False.elim (none_notMem_edgePushReserve r M s e hi)
  | some x =>
    obtain ⟨hne, hx⟩ := mem_erase.mp ((mem_edgePushReserve r).mp hi)
    obtain ⟨hxsub, hxcard⟩ := mem_powersetCard.mp hx
    have hnot : ¬x.2 ⊆ e := by
      intro hsub
      exact hne (eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨v, hv, hve⟩ := not_subset.mp hnot
    exact ⟨v, hv, (mem_union.mp (hs (hxsub hv))).resolve_left hve⟩

end ExistenceOfDesigns.Uniform
