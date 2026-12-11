/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.ComponentUnion
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.Participation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Pushing an input edge into a clique completion

Reserve a common multiple of copies of every other edge of a clique. The
reserve is divisible. An optional input edge can then be covered by one clique,
leaving only reserve edges. Distinct labels keep all copies separate.

## Main definitions

* `EdgePushLabel`: labels for the original edge and the indexed reserve edges.
* `edgePushReserve`: indexed copies of all clique edges except the original edge.
* `edgePushClique`: a labeled clique containing the original edge and one copy of each other edge.

## Main statements

* `edgePush_refiner`: the reserve absorbs the choice of one input edge into a bounded clique,
  leaving only reserve labels.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α : Type*} [DecidableEq α]

/-- Labels for the original edge and the indexed reserve edges. -/
abbrev EdgePushLabel (α : Type*) (M : ℕ) := Option (Fin M × Finset α)

/-- The vertex support of an edge-push label. -/
@[expose] def edgePushSupport (M : ℕ) (e : Finset α) : EdgePushLabel α M → Finset α
  | none => e
  | some x => x.2

/-- Indexed copies of all clique edges except the original edge. -/
@[expose] def edgePushReserve (M : ℕ) (s e : Finset α) : Finset (EdgePushLabel α M) :=
  (univ ×ˢ (s.powersetCard 2).erase e).map Function.Embedding.some

@[simp] lemma mem_edgePushReserve {M : ℕ} {s e : Finset α} {x : Fin M × Finset α} :
    some x ∈ edgePushReserve M s e ↔ x.2 ∈ (s.powersetCard 2).erase e := by
  simp [edgePushReserve]

@[simp] lemma none_notMem_edgePushReserve (M : ℕ) (s e : Finset α) :
    none ∉ edgePushReserve M s e := by simp [edgePushReserve]

lemma edgePushReserve_card (M : ℕ) (s e : Finset α) :
    (edgePushReserve M s e).card = M * ((s.powersetCard 2).erase e).card := by
  simp [edgePushReserve]

lemma edgePushReserve_degree (M : ℕ) (s e : Finset α) (v : α) :
    labeledPairDegree (edgePushSupport M e) (edgePushReserve M s e) v =
      M * Pseudorandom.degree ((s.powersetCard 2).erase e) v := by
  unfold labeledPairDegree edgePushReserve
  rw [filter_map, card_map]
  have hf : (univ ×ˢ (s.powersetCard 2).erase e).filter
      ((fun i => v ∈ edgePushSupport M e i) ∘ Function.Embedding.some) =
      (univ : Finset (Fin M)) ×ˢ (((s.powersetCard 2).erase e).filter (v ∈ ·)) := by
    ext x
    simp [edgePushSupport]
  rw [hf, card_product]
  simp only [card_univ, Fintype.card_fin, Pseudorandom.degree]

private lemma edgePushReserve_divisible {k M : ℕ} (s e : Finset α)
    (hMc : k.choose 2 ∣ M) (hMd : k - 1 ∣ M) :
    IsLabeledPairDivisible k (edgePushSupport M e) (edgePushReserve M s e) := by
  constructor
  · rw [edgePushReserve_card]
    exact hMc.mul_right _
  · intro v
    rw [edgePushReserve_degree]
    exact hMd.mul_right _

/-- The root edge uses the old label; every other pair uses its first copy. -/
@[expose] def edgePushCliqueLabel {M : ℕ} (hM : 0 < M) (e : Finset α) :
    Finset α ↪ EdgePushLabel α M where
  toFun f := if f = e then none else some (⟨0, hM⟩, f)
  inj' := by
    intro f g h
    by_cases hf : f = e <;> by_cases hg : g = e
    · exact hf.trans hg.symm
    · simp [hf, hg] at h
    · simp [hf, hg] at h
    · simpa [hf, hg] using congrArg (Option.map Prod.snd) h

@[simp] private lemma edgePushSupport_cliqueLabel {M : ℕ} (hM : 0 < M) (e f : Finset α) :
    edgePushSupport M e (edgePushCliqueLabel hM e f) = f := by
  by_cases hf : f = e <;> simp [edgePushCliqueLabel, edgePushSupport, hf]

/-- A labeled clique containing the original edge and one copy of each other edge. -/
def edgePushClique {M : ℕ} (hM : 0 < M) (s e : Finset α) : Finset (EdgePushLabel α M) :=
  (s.powersetCard 2).map (edgePushCliqueLabel hM e)

lemma edgePushClique_subset {M : ℕ} (hM : 0 < M) (s e : Finset α) :
    edgePushClique hM s e ⊆ {none} ∪ edgePushReserve M s e := by
  intro i hi
  obtain ⟨f, hf, rfl⟩ := mem_map.mp hi
  by_cases hfe : f = e
  · simp [edgePushCliqueLabel, hfe]
  · apply mem_union_right
    simp [edgePushCliqueLabel, hfe, hf]

private lemma edgePushClique_support_injective {M : ℕ} (hM : 0 < M) (s e : Finset α) :
    Set.InjOn (edgePushSupport M e) (edgePushClique hM s e) := by
  intro i hi j hj hij
  obtain ⟨f, hf, rfl⟩ := mem_map.mp hi
  obtain ⟨g, hg, rfl⟩ := mem_map.mp hj
  simp only [edgePushSupport_cliqueLabel] at hij
  exact congrArg (edgePushCliqueLabel hM e) hij

private lemma edgePushClique_image {M : ℕ} (hM : 0 < M) (s e : Finset α) :
    (edgePushClique hM s e).image (edgePushSupport M e) = s.powersetCard 2 := by
  ext f
  simp only [edgePushClique, mem_image, mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hgf⟩
    simp only [edgePushSupport_cliqueLabel] at hgf
    exact hgf ▸ hg
  · intro hf
    exact ⟨edgePushCliqueLabel hM e f, ⟨f, hf, rfl⟩, edgePushSupport_cliqueLabel hM e f⟩

private lemma edgePushClique_divisible {k M : ℕ} (hM : 0 < M) {s : Finset α} (e : Finset α)
    (hs : s.card = k) : IsLabeledPairDivisible k (edgePushSupport M e) (edgePushClique hM s e) := by
  rw [labeledPairDivisible_iff_image (edgePushClique_support_injective hM s e),
    edgePushClique_image]
  constructor
  · rw [card_powersetCard, hs]
  · intro v
    rw [degree_pairs, hs]
    split_ifs <;> simp

/-- The one-edge push works for every input subset. -/
theorem edgePush_refines_every_subset {M : ℕ} (hM : 0 < M) {s e : Finset α}
    (he : e ∈ s.powersetCard 2) :
    RefinesEverySubset (edgePushReserve M s e) {none} (edgePushReserve M s e)
      {edgePushClique hM s e} := by
  have hcsub := edgePushClique_subset hM s e
  intro L hL
  by_cases hnone : none ∈ L
  · have hLeq : L = {none} := eq_singleton_iff_unique_mem.mpr
      ⟨hnone, fun i hi => mem_singleton.mp (hL hi)⟩
    subst L
    refine ⟨{edgePushClique hM s e}, Subset.refl _, ?_, ?_, ?_⟩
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
theorem edgePush_refiner {k M : ℕ} (hM : 0 < M) {s e : Finset α}
    (hs : s.card = k) (he : e ∈ s.powersetCard 2)
    (hMc : k.choose 2 ∣ M) (hMd : k - 1 ∣ M) :
    IsLabeledPairRefinerWithRemainder k (edgePushSupport M e)
      (edgePushReserve M s e) {none} (edgePushReserve M s e) {edgePushClique hM s e} := by
  have hcsub := edgePushClique_subset hM s e
  refine ⟨by simp [disjoint_singleton_right], subset_union_right,
    edgePushReserve_divisible s e hMc hMd, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain rfl := mem_singleton.mp hQ
    exact edgePushClique_divisible hM e hs
  · intro Q hQ
    obtain rfl := mem_singleton.mp hQ
    exact hcsub
  · intro L hL _
    exact edgePush_refines_every_subset hM he L hL

lemma edgePush_participation {k M : ℕ} (hM : 0 < M) {s : Finset α} (e : Finset α)
    (hs : s.card = k) :
    HasRefinementParticipation (k.choose 2 + 1) (edgePushReserve M s e) {none}
      (edgePushReserve M s e) {edgePushClique hM s e} := by
  have hdeg (i : EdgePushLabel α M) :
      Pseudorandom.degree {edgePushClique hM s e} i ≤ 1 := by
    exact (card_filter_le _ _).trans (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain rfl := mem_singleton.mp hQ
    simp only [edgePushClique, card_map, card_powersetCard, hs]
    omega
  · intro Q _
    exact (card_le_card (inter_subset_right : Q ∩ {none} ⊆ {none})).trans (by simp)
  · intro Q _
    have he : ({none} : Finset (EdgePushLabel α M)) ∩ edgePushReserve M s e = ∅ := by
      simp
    rw [he]
    exact disjoint_empty_right Q
  · intro i _; exact (hdeg i).trans (by omega)
  · intro i _; exact (hdeg i).trans (by omega)
  · intro i _; exact (hdeg i).trans (by omega)

lemma edgePush_support_subset {M : ℕ} {s e : Finset α}
    (he : e ∈ s.powersetCard 2) {i : EdgePushLabel α M}
    (hi : i ∈ {none} ∪ edgePushReserve M s e) : edgePushSupport M e i ⊆ s := by
  cases i with
  | none => exact (mem_powersetCard.mp he).1
  | some x =>
    have hx : x.2 ∈ (s.powersetCard 2).erase e := by simpa using hi
    exact (mem_powersetCard.mp (mem_erase.mp hx).2).1

/-- Every reserve edge meets the completion pool if the original clique is
contained in the input pair and that pool. -/
lemma edgePushReserve_meets_pool {M : ℕ} {s e Y : Finset α}
    (he : e.card = 2) (hs : s ⊆ e ∪ Y) {i : EdgePushLabel α M}
    (hi : i ∈ edgePushReserve M s e) : ∃ v ∈ edgePushSupport M e i, v ∈ Y := by
  cases i with
  | none => exact False.elim (none_notMem_edgePushReserve M s e hi)
  | some x =>
    obtain ⟨hne, hx⟩ := mem_erase.mp (mem_edgePushReserve.mp hi)
    obtain ⟨hxsub, hxcard⟩ := mem_powersetCard.mp hx
    have hnot : ¬x.2 ⊆ e := by
      intro hsub
      exact hne (eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨v, hv, hve⟩ := not_subset.mp hnot
    exact ⟨v, hv, (mem_union.mp (hs (hxsub hv))).resolve_left hve⟩

end ExistenceOfSteinerSystems
