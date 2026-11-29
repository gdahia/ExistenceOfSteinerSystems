/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Existence
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Step
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.CyclicLoad
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Enumeration
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The finite star-refinement phase

All input edges meet an old pool. Refinement at the remaining centers moves
the remainder into the union of the old pool and a fresh cyclic pool. Both
reserve degree and refinement participation are bounded independently of the
number of centers and the sizes of their stars.

## Main statements

* `exists_star_refinement_phase`: the star phase keeps the original labels and confines the
  remainder to two pools, with uniformly bounded participation.
* `pairStarRefinementStep`: the star construction satisfies `PairStarRefinementStep`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

open Classical in
/-- The star phase preserves original labels and confines the remainder to
two pools, with a uniform bound on every label and vertex participation. -/
theorem exists_star_refinement_phase (k : ℕ) (hk : 3 ≤ k)
    (p : ι → Finset α) (X : Finset ι) (U W : Finset α)
    (hpair : ∀ e ∈ X, (p e).card = 2)
    (hmeet : ∀ e ∈ X, ∃ v ∈ p e, v ∈ U)
    (hUW : Disjoint U W) (hpool : 2 * (k - 1) ≤ W.card) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ),
    ∃ p' : (ι ⊕ κ) → Finset α, ∃ R Y : Finset (ι ⊕ κ),
    ∃ H : Finset (Finset (ι ⊕ κ)),
      (∀ i, p' (Sum.inl i) = p i) ∧
      (∀ e ∈ R, ∃ j, e = Sum.inr j) ∧
      IsLabeledPairRefinerWithRemainder k p' R (X.map Function.Embedding.inl) Y H ∧
      HasRefinementParticipation (starPhaseConstant k) R (X.map Function.Embedding.inl) Y H ∧
      (∀ e ∈ X.map Function.Embedding.inl ∪ R, (p' e).card = 2) ∧
      (∀ e ∈ R, p' e ⊆ X.biUnion p ∪ U ∪ W) ∧
      (∀ e ∈ Y, p' e ⊆ U ∪ W) ∧
      ∀ v, labeledPairDegree p' R v ≤
          starPhaseConstant k * (labeledPairDegree p X v + X.card / W.card + 1) ∧
        refinementVertexDegree p' H v ≤
          starPhaseConstant k * (labeledPairDegree p X v + X.card / W.card + 1) := by
  classical
  obtain ⟨s, m, c, input, old, B, hc, hp, hBX, hinput, hcover, hBdis,
    hBsupport, hcenter, hsum, hm, hold, hcX⟩ :=
    exists_star_phase_enumeration p X U W hpair hmeet
  have hW : 0 < W.card := by omega
  let g := starPhasePlacement hUW hW m (k - 1) old
  let b : α → ℕ := fun v => (k + 1) * (labeledPairDegree p X v + X.card / W.card + 1)
  have hload (v : α) : (∑ i, ∑ a ∈
      (univ : Finset (Option (MatchingTemplateVertex (m i) (k - 1)))).filter
        (starVertexMap (c i) (g i) · = v), starPhaseVertexWeight (m i) a) ≤ b v := by
    have h := starPhasePlacement_weighted_load_le hUW hW m (k - 1) old c
      (labeledPairDegree p X) X.card hsum (fun i => (hm i).le) hold v
    simpa only [show k - 1 + 2 = k + 1 by omega] using h
  have hp' (i : Fin s) (j : Fin (m i)) : p (input ⟨i, j⟩) = {c i, g i (Sum.inl j)} := hp i j
  obtain ⟨R, Y, H, hnew, href, hpart, hpairs, hsupport, hrem, hdegree⟩ :=
    exists_star_phase_of_load k (by omega) m p X B (U ∪ W) input c g hp'
      (starPhasePlacement_ne_center hUW hW m (k - 1) old c hc)
      (starPhasePlacement_injOn hUW hW m (k - 1) old hpool)
      (starPhasePlacement_mem hUW hW m (k - 1) old) hcX hBX hinput hcover hBdis
      hcenter hBsupport hpair b hload
  have hpart' := hpart.mono (starPhaseBaseConstant_le k)
  let κ := StarPhaseNewLabel m (k - 1) (Nat.lcm (k.choose 2) (k - 1))
  let : DecidableEq κ := Classical.decEq κ
  let p' : ι ⊕ κ → Finset α := starPhaseSupport p (fun i => starVertexMap (c i) (g i))
  refine ⟨κ, inferInstance, inferInstance, p', R, Y, H, fun _ => rfl, hnew, ?_, ?_, ?_, ?_,
    hrem, ?_⟩
  · convert href using 1
  · convert hpart' using 1
  · intro e he
    apply hpairs e
    simpa only [mem_union] using he
  · intro e he
    simpa only [union_assoc] using hsupport e he
  · intro v
    simpa only [b, starPhaseConstant, mul_assoc] using hdegree v

open Classical in
/-- The star construction satisfies the finite interface used by the
three-phase refinement-down theorem. -/
theorem pairStarRefinementStep (k : ℕ) (hk : 3 ≤ k) :
    PairStarRefinementStep k (starPhaseConstant k) := by
  classical
  intro α ι _ _ _ _ p X S U W hX hU hW hUW hpool hmeet
  obtain ⟨κ, hκ, hdec, p', R, Y, H, hext, hnew, href, hpart, hpair, hsupport,
    hrem, hdegree⟩ := exists_star_refinement_phase k hk p X U W
      (fun e he => (mem_powersetCard.mp (hX e he)).2) hmeet hUW hpool
  let := hκ
  let := hdec
  refine ⟨κ, hκ, hdec, p', R, Y, H, hext, ?_, href, hpart, ?_, hrem,
    fun v => (hdegree v).1⟩
  · intro i hi
    obtain ⟨j, hj⟩ := hnew _ hi
    cases hj
  · intro e he
    apply mem_powersetCard.mpr
    refine ⟨?_, hpair e he⟩
    rcases mem_union.mp he with heX | heR
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp heX
      change p' (Sum.inl i) ⊆ S
      rw [hext]
      exact (mem_powersetCard.mp (hX i hi)).1
    · intro v hv
      rcases mem_union.mp (hsupport e heR hv) with hvXU | hvW
      · rcases mem_union.mp hvXU with hvX | hvU
        · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvX
          exact (mem_powersetCard.mp (hX i hi)).1 hvi
        · exact hU hvU
      · exact hW hvW

end ExistenceOfSteinerSystems
