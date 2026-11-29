/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Construction
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Load
public import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Map
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.LocalStar.Existence
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Degrees
import ExistenceOfSteinerSystems.SparseAbsorber.Refiner.StarPhase.Participation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Existence of a star phase for a prescribed placement

## Main definitions

* `starPhaseConstant`: the star-phase bound, including the factor for combining components.

## Main statements

* `starPhaseConstant_le`: `starPhaseConstant k ≤ 2 ^ (7 * k)`.
* `exists_star_phase_of_load`: all local refiners are chosen and assembled.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- A uniform degree bound for a star-phase matching template. -/
private def starPhaseTemplateDegree (k : ℕ) : ℕ := 2 * 2 ^ (2 * (k - 1) + 1)

/-- A common bound for the local star-phase template parameters. -/
def starPhaseBaseConstant (k : ℕ) : ℕ :=
  max (max (k.choose 2) (starPhaseTemplateDegree k))
    (starPhaseTemplateDegree k * ((Nat.lcm (k.choose 2) (k - 1) + 1) * (k - 1)))

/-- The star-phase bound including the factor for combining local components. -/
@[expose] def starPhaseConstant (k : ℕ) : ℕ := starPhaseBaseConstant k * (k + 1)

open Classical in
lemma starPhaseBaseConstant_le (k : ℕ) : starPhaseBaseConstant k ≤ starPhaseConstant k := by
  classical
  unfold starPhaseConstant
  exact Nat.le_mul_of_pos_right _ (by omega)

open Classical in
private lemma starPhaseBaseConstant_pos (k : ℕ) : 0 < starPhaseBaseConstant k := by
  classical
  apply lt_of_lt_of_le (by unfold starPhaseTemplateDegree; positivity :
    0 < starPhaseTemplateDegree k)
  exact (le_max_right _ _).trans (le_max_left _ _)

open Classical in
private lemma starPhaseConstant_pos (k : ℕ) : 0 < starPhaseConstant k :=
  (starPhaseBaseConstant_pos k).trans_le (starPhaseBaseConstant_le k)

private lemma starPhaseBaseConstant_le_pow {k : ℕ} (hk : 3 ≤ k) :
    starPhaseBaseConstant k ≤ (2 ^ k) ^ 6 := by
  have hk₂ : k ^ 2 ≤ (2 ^ k) ^ 6 := by
    grw [← Nat.lt_two_pow_self.le]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlcm : Nat.lcm (k.choose 2) (k - 1) ≤ k ^ 3 := by
    grw [Nat.lcm_le_mul (Nat.choose_pos (by omega)) (by omega), Nat.choose_le_pow, Nat.sub_le]
    rw [← pow_succ]
  have hfactor : (Nat.lcm (k.choose 2) (k - 1) + 1) * (k - 1) ≤ (2 ^ k) ^ 4 := by
    grw [hlcm, ← Nat.lt_two_pow_self.le]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    simp only [Nat.add_sub_cancel]
    nlinarith [Nat.zero_le j]
  unfold starPhaseBaseConstant
  rw [starPhaseTemplateDegree, ← pow_succ', (by omega : 2 * (k - 1) + 1 + 1 = k * 2), pow_mul]
  refine max_le (max_le ((Nat.choose_le_pow k 2).trans hk₂) ?_) ?_
  · exact Nat.pow_le_pow_right (by positivity) (by omega)
  · grw [hfactor, ← pow_add]

/-- A crude bound on the star-phase constant. -/
lemma starPhaseConstant_le {k : ℕ} (hk : 3 ≤ k) : starPhaseConstant k ≤ 2 ^ (7 * k) := by
  unfold starPhaseConstant
  grw [starPhaseBaseConstant_le_pow hk]
  rw [mul_comm 7 k, pow_mul, pow_succ (2 ^ k) 6]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

open Classical in
/-- Choose and assemble all local refiners. Vertex degrees are controlled by
the weighted load of the supplied placements. -/
theorem exists_star_phase_of_load (k : ℕ) (hk : 2 ≤ k) {s : ℕ} (m : Fin s → ℕ)
    (p : ι → Finset α) (X B : Finset ι) (V : Finset α)
    (input : StarPhaseInput m ↪ ι) (c : Fin s → α)
    (g : ∀ i, MatchingTemplateVertex (m i) (k - 1) → α)
    (hp : ∀ i j, p (input ⟨i, j⟩) = {c i, g i (Sum.inl j)})
    (hc : ∀ i v, g i v ≠ c i)
    (hg : ∀ i j, Set.InjOn (g i) (matchingTemplateWindow (m i) (k - 1) j))
    (hgV : ∀ i v, g i v ∈ V) (hcX : ∀ i, c i ∈ X.biUnion p)
    (hB : B ⊆ X) (hinput : ∀ i, starPhaseInputFiber input i ⊆ X)
    (hcover : X = B ∪ univ.biUnion (starPhaseInputFiber input))
    (hBdis : Disjoint B (univ.biUnion (starPhaseInputFiber input)))
    (hcenter : ∀ i, X.filter (c i ∈ p ·) = starPhaseInputFiber input i)
    (hBsupport : ∀ e ∈ B, p e ⊆ V) (hpair : ∀ e ∈ X, (p e).card = 2)
    (b : α → ℕ)
    (hload : ∀ v, (∑ i, ∑ a ∈
      (univ : Finset (Option (MatchingTemplateVertex (m i) (k - 1)))).filter
        (starVertexMap (c i) (g i) · = v), starPhaseVertexWeight (m i) a) ≤ b v) :
    let M := Nat.lcm (k.choose 2) (k - 1)
    let p' := starPhaseSupport (M := M) p (fun i => starVertexMap (c i) (g i))
    ∃ R Y H,
      (∀ e ∈ R, ∃ j, e = Sum.inr j) ∧
      IsLabeledPairRefinerWithRemainder k p' R (X.map Function.Embedding.inl) Y H ∧
      HasRefinementParticipation (starPhaseBaseConstant k) R (X.map Function.Embedding.inl) Y H ∧
      (∀ e ∈ X.map Function.Embedding.inl ∪ R, (p' e).card = 2) ∧
      (∀ e ∈ R, p' e ⊆ X.biUnion p ∪ V) ∧
      (∀ e ∈ Y, p' e ⊆ V) ∧
      ∀ v, labeledPairDegree p' R v ≤ starPhaseBaseConstant k * b v ∧
        refinementVertexDegree p' H v ≤ starPhaseBaseConstant k * b v := by
  classical
  intro M p'
  let q := k - 1
  let D := starPhaseTemplateDegree k
  choose H J hH hX hD hwindow hJ hmatch hJcover hstar using
    (fun i : Fin s => exists_local_star_refiner k (m i) hk)
  have hD' : ∀ i v, degree (H i) v ≤ D := hD
  have hcard : ∀ i, (H i).card ≤ m i * D := by
    intro i
    exact (matchingTemplate_card_le (hH i) (hwindow i)).trans
      (Nat.mul_le_mul_left _ (by dsimp [D, starPhaseTemplateDegree]; omega))
  have hgi : ∀ i T, T ∈ H i → Set.InjOn (g i) T := by
    intro i T hT
    obtain ⟨j, _, hj⟩ := hwindow i T hT
    exact (hg i j).mono hj
  have hlocal := starPhaseLocalRefiner p input c g hp hc H J hJ hwindow hg hstar
  let R := univ.biUnion (starPhaseLocalReserve (M := M) input H J)
  let Y := B.map (Function.Embedding.inl : ι ↪ ι ⊕ StarPhaseNewLabel m q M) ∪
    univ.biUnion (starPhaseLocalRemainder (M := M) input H J)
  let F := univ.biUnion (starPhaseLocalFamily (M := M) input H)
  have href : IsLabeledPairRefinerWithRemainder k p' R (X.map Function.Embedding.inl) Y F :=
    starPhase_isRefiner p input c g H J X B hB hinput hcover.le hcenter hJcover hlocal
  have hpart : HasRefinementParticipation (starPhaseBaseConstant k) R
      (X.map Function.Embedding.inl) Y F := by
    apply (starPhase_participation input H J X B hcover hBdis hJcover
      (starPhaseLocalParticipation hk input H J hH hX hD')
      (fun i => (hlocal i).subset)).mono
    exact le_max_left _ _
  refine ⟨R, Y, F, ?_, href, hpart, ?_, ?_, ?_, ?_⟩
  · intro e he
    cases e with
    | inl e =>
      obtain ⟨i, _, hei⟩ := mem_biUnion.mp he
      exact False.elim (disjoint_left.mp
        (starPhaseReserve_disjoint_old input H J hJcover i {e}) hei
        (mem_map.mpr ⟨e, mem_singleton_self _, rfl⟩))
    | inr e => exact ⟨e, rfl⟩
  · intro e he
    rcases mem_union.mp he with heX | heR
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp heX
      exact hpair x hx
    · obtain ⟨i, _, hei⟩ := mem_biUnion.mp heR
      exact starPhaseLocalReserve_pair_support p input c g hp hc H J hJ hgi i hei
  · intro e he v hv
    obtain ⟨i, _, hei⟩ := mem_biUnion.mp he
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hei
    dsimp [p'] at hv
    rw [starPhaseSupport_labelMap p (fun i => starVertexMap (c i) (g i)) input hp] at hv
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    cases w with
    | none => exact mem_union_left _ (hcX i)
    | some w => exact mem_union_right _ (hgV i w)
  · intro e he
    rcases mem_union.mp he with heB | heY
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp heB
      exact hBsupport x hx
    · obtain ⟨i, _, hei⟩ := mem_biUnion.mp heY
      exact starPhaseLocalRemainder_support p input c g hp H J V hgV i hei
  · intro v
    have hDC : D ≤ starPhaseBaseConstant k :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hAC : D * ((M + 1) * q) ≤ starPhaseBaseConstant k := le_max_right _ _
    constructor
    · calc
        labeledPairDegree p' R v ≤ ∑ i, labeledPairDegree p'
            (starPhaseLocalReserve (M := M) input H J i) v :=
          labeledPairDegree_biUnion_le _ _ _ _
        _ ≤ ∑ i, (D * ((M + 1) * q)) *
            ∑ a ∈ (univ : Finset (Option (MatchingTemplateVertex (m i) q))).filter
              (starVertexMap (c i) (g i) · = v), starPhaseVertexWeight (m i) a :=
          sum_le_sum (fun i _ => starPhaseLocalReserve_degree p input c g hp hc H J
            hH hJ hgi D hD' hcard i v)
        _ ≤ starPhaseBaseConstant k * b v := by
          rw [← mul_sum]
          exact Nat.mul_le_mul hAC (hload v)
    · calc
        refinementVertexDegree p' F v ≤ ∑ i, refinementVertexDegree p'
            (starPhaseLocalFamily (M := M) input H i) v :=
          refinementVertexDegree_biUnion_le _ _ _ _
        _ ≤ ∑ i, D *
            ∑ a ∈ (univ : Finset (Option (MatchingTemplateVertex (m i) q))).filter
              (starVertexMap (c i) (g i) · = v), starPhaseVertexWeight (m i) a :=
          sum_le_sum (fun i _ => starPhaseLocalFamily_degree p input c g hp H D hD' hcard i v)
        _ ≤ starPhaseBaseConstant k * b v := by
          rw [← mul_sum]
          exact Nat.mul_le_mul hDC (hload v)

end ExistenceOfSteinerSystems
