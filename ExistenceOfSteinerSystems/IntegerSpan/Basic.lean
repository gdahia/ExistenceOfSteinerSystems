/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integer combinations of clique vectors

The incidence vector of a clique has coefficient one on its edges and zero elsewhere.
The integer span of the clique vectors is a submodule over the integers. A bounded clique
combination also records the total absolute value of its coefficients. An alternating four-cycle
is a combination of four signed cliques sharing a common set of auxiliary vertices.

## Main definitions

* `edgeVector`: the incidence vector of a single edge, with zero value on loops.
* `cliqueVector`: the incidence vector of the complete graph on a finite vertex set.
* `cliqueSpan`: integer combinations of the incidence vectors of cliques of size `q`.
* `HasBoundedCliqueCombination`: an integer combination of cliques of size `q` whose coefficients
  have absolute values summing to at most `M`.

## Main statements

* `HasBoundedCliqueCombination.mem_cliqueSpan`: bounded clique combinations lie in the integer
  clique span.
* `hasBoundedCliqueCombination_four_cycle`: an alternating four-cycle is a combination of four
  signed cliques.
-/

public section

namespace SimpleGraph

variable {α : Type*} [DecidableEq α]

/-- The incidence vector of a single edge, with zero value on loops. -/
@[expose]
def edgeVector (a b : α) (e : Sym2 α) : ℤ :=
  if e = s(a, b) ∧ a ≠ b then 1 else 0

/-- The incidence vector of the complete graph on a finite vertex set. -/
@[expose]
def cliqueVector (s : Finset α) (e : Sym2 α) : ℤ :=
  if e ∈ s.sym2 ∧ ¬e.IsDiag then 1 else 0

/-- Integer combinations of the incidence vectors of cliques of size `q`. -/
@[expose] def cliqueSpan (α : Type*) [DecidableEq α] (q : ℕ) : Submodule ℤ (Sym2 α → ℤ) :=
  Submodule.span ℤ {w | ∃ s : Finset α, s.card = q ∧ cliqueVector s = w}

lemma cliqueVector_mem_cliqueSpan {s : Finset α} {q : ℕ} (hs : s.card = q) :
    cliqueVector s ∈ cliqueSpan α q :=
  Submodule.subset_span ⟨s, hs, rfl⟩

/-- Every clique incidence vector vanishes on diagonal pairs. -/
@[simp] lemma cliqueVector_diag (s : Finset α) (a : α) : cliqueVector s s(a, a) = 0 := by
  simp [cliqueVector]

/-- Adding a vertex adds precisely the edges from that vertex to the old clique. -/
lemma cliqueVector_insert {T : Finset α} {a : α} (ha : a ∉ T) :
    cliqueVector (insert a T) = cliqueVector T + ∑ b ∈ T, edgeVector a b := by
  funext e
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hx : x = a
    · subst x
      by_cases hy : y = a
      · subst y
        simp [cliqueVector, edgeVector, Sym2.mk_isDiag_iff]
      · simp [cliqueVector, edgeVector, Sym2.mk_isDiag_iff, ha, hy, Ne.symm hy, ite_and]
    · by_cases hy : y = a
      · subst y
        simp [cliqueVector, edgeVector, Sym2.mk_isDiag_iff, ha, hx, Ne.symm hx, ite_and]
      · simp [cliqueVector, edgeVector, Sym2.mk_isDiag_iff,
          hx, hy]

/-- Adding two vertices adds their mutual edge and their edges to the old clique. -/
private lemma cliqueVector_union_pair {T : Finset α} {a b : α}
    (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    cliqueVector (T ∪ {a, b}) = cliqueVector T +
      (∑ x ∈ T, edgeVector a x) + (∑ x ∈ T, edgeVector b x) + edgeVector a b := by
  rw [Finset.union_insert, Finset.union_singleton,
    cliqueVector_insert (by simp [ha, hab]), cliqueVector_insert hb,
    Finset.sum_insert hb]
  abel

/-- Four clique vectors cancel to an alternating four-cycle. -/
private lemma cliqueVector_add_sub_sub_eq_four_cycle (T : Finset α) {a c i j : α}
    (h : [a, c, i, j].Nodup) (hT : Disjoint T {a, c, i, j}) :
    cliqueVector (T ∪ {i, j}) + cliqueVector (T ∪ {a, c}) -
        cliqueVector (T ∪ {i, a}) - cliqueVector (T ∪ {j, c}) =
      edgeVector i j + edgeVector a c - edgeVector i a - edgeVector j c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_false_eq_true, and_true, not_or] at h
  simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right] at hT
  obtain ⟨ha, hc, hi, hj⟩ := hT
  rw [cliqueVector_union_pair hi hj (by grind), cliqueVector_union_pair ha hc (by grind),
    cliqueVector_union_pair hi ha (by grind), cliqueVector_union_pair hj hc (by grind)]
  abel

variable [Fintype α]

/-- An integer combination of cliques of size `q` whose coefficients have absolute values summing
to at most `M`. -/
@[expose] def HasBoundedCliqueCombination (q M : ℕ) (w : Sym2 α → ℤ) : Prop :=
  ∃ c : Finset α → ℤ, (∀ s, c s ≠ 0 → s.card = q) ∧ ∑ s, (c s).natAbs ≤ M ∧
    ∑ s, c s • cliqueVector s = w

namespace HasBoundedCliqueCombination

variable {q M M' : ℕ} {w z : Sym2 α → ℤ}

lemma zero (q M : ℕ) : HasBoundedCliqueCombination q M (0 : Sym2 α → ℤ) :=
  ⟨0, by simp, by simp, by simp⟩

lemma mono (h : HasBoundedCliqueCombination q M w) (hM : M ≤ M') :
    HasBoundedCliqueCombination q M' w := by
  obtain ⟨c, hc, hcM, rfl⟩ := h
  exact ⟨c, hc, hcM.trans hM, rfl⟩

lemma add (hw : HasBoundedCliqueCombination q M w) (hz : HasBoundedCliqueCombination q M' z) :
    HasBoundedCliqueCombination q (M + M') (w + z) := by
  obtain ⟨c, hc, hcM, rfl⟩ := hw
  obtain ⟨d, hd, hdM, rfl⟩ := hz
  refine ⟨c + d, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hcs : c s = 0
    · exact hd s (by simpa [hcs] using hs)
    · exact hc s hcs
  · simp only [Pi.add_apply]
    grw [Finset.sum_le_sum (fun s _ ↦ Int.natAbs_add_le (c s) (d s)), Finset.sum_add_distrib,
      hcM, hdM]
  · simp [add_smul, Finset.sum_add_distrib]

lemma smul (hw : HasBoundedCliqueCombination q M w) (m : ℤ) :
    HasBoundedCliqueCombination q (m.natAbs * M) (m • w) := by
  obtain ⟨c, hc, hcM, rfl⟩ := hw
  refine ⟨m • c, ?_, ?_, ?_⟩
  · intro s hs
    exact hc s (right_ne_zero_of_mul hs)
  · simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hcM
  · simp [Finset.mul_sum, mul_assoc]

lemma neg (hw : HasBoundedCliqueCombination q M w) : HasBoundedCliqueCombination q M (-w) := by
  simpa using hw.smul (-1)

lemma sub (hw : HasBoundedCliqueCombination q M w) (hz : HasBoundedCliqueCombination q M' z) :
    HasBoundedCliqueCombination q (M + M') (w - z) := by
  simpa [sub_eq_add_neg] using hw.add hz.neg

lemma sum {ι : Type*} (s : Finset ι) {M : ι → ℕ} {w : ι → Sym2 α → ℤ}
    (h : ∀ i ∈ s, HasBoundedCliqueCombination q (M i) (w i)) :
    HasBoundedCliqueCombination q (∑ i ∈ s, M i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (α := α) q 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

lemma mem_cliqueSpan (h : HasBoundedCliqueCombination q M w) : w ∈ cliqueSpan α q := by
  obtain ⟨c, hc, -, rfl⟩ := h
  apply Submodule.sum_mem
  intro s _
  by_cases hs : c s = 0
  · simp [hs]
  · exact Submodule.smul_mem _ _ (cliqueVector_mem_cliqueSpan (hc s hs))

end HasBoundedCliqueCombination

lemma hasBoundedCliqueCombination_cliqueVector {s : Finset α} {q : ℕ} (hs : s.card = q) :
    HasBoundedCliqueCombination q 1 (cliqueVector s) := by
  refine ⟨Pi.single s 1, ?_, ?_, ?_⟩
  · intro t ht
    rw [Pi.single_apply] at ht
    grind
  · simp [Pi.single_apply, apply_ite]
  · simp [Pi.single_apply]

private lemma hasBoundedCliqueCombination_cliqueVector_union_pair {T : Finset α} {a b : α}
    {q : ℕ} (hcard : T.card + 2 = q) (hab : a ≠ b) (hT : Disjoint T {a, b}) :
    HasBoundedCliqueCombination q 1 (cliqueVector (T ∪ {a, b})) := by
  apply hasBoundedCliqueCombination_cliqueVector
  rwa [Finset.card_union_of_disjoint hT, Finset.card_pair hab]

/-- The vertex bound supplies a common auxiliary set, which expresses an alternating four-cycle by
four signed cliques. -/
lemma hasBoundedCliqueCombination_four_cycle {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) {a c i j : α} (h : [a, c, i, j].Nodup) :
    HasBoundedCliqueCombination q 4
      (edgeVector i j + edgeVector a c - edgeVector i a - edgeVector j c) := by
  have hfour : ({a, c, i, j} : Finset α).card = 4 := by
    simpa using List.toFinset_card_of_nodup h
  have havailable : q - 2 ≤ ({a, c, i, j} : Finset α)ᶜ.card := by
    rw [Finset.card_compl, hfour]
    grind
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq havailable
  have hT : Disjoint T {a, c, i, j} :=
    Finset.disjoint_left.mpr (fun x hx hxroot ↦ (Finset.mem_compl.mp (hTsub hx)) hxroot)
  rw [← cliqueVector_add_sub_sub_eq_four_cycle T h hT]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_false_eq_true, and_true, not_or] at h
  refine ((HasBoundedCliqueCombination.add (M := 1) (M' := 1) ?_ ?_).sub (M' := 1) ?_).sub
    (M' := 1) ?_
  all_goals
    apply hasBoundedCliqueCombination_cliqueVector_union_pair (by grind) (by grind)
    exact hT.mono_right (by grind)

end SimpleGraph
