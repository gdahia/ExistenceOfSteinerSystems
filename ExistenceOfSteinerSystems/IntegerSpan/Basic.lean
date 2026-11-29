/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Sym
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integer combinations of clique vectors

The incidence vector of a clique has coefficient one on its edges and zero elsewhere.
The integer span of the clique vectors is a submodule over the integers. Alternating
four-cycles belong to this span after adjoining a common set of auxiliary vertices.

## Main definitions

* `edgeVector`: the incidence vector of a single edge, with zero value on loops.
* `cliqueVector`: the incidence vector of the complete graph on a finite vertex set.
* `cliqueSpan`: integer combinations of the incidence vectors of cliques of size `q`.

## Main statements

* `four_cycle_mem_cliqueSpan`: alternating four-cycles lie in the integer clique span.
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

private lemma cliqueVector_union_pair_mem_cliqueSpan {T : Finset α} {a b : α} {q : ℕ}
    (hcard : T.card + 2 = q) (hab : a ≠ b) (hT : Disjoint T {a, b}) :
    cliqueVector (T ∪ {a, b}) ∈ cliqueSpan α q := by
  apply cliqueVector_mem_cliqueSpan
  rwa [Finset.card_union_of_disjoint hT, Finset.card_pair hab]

/-- A common auxiliary set expresses an alternating four-cycle in the integer clique span. -/
private lemma four_cycle_mem_cliqueSpan_of_disjoint {T : Finset α} {a c i j : α} {q : ℕ}
    (hcard : T.card + 2 = q) (h : [a, c, i, j].Nodup)
    (hT : Disjoint T {a, c, i, j}) :
    edgeVector i j + edgeVector a c - edgeVector i a - edgeVector j c ∈ cliqueSpan α q := by
  rw [← cliqueVector_add_sub_sub_eq_four_cycle T h hT]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_false_eq_true, and_true, not_or] at h
  refine (cliqueSpan α q).sub_mem
    ((cliqueSpan α q).sub_mem ((cliqueSpan α q).add_mem ?_ ?_) ?_) ?_
  all_goals
    apply cliqueVector_union_pair_mem_cliqueSpan hcard (by grind)
    exact hT.mono_right (by grind)

/-- The vertex bound in the integer-span lemma supplies the auxiliary vertices. -/
lemma four_cycle_mem_cliqueSpan [Fintype α] {q : ℕ} (hq : 2 ≤ q)
    (hcard : q + 2 ≤ Fintype.card α) {a c i j : α} (h : [a, c, i, j].Nodup) :
    edgeVector i j + edgeVector a c - edgeVector i a - edgeVector j c ∈ cliqueSpan α q := by
  have hfour : ({a, c, i, j} : Finset α).card = 4 := by
    simpa using List.toFinset_card_of_nodup h
  have havailable : q - 2 ≤ ({a, c, i, j} : Finset α)ᶜ.card := by
    rw [Finset.card_compl, hfour]
    grind
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq havailable
  apply four_cycle_mem_cliqueSpan_of_disjoint (T := T) (by grind) h
  exact Finset.disjoint_left.mpr (fun x hx hxroot ↦ (Finset.mem_compl.mp (hT hx)) hxroot)

end SimpleGraph
