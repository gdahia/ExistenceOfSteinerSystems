/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq

/-!
# Balanced embeddings of finite requests

Place each request consecutively around a cyclic pool. Each request is embedded
injectively, and the number of requests using any pool vertex is bounded by
the average total load plus one.

## Main definitions

* `cyclicRequestMap`: consecutive placement around a cyclic pool, allowing long requests.
* `cyclicRequestEmbedding`: the cyclic placement of a request no longer than the pool, as an
  embedding.

## Main statements

* `cyclicRequestMap_load`: each pool vertex is used at most the average demand plus one times.
* `exists_balanced_request_embeddings`: a finite list of requests embeds with balanced load.
* `cyclicRequestMap_injOn_window`: a long request is injective on every window of at most one pool
  length.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

/-- Consecutive placement around a cyclic pool, allowing long requests. -/
@[expose] def cyclicRequestMap {m N : ℕ} (hN : 0 < N) (n : Fin m → ℕ)
    (i : Fin m) (v : Fin (n i)) : Fin N :=
  ⟨(finSigmaFinEquiv ⟨i, v⟩).val % N, Nat.mod_lt _ hN⟩

/-- Consecutive cyclic placement is injective within each request. -/
@[expose] def cyclicRequestEmbedding {m N : ℕ} (hN : 0 < N) (n : Fin m → ℕ)
    (hn : ∀ i, n i ≤ N) (i : Fin m) : Fin (n i) ↪ Fin N where
  toFun := cyclicRequestMap hN n i
  inj' := by
    intro v w h
    have hm := congrArg Fin.val h
    change (finSigmaFinEquiv ⟨i, v⟩).val % N = (finSigmaFinEquiv ⟨i, w⟩).val % N at hm
    simp only [finSigmaFinEquiv_apply] at hm
    apply Fin.ext
    exact (Nat.ModEq.add_left_cancel' _ hm).eq_of_lt_of_lt
      (v.isLt.trans_le (hn i)) (w.isLt.trans_le (hn i))

/-- The use of each pool vertex is bounded by total demand divided by pool size,
plus one. No independence or probabilistic hypotheses are needed. -/
theorem cyclicRequestMap_load {m N : ℕ} (hN : 0 < N) (n : Fin m → ℕ)
    (v : Fin N) :
    ((univ : Finset (Σ i, Fin (n i))).filter
      (fun x => cyclicRequestMap hN n x.1 x.2 = v)).card ≤
      (∑ i, n i) / N + 1 := by
  let f : (Σ i, Fin (n i)) → ℕ := fun x => (finSigmaFinEquiv x).val / N
  have hmap : ∀ x ∈ (univ : Finset (Σ i, Fin (n i))).filter
      (fun x => cyclicRequestMap hN n x.1 x.2 = v),
      f x ∈ range ((∑ i, n i) / N + 1) := by
    intro x _
    apply mem_range.mpr
    have h := Nat.div_le_div_right (finSigmaFinEquiv x).isLt.le (c := N)
    exact Nat.lt_succ_of_le h
  have hinj : Set.InjOn f ((univ : Finset (Σ i, Fin (n i))).filter
      (fun x => cyclicRequestMap hN n x.1 x.2 = v)) := by
    intro x hx y hy hxy
    have hxv := congrArg Fin.val (mem_filter.mp hx).2
    have hyv := congrArg Fin.val (mem_filter.mp hy).2
    change (finSigmaFinEquiv x).val % N = v.val at hxv
    change (finSigmaFinEquiv y).val % N = v.val at hyv
    apply finSigmaFinEquiv.injective
    apply Fin.ext
    have hxmod := Nat.div_add_mod (finSigmaFinEquiv x).val N
    have hymod := Nat.div_add_mod (finSigmaFinEquiv y).val N
    change (finSigmaFinEquiv x).val / N = (finSigmaFinEquiv y).val / N at hxy
    rw [hxy, hxv] at hxmod
    rw [hyv] at hymod
    exact hxmod.symm.trans hymod
  simpa only [card_range] using card_le_card_of_injOn f hmap hinj

/-- The injective-request specialization of the cyclic load bound. -/
theorem cyclicRequestEmbedding_load {m N : ℕ} (hN : 0 < N) (n : Fin m → ℕ)
    (hn : ∀ i, n i ≤ N) (v : Fin N) :
    ((univ : Finset (Σ i, Fin (n i))).filter
      (fun x => cyclicRequestEmbedding hN n hn x.1 x.2 = v)).card ≤
      (∑ i, n i) / N + 1 := cyclicRequestMap_load hN n v

/-- Simultaneous balanced injections of a finite list of requests. -/
theorem exists_balanced_request_embeddings {m N : ℕ} (hN : 0 < N) (n : Fin m → ℕ)
    (hn : ∀ i, n i ≤ N) :
    ∃ f : ∀ i, Fin (n i) ↪ Fin N, ∀ v,
      ((univ : Finset (Σ i, Fin (n i))).filter (fun x => f x.1 x.2 = v)).card ≤
        (∑ i, n i) / N + 1 :=
  ⟨cyclicRequestEmbedding hN n hn, cyclicRequestEmbedding_load hN n hn⟩

/-- Bounded contributions at each requested vertex remain bounded after the
balanced placement. -/
private theorem cyclicRequestEmbedding_weighted_load {m N : ℕ} (hN : 0 < N)
    (n : Fin m → ℕ) (hn : ∀ i, n i ≤ N) (w : (Σ i, Fin (n i)) → ℕ)
    (C : ℕ) (hw : ∀ x, w x ≤ C) (v : Fin N) :
    (∑ x : Σ i, Fin (n i),
      if cyclicRequestEmbedding hN n hn x.1 x.2 = v then w x else 0) ≤
        C * ((∑ i, n i) / N + 1) := by
  rw [← sum_filter]
  calc
    _ ≤ ∑ _x ∈ (univ : Finset (Σ i, Fin (n i))).filter
        (fun x => cyclicRequestEmbedding hN n hn x.1 x.2 = v), C :=
      sum_le_sum (fun x _ => hw x)
    _ = C * ((univ : Finset (Σ i, Fin (n i))).filter
        (fun x => cyclicRequestEmbedding hN n hn x.1 x.2 = v)).card := by
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left C (cyclicRequestEmbedding_load hN n hn v)

/-- Even a long request is mapped injectively on every window of at most one
pool length. This is enough for the two-bin matching windows. -/
theorem cyclicRequestMap_injOn_window {m N : ℕ} (hN : 0 < N)
    (n : Fin m → ℕ) (i : Fin m) (a : ℕ) :
    Set.InjOn (cyclicRequestMap hN n i)
      {v : Fin (n i) | a ≤ v.val ∧ v.val < a + N} := by
  intro v hv w hw h
  have hm := congrArg Fin.val h
  change (finSigmaFinEquiv ⟨i, v⟩).val % N = (finSigmaFinEquiv ⟨i, w⟩).val % N at hm
  simp only [finSigmaFinEquiv_apply] at hm
  have hm' : v.val % N = w.val % N := Nat.ModEq.add_left_cancel' _ hm
  apply Fin.ext
  exact Nat.mod_injOn_Ico a N (mem_Ico.mpr hv) (mem_Ico.mpr hw) hm'

end ExistenceOfSteinerSystems
