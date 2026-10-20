/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.OfFn

/-!
# Polynomial interpolation for uniform transversal designs
-/

@[expose] public section

namespace ExistenceOfDesigns.Uniform

open Finset Polynomial

variable {F ι : Type*} [Field F] [DecidableEq F]

/-- A polynomial with prescribed coefficient in degree `r` and arbitrary
coefficients in all smaller degrees. -/
noncomputable def transversalPolynomial (r : ℕ) (c : F) (a : Fin r → F) : F[X] :=
  Polynomial.ofFn r a + Polynomial.C c * Polynomial.X ^ r

lemma transversalPolynomial_degree_le (r : ℕ) (c : F) (a : Fin r → F) :
    (transversalPolynomial r c a).degree ≤ r :=
  degree_add_le_of_degree_le (ofFn_degree_lt a).le (degree_C_mul_X_pow_le r c)

@[simp] lemma transversalPolynomial_coeff (r : ℕ) (c : F) (a : Fin r → F) :
    (transversalPolynomial r c a).coeff r = c := by
  simp [transversalPolynomial]

@[simp] lemma transversalPolynomial_eval (r : ℕ) (c : F) (a : Fin r → F) (x : F) :
    (transversalPolynomial r c a).eval x = (Polynomial.ofFn r a).eval x + c * x ^ r := by
  simp [transversalPolynomial]

lemma ofFn_toFn_of_degree_lt {r : ℕ} {p : F[X]} (hp : p.degree < r) :
    Polynomial.ofFn r (Polynomial.toFn r p) = p := by
  by_cases hz : p = 0
  · simp [hz]
  · exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hz).mpr hp)

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Specifying values at `r` distinct nodes determines exactly one choice of
lower coefficients when the degree-`r` coefficient is fixed. -/
theorem existsUnique_transversal_interpolation {r : ℕ}
    (S : Finset ι) (hS : S.card = r) (x : ι → F) (hx : Set.InjOn x S)
    (y : ι → F) (c : F) :
    ∃! a : Fin r → F, ∀ i ∈ S, (transversalPolynomial r c a).eval (x i) = y i := by
  classical
  let p := Lagrange.interpolate S x (fun i => y i - c * (x i) ^ r)
  have hp : p.degree < r := hS ▸ Lagrange.degree_interpolate_lt _ hx
  have hrepr := ofFn_toFn_of_degree_lt hp
  refine ⟨Polynomial.toFn r p, ?_, ?_⟩
  · intro i hi
    rw [transversalPolynomial_eval, hrepr]
    have h := Lagrange.eval_interpolate_at_node (fun i => y i - c * (x i) ^ r) hx hi
    change p.eval (x i) = _ at h
    rw [h]
    ring
  · intro a ha
    apply Polynomial.injective_ofFn r
    rw [hrepr]
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hx
      (hS.symm ▸ Polynomial.ofFn_degree_lt a) (hS.symm ▸ hp)
    intro i hi
    have h := Lagrange.eval_interpolate_at_node (fun i => y i - c * (x i) ^ r) hx hi
    change p.eval (x i) = _ at h
    have ha' := ha i hi
    rw [transversalPolynomial_eval] at ha'
    rw [h]
    exact eq_sub_of_add_eq ha'

variable [Fintype ι]

/-- A polynomial graph chooses one vertex from each part. -/
noncomputable def transversalBlock (r : ℕ) (x : ι → F) (c : F) (a : Fin r → F) : Finset (ι × F) :=
  univ.image (fun i => (i, (transversalPolynomial r c a).eval (x i)))

lemma mem_transversalBlock (r : ℕ) (x : ι → F) (c : F) (a : Fin r → F) (v : ι × F) :
    v ∈ transversalBlock r x c a ↔ v.2 = (transversalPolynomial r c a).eval (x v.1) := by
  rcases v with ⟨i, y⟩
  simp [transversalBlock, eq_comm]

lemma transversalBlock_card (r : ℕ) (x : ι → F) (c : F) (a : Fin r → F) :
    (transversalBlock r x c a).card = Fintype.card ι := by
  rw [transversalBlock, card_image_of_injective]
  · exact card_univ
  · intro i j h
    exact congrArg Prod.fst h

lemma transversalBlock_part_injective (r : ℕ) (x : ι → F) (c : F) (a : Fin r → F) :
    Set.InjOn Prod.fst (transversalBlock r x c a : Set (ι × F)) := by
  intro u hu v hv hfirst
  apply Prod.ext hfirst
  change u ∈ transversalBlock r x c a at hu
  change v ∈ transversalBlock r x c a at hv
  rw [mem_transversalBlock] at hu hv
  rw [hu, hv, hfirst]

/-- Changing the highest coefficient gives block intersections of size at
most `r`, so at most one `r`-edge can occur in the intersection. -/
lemma transversalBlock_inter_card_le (r : ℕ) (x : ι ↪ F)
    (c c' : F) (a a' : Fin r → F) (hcc : c ≠ c') :
    ((transversalBlock r x c a) ∩ (transversalBlock r x c' a')).card ≤ r := by
  by_contra h
  let S := transversalBlock r x c a ∩ transversalBlock r x c' a'
  have hsize : r < S.card := by dsimp [S]; omega
  have hx : Set.InjOn (fun v : ι × F => x v.1) S := by
    intro u hu v hv huv
    exact transversalBlock_part_injective r x c a (mem_inter.mp hu).1
      (mem_inter.mp hv).1 (x.injective huv)
  have hp (d : F) (b : Fin r → F) : (transversalPolynomial r d b).degree < S.card :=
    (transversalPolynomial_degree_le r d b).trans_lt (WithBot.coe_lt_coe.mpr hsize)
  have heq : transversalPolynomial r c a = transversalPolynomial r c' a' := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hx (hp c a) (hp c' a')
    intro v hv
    obtain ⟨hv, hv'⟩ := mem_inter.mp hv
    exact ((mem_transversalBlock r x c a v).mp hv).symm.trans
      ((mem_transversalBlock r x c' a' v).mp hv')
  exact hcc (by simpa only [transversalPolynomial_coeff] using congrArg (fun p => p.coeff r) heq)

end ExistenceOfDesigns.Uniform
