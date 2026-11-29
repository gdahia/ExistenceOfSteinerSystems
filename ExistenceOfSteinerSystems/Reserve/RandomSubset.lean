/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.FiniteProductSpace.UniformColoring
public import ExistenceOfSteinerSystems.Hypergraph.Basic
meta import Lean.Meta.Tactic.NormCast
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Simultaneously preserving counts in a random subset

The concentration theorem of `ExistenceOfSteinerSystems.FiniteProductSpace.UniformColoring`
applies to the number of edges of a uniform hypergraph contained in a random color class.
A union bound makes the estimates hold for a finite family simultaneously.
This supplies the probabilistic ingredient for choosing a clique reserve.

## Main definitions

* `singletonFamily`: singleton hyperedges encoding the size of an intersection with a random
  subset.

## Main statements

* `exists_subset_preserving_uniform_counts`: a subset preserving the expected counts of a family
  of uniform hypergraphs, when the concentration bounds sum to less than one.
* `exists_subset_preserving_two_uniform_counts`: the same for two uniform families.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset Pseudorandom

variable {γ : Type*} [DecidableEq γ]

/-- Singleton hyperedges encode the size of an intersection with a random subset. -/
def singletonFamily (S : Finset γ) : Finset (Finset γ) := S.image (fun x => {x})

lemma singletonFamily_card (S : Finset γ) : (singletonFamily S).card = S.card :=
  card_image_of_injective _ Finset.singleton_injective

lemma singletonFamily_uniform (S : Finset γ) : IsUniform (singletonFamily S) 1 := by
  rintro e he
  obtain ⟨v, _, rfl⟩ := mem_image.mp he
  exact card_singleton v

lemma singletonFamily_subset {S V : Finset γ} (hS : S ⊆ V)
    {e : Finset γ} (he : e ∈ singletonFamily S) : e ⊆ V := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp he
  exact singleton_subset_iff.mpr (hS hv)

lemma singletonFamily_degree (S : Finset γ) (v : γ) :
    degree (singletonFamily S) v = if v ∈ S then 1 else 0 := by
  unfold degree singletonFamily
  rw [filter_image, card_image_of_injective _ Finset.singleton_injective]
  simp only [mem_singleton]
  have hf : S.filter (fun x => v = x) = if v ∈ S then {v} else ∅ := by
    split_ifs with hv
    · ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h => h.2.symm
      · rintro rfl
        exact ⟨hv, rfl⟩
    · apply filter_eq_empty_iff.mpr
      intro x hx h
      exact hv (h.symm ▸ hx)
  rw [hf]
  split_ifs <;> simp

lemma singletonFamily_filter_card (S R : Finset γ) :
    ((singletonFamily S).filter (· ⊆ R)).card = (S ∩ R).card := by
  unfold singletonFamily
  rw [filter_image, card_image_of_injective _ Finset.singleton_injective]
  congr 1
  ext v
  simp

variable {β ι : Type*} [Finite β] [DecidableEq β] [Fintype ι]

/-- A subset of `V` simultaneously preserves the expected counts of a family
of uniform hypergraphs, provided the sum of the concentration bounds is below one. -/
theorem exists_subset_preserving_uniform_counts
    (V : Finset β) (m : ℕ) (hm : 0 < m)
    (H : ι → Finset (Finset β)) (r : ι → ℕ) (D t : ι → ℝ)
    (hV : ∀ i, ∀ e ∈ H i, e ⊆ V) (huni : ∀ i, IsUniform (H i) (r i))
    (hD : ∀ i, 0 < D i) (hdeg : ∀ i v, (degree (H i) v : ℝ) ≤ D i)
    (ht : ∀ i, 0 < t i)
    (hprob : (∑ i, 2 * Real.exp (-(t i ^ 2 /
        (2 * (D i * ((H i).card * (r i : ℝ)) / m + D i * t i))))) < 1) :
    ∃ R ⊆ V, ∀ i,
      |(((H i).filter (· ⊆ R)).card : ℝ) - (H i).card * (1 / (m : ℝ)) ^ r i| < t i := by
  classical
  let _ := Fintype.ofFinite β
  let a : Fin m := ⟨0, hm⟩
  let f : ι → (β → Fin m) → ℝ := fun i => cyl (H i) (fun _ => 1) id a
  let μ : ι → ℝ := fun i => (H i).card * (1 / (m : ℝ)) ^ r i
  let B : ι → ℝ := fun i => Real.exp (-(t i ^ 2 /
    (2 * (D i * ((H i).card * (r i : ℝ)) / m + D i * t i))))
  have hP := unif_isPMF (ι := β) m hm
  have hmean : ∀ i, pE (unif β m) (f i) = μ i := by
    intro i
    rw [cyl_pE hm]
    calc
      _ = ∑ _e ∈ H i, (1 / (m : ℝ)) ^ r i := by
        apply sum_congr rfl
        intro e he
        simp only [id_eq, huni i e he, one_mul]
      _ = _ := by simp [μ]
  have hgap : ∀ i v, cylGap (H i) (fun _ => 1) id v ≤ D i := by
    intro i v
    simpa [cylGap, degree] using hdeg i v
  have hmass : ∀ i, (∑ e ∈ H i, (1 : ℝ) * (id e).card) ≤
      (H i).card * (r i : ℝ) := by
    intro i
    have heq : (∑ e ∈ H i, (1 : ℝ) * (id e).card) =
        ∑ _e ∈ H i, (r i : ℝ) := by
      apply sum_congr rfl
      intro e he
      simp only [id_eq, huni i e he, one_mul]
    rw [heq]
    simp
  have hbad : ∀ i, pProb (unif β m) (fun ω => t i ≤ |f i ω - μ i|) ≤ 2 * B i := by
    intro i
    have hu := cyl_upper hm (H i) (fun _ => 1) (by intros; norm_num)
      id a (D i) ((H i).card * (r i : ℝ)) (hD i) (hgap i) (hmass i) (t i) (ht i)
    have hl := cyl_lower hm (H i) (fun _ => 1) (by intros; norm_num)
      id a (D i) ((H i).card * (r i : ℝ)) (hD i) (hgap i) (hmass i) (t i) (ht i)
    change pProb (unif β m) (fun ω => t i ≤ f i ω - pE (unif β m) (f i)) ≤ B i at hu
    change pProb (unif β m) (fun ω => t i ≤ pE (unif β m) (f i) - f i ω) ≤ B i at hl
    rw [hmean] at hu hl
    have hsub := pProb_mono hP (S := fun ω => t i ≤ |f i ω - μ i|)
      (T := fun ω => t i ≤ f i ω - μ i ∨ t i ≤ μ i - f i ω) (by
        intro ω hω
        by_cases h : 0 ≤ f i ω - μ i
        · exact Or.inl (by simpa only [abs_of_nonneg h] using hω)
        · right
          rw [abs_of_neg (lt_of_not_ge h)] at hω
          linarith)
    have hunion := pProb_or_le hP (fun ω => t i ≤ f i ω - μ i)
      (fun ω => t i ≤ μ i - f i ω)
    exact hsub.trans (hunion.trans (by linarith))
  have hall : pProb (unif β m) (fun ω => ∃ i, t i ≤ |f i ω - μ i|) < 1 := by
    have h := pProb_exists_le hP (univ : Finset ι) (fun i ω => t i ≤ |f i ω - μ i|)
    simp only [mem_univ, true_and] at h
    exact (h.trans (sum_le_sum (fun i _ => hbad i))).trans_lt hprob
  obtain ⟨ω, _, hω⟩ := exists_of_pProb_lt_one hP hall
  let R := V.filter (fun v => ω v = a)
  refine ⟨R, filter_subset _ _, ?_⟩
  intro i
  have hgood : |f i ω - μ i| < t i := lt_of_not_ge (fun hi => hω ⟨i, hi⟩)
  have hcount : f i ω = (((H i).filter (· ⊆ R)).card : ℝ) := by
    unfold f cyl
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    have hequiv : (∀ v ∈ e, ω v = a) ↔ e ⊆ R := by
      constructor
      · intro hc v hv
        exact mem_filter.mpr ⟨hV i e he hv, hc v hv⟩
      · intro hc v hv
        exact (mem_filter.mp (hc hv)).2
    simp only [id_eq, one_mul, hequiv]
    split_ifs <;> norm_num
  simpa only [hcount] using hgood

variable {κ : Type*} [Fintype κ]

/-- Apply the count-preservation theorem to two uniform families with separate error bounds.
Keeping the disjoint-union bookkeeping here leaves applications with ordinary finite families. -/
theorem exists_subset_preserving_two_uniform_counts
    (V : Finset β) (m : ℕ) (hm : 0 < m)
    (A : ι → Finset (Finset β)) (B : κ → Finset (Finset β))
    (rA rB NA NB : ℕ) (DA DB tA tB : ℝ)
    (hVA : ∀ i, ∀ e ∈ A i, e ⊆ V) (hVB : ∀ i, ∀ e ∈ B i, e ⊆ V)
    (huniA : ∀ i, IsUniform (A i) rA) (huniB : ∀ i, IsUniform (B i) rB)
    (hcardA : ∀ i, (A i).card = NA) (hcardB : ∀ i, (B i).card = NB)
    (hDA : 0 < DA) (hDB : 0 < DB)
    (hdegA : ∀ i v, (degree (A i) v : ℝ) ≤ DA)
    (hdegB : ∀ i v, (degree (B i) v : ℝ) ≤ DB)
    (htA : 0 < tA) (htB : 0 < tB)
    (hprob : (Fintype.card ι : ℝ) *
        (2 * Real.exp (-(tA ^ 2 / (2 * (DA * (NA * (rA : ℝ)) / m + DA * tA))))) +
      (Fintype.card κ : ℝ) *
        (2 * Real.exp (-(tB ^ 2 / (2 * (DB * (NB * (rB : ℝ)) / m + DB * tB))))) < 1) :
    ∃ R ⊆ V,
      (∀ i, |(((A i).filter (· ⊆ R)).card : ℝ) - NA * (1 / (m : ℝ)) ^ rA| < tA) ∧
      (∀ i, |(((B i).filter (· ⊆ R)).card : ℝ) - NB * (1 / (m : ℝ)) ^ rB| < tB) := by
  classical
  let H : ι ⊕ κ → Finset (Finset β) := Sum.elim A B
  let sizes : ι ⊕ κ → ℕ := Sum.elim (fun _ => rA) (fun _ => rB)
  let bounds : ι ⊕ κ → ℝ := Sum.elim (fun _ => DA) (fun _ => DB)
  let errors : ι ⊕ κ → ℝ := Sum.elim (fun _ => tA) (fun _ => tB)
  have hV : ∀ i, ∀ e ∈ H i, e ⊆ V := by
    rintro (i | i)
    · exact hVA i
    · exact hVB i
  have huni : ∀ i, IsUniform (H i) (sizes i) := by
    rintro (i | i)
    · exact huniA i
    · exact huniB i
  have hD : ∀ i, 0 < bounds i := by
    rintro (i | i)
    · exact hDA
    · exact hDB
  have hdeg : ∀ i v, (degree (H i) v : ℝ) ≤ bounds i := by
    rintro (i | i)
    · exact hdegA i
    · exact hdegB i
  have ht : ∀ i, 0 < errors i := by
    rintro (i | i)
    · exact htA
    · exact htB
  have hp : (∑ i, 2 * Real.exp (-(errors i ^ 2 /
      (2 * (bounds i * ((H i).card * (sizes i : ℝ)) / m +
        bounds i * errors i))))) < 1 := by
    simpa only [H, sizes, bounds, errors, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, hcardA, hcardB, sum_const, card_univ, nsmul_eq_mul]
      using hprob
  obtain ⟨R, hRV, hR⟩ :=
    exists_subset_preserving_uniform_counts V m hm H sizes bounds errors hV huni hD hdeg ht hp
  refine ⟨R, hRV, ?_, ?_⟩
  · intro i
    simpa only [H, sizes, errors, Sum.elim_inl, hcardA] using hR (.inl i)
  · intro i
    simpa only [H, sizes, errors, Sum.elim_inr, hcardB] using hR (.inr i)

end ExistenceOfSteinerSystems
