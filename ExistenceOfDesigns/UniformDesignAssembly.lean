/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformMultiplicityDivisibility

/-! # Exact finite assembly of a design after reserve completion -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

lemma multiplicityDegree_indicator {r : ℕ} {V : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ V.powersetCard r) (s : Finset α) :
    multiplicityDegree r V (fun e => if e ∈ E then 1 else 0) s = subsetDegree E s := by
  unfold multiplicityDegree subsetDegree
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext e
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hE h.1, h.2⟩, h.1⟩⟩

lemma isMultiplicityDivisible_indicator_iff {r k : ℕ} {V : Finset α}
    {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard r) :
    IsMultiplicityDivisible r k V (fun e => if e ∈ E then 1 else 0) ↔ IsDivisible r k E := by
  simp only [IsMultiplicityDivisible, IsDivisible, multiplicityDegree_indicator hE]

lemma IsMultiplicityDivisible.congr_on {r k : ℕ} {V : Finset α} {m m' : Finset α → ℕ}
    (h : IsMultiplicityDivisible r k V m) (heq : ∀ e ∈ V.powersetCard r, m e = m' e) :
    IsMultiplicityDivisible r k V m' := by
  intro s hs
  rw [← multiplicityDegree_congr heq]
  exact h s hs

lemma IsMultiplicityDivisible.add {r k : ℕ} {V : Finset α} {m u : Finset α → ℕ}
    (hm : IsMultiplicityDivisible r k V m) (hu : IsMultiplicityDivisible r k V u) :
    IsMultiplicityDivisible r k V (fun e => m e + u e) := by
  intro s hs
  change _ ∣ ∑ e ∈ (V.powersetCard r).filter (s ⊆ ·), (m e + u e)
  rw [sum_add_distrib]
  exact Nat.dvd_add (hm s hs) (hu s hs)

/-- The approximate packing and reserve completion leave precisely the absorber
and the unused reserve, one copy of each. -/
lemma reserve_completion_multiplicity_identity {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (A R U : Finset (Finset α)) (hAR : Disjoint A R) (hUR : U ⊆ R)
    (e : Finset α) (p q : ℕ)
    (hp : p ≤ ℓ - if e ∈ A ∪ R then 1 else 0)
    (hq : q = (ℓ - if e ∈ A ∪ R then 1 else 0) - p + if e ∈ U then 1 else 0) :
    p + q + (if e ∈ A then 1 else 0) + (if e ∈ R \ U then 1 else 0) = ℓ := by
  have hnot : ¬ (e ∈ A ∧ e ∈ R) := fun h => disjoint_left.mp hAR h.1 h.2
  have hU : e ∈ U → e ∈ R := fun h => hUR h
  by_cases ha : e ∈ A <;> by_cases hr : e ∈ R <;> by_cases hu : e ∈ U <;>
    simp only [mem_union, mem_sdiff, ha, hr, hu, true_or, false_or, and_true, and_false,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false] at hp hq ⊢ <;>
      first | exact False.elim (hnot ⟨ha, hr⟩) | exact False.elim (hr (hU hu)) | omega

/-- Divisibility of the complete multiplicity, the used blocks and the absorber
forces divisibility of the unused simple reserve. -/
theorem reserve_completion_leftover_divisible {r k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V : Finset α) (A R U P Q : Finset (Finset α))
    (hA : A ⊆ V.powersetCard r) (hR : R ⊆ V.powersetCard r)
    (hAR : Disjoint A R) (hUR : U ⊆ R)
    (hP : P ⊆ V.powersetCard k) (hQ : Q ⊆ V.powersetCard k)
    (hcomplete : IsMultiplicityDivisible r k V (fun _ => ℓ))
    (hAdiv : IsDivisible r k A)
    (husageP : ∀ e ∈ V.powersetCard r,
      subsetDegree P e ≤ ℓ - if e ∈ A ∪ R then 1 else 0)
    (husageQ : ∀ e ∈ V.powersetCard r,
      subsetDegree Q e = (ℓ - if e ∈ A ∪ R then 1 else 0) - subsetDegree P e +
        if e ∈ U then 1 else 0) : IsDivisible r k (R \ U) := by
  have hidentity (e) (he : e ∈ V.powersetCard r) :=
    reserve_completion_multiplicity_identity hℓ A R U hAR hUR e
      (subsetDegree P e) (subsetDegree Q e) (husageP e he) (husageQ e he)
  have hpacked := (isMultiplicityDivisible_block_usage r k V P hP).add
    (isMultiplicityDivisible_block_usage r k V Q hQ)
  have hrem := hcomplete.sub hpacked (by
    intro e he
    have hh := hidentity e he
    omega)
  have hAidiv := (isMultiplicityDivisible_indicator_iff hA).mpr hAdiv
  have hleft := hrem.sub hAidiv (by
    intro e he
    have hh := hidentity e he
    omega)
  apply (isMultiplicityDivisible_indicator_iff (sdiff_subset.trans hR)).mp
  apply hleft.congr_on
  intro e he
  have hh := hidentity e he
  omega

lemma subsetDegree_union_of_disjoint {P Q : Finset (Finset α)} (hPQ : Disjoint P Q)
    (e : Finset α) : subsetDegree (P ∪ Q) e = subsetDegree P e + subsetDegree Q e := by
  unfold subsetDegree
  rw [filter_union, card_union_of_disjoint (hPQ.mono (filter_subset _ _) (filter_subset _ _))]

/-- Three disjoint block families with the correct total incidence form an exact
design decomposition. -/
theorem multiplicityDecomposition_of_three_families {r k ℓ : ℕ} (V : Finset α)
    (P Q B : Finset (Finset α))
    (hP : P ⊆ V.powersetCard k) (hQ : Q ⊆ V.powersetCard k) (hB : B ⊆ V.powersetCard k)
    (hPQ : Disjoint P Q) (hPB : Disjoint P B) (hQB : Disjoint Q B)
    (hdegree : ∀ e ∈ V.powersetCard r,
      subsetDegree P e + subsetDegree Q e + subsetDegree B e = ℓ) :
    IsMultiplicityDecomposition r k V (fun _ => ℓ) (P ∪ Q ∪ B) := by
  refine ⟨union_subset (union_subset hP hQ) hB, ?_⟩
  intro e he
  rw [subsetDegree_union_of_disjoint (disjoint_union_left.mpr ⟨hPB, hQB⟩),
    subsetDegree_union_of_disjoint hPQ]
  exact hdegree e he

/-- An exact absorber decomposition completes the approximate and reserve block
families, provided the three block families are disjoint. -/
theorem reserve_completion_exact [Fintype α] {r k ℓ : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) (hℓ : 1 ≤ ℓ)
    (A R U P Q B : Finset (Finset α))
    (hAR : Disjoint A R) (hUR : U ⊆ R)
    (hP : P ⊆ univ.powersetCard k) (hQ : Q ⊆ univ.powersetCard k)
    (habs : IsDecomposition r k (A ∪ (R \ U)) B)
    (hPQ : Disjoint P Q) (hPB : Disjoint P B) (hQB : Disjoint Q B)
    (husageP : ∀ e ∈ univ.powersetCard r,
      subsetDegree P e ≤ ℓ - if e ∈ A ∪ R then 1 else 0)
    (husageQ : ∀ e ∈ univ.powersetCard r,
      subsetDegree Q e = (ℓ - if e ∈ A ∪ R then 1 else 0) - subsetDegree P e +
        if e ∈ U then 1 else 0) :
    IsMultiplicityDecomposition r k univ (fun _ => ℓ) (P ∪ Q ∪ B) := by
  apply multiplicityDecomposition_of_three_families univ P Q B hP hQ
    (fun b hb => mem_powersetCard.mpr ⟨subset_univ _, habs.1 b hb⟩) hPQ hPB hQB
  intro e he
  have hh := reserve_completion_multiplicity_identity hℓ A R U hAR hUR e
    (subsetDegree P e) (subsetDegree Q e) (husageP e he) (husageQ e he)
  rw [habs.block_degree hr hrk e (mem_powersetCard.mp he).2]
  have hn : ¬ (e ∈ A ∧ e ∈ R \ U) := fun h =>
    disjoint_left.mp hAR h.1 (mem_sdiff.mp h.2).1
  by_cases ha : e ∈ A <;> by_cases hl : e ∈ R \ U <;>
    simp only [mem_union, ha, hl, true_or, false_or, ite_true, ite_false] at hh ⊢ <;>
      first | exact False.elim (hn ⟨ha, hl⟩) | omega

end ExistenceOfDesigns.Uniform
