/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.UniformIntegralBase
public import ExistenceOfSteinerSystems.UniformIntegralLink
public import ExistenceOfSteinerSystems.UniformIntegralDegree

/-! # The integral-design theorem by uniformity and vertex induction -/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α : Type*} [DecidableEq α]

/-- The weighted integral-design theorem, including uniformity zero for
the vertex-link induction. -/
theorem exists_integral_decomposition_weighted (r : ℕ) :
    ∀ (k : ℕ) (V : Finset α), r ≤ k → k + r ≤ V.card →
      ∀ f : Finset α → ℤ, IsIntegrallyDivisible V r k f →
        ∃ w : Finset α → ℤ,
          ∀ e ∈ V.powersetCard r, integralDegree V k w e = f e := by
  induction r with
  | zero =>
    intro k V hrk hn f hdiv
    obtain ⟨b, hb⟩ := powersetCard_nonempty.mpr (show k ≤ V.card by omega)
    refine ⟨Pi.single b (f ∅), ?_⟩
    intro e he
    have he0 : e = ∅ := by simpa using he
    subst e
    simp [integralDegree, Pi.single_apply, hb]
  | succ r ihr =>
    intro k
    cases k with
    | zero =>
      intro V h
      omega
    | succ k =>
      intro V
      induction V using Finset.strongInductionOn with
      | _ V ih =>
        intro hrk hn f hdiv
        by_cases hbase : V.card = (k + 1)+(r + 1)
        · simpa only [integralDegree] using
            exists_integral_clique_decomposition_base V (r + 1) (k + 1) hbase f hdiv
        have hne : V.Nonempty := card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        let W := V.erase v
        have hvW : v ∉ W := notMem_erase _ _
        have hVW : insert v W = V := insert_erase hv
        have hWcard : W.card = V.card - 1 := card_erase_of_mem hv
        have hlinkdiv : IsIntegrallyDivisible W r k (fun e => f (insert v e)) := by
          apply IsIntegrallyDivisible.link W hvW r k f
          simpa only [hVW] using hdiv
        obtain ⟨w₁, hw₁⟩ := ihr k W (by omega) (by omega) _ hlinkdiv
        let lift : Finset α → ℤ := fun b => if v ∈ b then w₁ (b.erase v) else 0
        let g : Finset α → ℤ := integralDegree V (k + 1) lift
        have hg (e : Finset α) (he : e ∈ W.powersetCard r) :
            g (insert v e) = f (insert v e) := by
          have hve : v ∉ e := fun h => hvW ((mem_powersetCard.mp he).1 h)
          dsimp [g, lift]
          rw [← hVW, integralDegree_lift W hvW, erase_insert hve]
          exact hw₁ e he
        have hz (e : Finset α) (he : e ∈ W.powersetCard r) :
            (f - g) (insert v e) = 0 := by
          simp only [Pi.sub_apply, hg e he, sub_self]
        have hresdiv : IsIntegrallyDivisible W (r + 1) (k + 1) (f - g) := by
          have hd := hdiv.sub (isIntegrallyDivisible_incidence V (r + 1) (k + 1) lift)
          intro s hs
          have hds := hd s hs
          change ((k + 1 - s.card).choose (r + 1 - s.card) : ℤ) ∣
            integralDegree V (r + 1) (f - g) s at hds
          rw [← hVW, integralDegree_insert_of_link_zero W hvW r (f - g) hz] at hds
          exact hds
        have hWV : W ⊂ V := erase_ssubset hv
        obtain ⟨w₀, hw₀⟩ := ih W hWV hrk (by omega) (f - g) hresdiv
        let ext : Finset α → ℤ := fun b => if v ∈ b then 0 else w₀ b
        have hext (e : Finset α) (he : e ∈ V.powersetCard (r + 1)) :
            integralDegree V (k + 1) ext e = (f - g) e := by
          rw [← hVW] at he ⊢
          exact integral_decomposition_extend_zero W hvW r k (f - g) w₀ hz hw₀ e he
        refine ⟨lift + ext, ?_⟩
        intro e he
        rw [integralDegree_add, hext e he]
        change g e + (f e - g e) = f e
        ring

end SteinerSystems.Uniform
