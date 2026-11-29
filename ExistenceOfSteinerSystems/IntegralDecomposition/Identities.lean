/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.PairDecomposition.Divisibility
import ExistenceOfSteinerSystems.Hypergraph.CliqueOverlap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The integral pair-design lattice: additive identities

The argument uses four-clique trades and the vertex-degree and edge-count
homomorphisms. All additive identities work in an arbitrary abelian group,
including the quotient by the integral clique lattice.

## Main statements

* `divisible_sum_eq_zero`: every divisible graph vanishes under every additive invariant that
  vanishes on all cliques of the required size.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α G : Type*} [DecidableEq α] [AddCommGroup G]

private lemma sum_pairs_insert (g : Finset α → G) {a : α} {S : Finset α}
    (ha : a ∉ S) :
    (∑ e ∈ (insert a S).powersetCard 2, g e) =
      (∑ e ∈ S.powersetCard 2, g e) + ∑ b ∈ S, g {a, b} := by
  rw [powersetCard_succ_insert ha 1]
  have hd : Disjoint (S.powersetCard 2) ((S.powersetCard 1).image (insert a)) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hf
    exact ha ((mem_powersetCard.mp he).1 (mem_insert_self _ _))
  rw [sum_union hd, powersetCard_one, map_eq_image, image_image]
  congr 1
  apply sum_image
  intro b hb c hc heq
  change ({a, b} : Finset α) = {a, c} at heq
  have hbc : b ∈ ({a, c} : Finset α) := heq ▸ (by simp)
  simp only [mem_insert, mem_singleton] at hbc
  exact hbc.resolve_left (fun h => ha (h ▸ hb))

private lemma sum_pairs_insert_insert (g : Finset α → G) {a b : α} {S : Finset α}
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    (∑ e ∈ (insert a (insert b S)).powersetCard 2, g e) =
      (∑ e ∈ S.powersetCard 2, g e) + (∑ v ∈ S, g {a, v}) +
        (∑ v ∈ S, g {b, v}) + g {a, b} := by
  rw [sum_pairs_insert g (by simp [ha, hab]), sum_pairs_insert g hb,
    sum_insert hb]
  abel

/-- Alternating four cliques with the same filler cancels all but a four-cycle. -/
private lemma four_point_of_clique_sums [Fintype α] (k : ℕ) (hk : 2 ≤ k)
    (hn : k + 2 ≤ Fintype.card α) (g : Finset α → G)
    (hzero : ∀ b : Finset α, b.card = k → ∑ e ∈ b.powersetCard 2, g e = 0)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    g {a, b} - g {a, c} - g {d, b} + g {d, c} = 0 := by
  have hcard : ({a, b, c, d} : Finset α).card ≤ 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have hroom : k - 2 ≤ (univ \ ({a, b, c, d} : Finset α)).card := by
    have h := le_card_sdiff ({a, b, c, d} : Finset α) univ
    rw [card_univ] at h
    omega
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hroom
  have ha : a ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (by simp)
  have hb : b ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (by simp)
  have hc : c ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (by simp)
  have hd : d ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (by simp)
  have h1 := hzero (insert a (insert b S)) (by simp [ha, hb, hab, hSc]; omega)
  have h2 := hzero (insert a (insert c S)) (by simp [ha, hc, hac, hSc]; omega)
  have h3 := hzero (insert d (insert b S)) (by simp [hd, hb, Ne.symm hbd, hSc]; omega)
  have h4 := hzero (insert d (insert c S)) (by simp [hd, hc, Ne.symm hcd, hSc]; omega)
  rw [sum_pairs_insert_insert g ha hb hab] at h1
  rw [sum_pairs_insert_insert g ha hc hac] at h2
  rw [sum_pairs_insert_insert g hd hb hbd.symm] at h3
  rw [sum_pairs_insert_insert g hd hc hcd.symm] at h4
  have hsum := congrArg₂ (fun x y : G => x - y) (congrArg₂ (fun x y : G => x - y) h1 h2)
    (congrArg₂ (fun x y : G => x - y) h3 h4)
  convert hsum using 1 <;> abel

/-- Four-cycle identities express every edge as two vertex potentials plus
one common correction. Three distinct reference vertices suffice. -/
private lemma pair_potentials_of_four_point (g : Finset α → G)
    (hfour : ∀ a b c d : α, a ≠ b → a ≠ c → a ≠ d →
      b ≠ c → b ≠ d → c ≠ d →
      g {a, b} - g {a, c} - g {d, b} + g {d, c} = 0)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : α → G, ∃ t : G, ∀ x y : α, x ≠ y → g {x, y} = p x + p y - t := by
  let t := g {a, b} + g {a, c} - g {b, c}
  let p := fun x => if x = a then t else g {a, x}
  have hbase (x : α) (hxa : x ≠ a) (hxb : x ≠ b) :
      g {b, x} = g {a, x} + g {b, c} - g {a, c} := by
    by_cases hxc : x = c
    · subst x; abel
    · have h := hfour a x c b hxa.symm hac hab hxc hxb hbc.symm
      apply eq_of_sub_eq_zero
      calc
        _ = -(g {a, x} - g {a, c} - g {b, x} + g {b, c}) := by abel
        _ = 0 := by rw [h]; simp
  refine ⟨p, t, ?_⟩
  intro x y hxy
  by_cases hxa : x = a
  · subst x
    simp [p, Ne.symm hxy]
  by_cases hya : y = a
  · subst y
    simp [p, hxa, pair_comm]
  simp only [p, ite_eq_right hxa, ite_eq_right hya]
  by_cases hxb : x = b
  · subst x
    rw [hbase y hya hxy.symm]
    dsimp [t]
    abel
  by_cases hyb : y = b
  · subst y
    rw [pair_comm x b, hbase x hxa hxy]
    dsimp [t]
    abel
  have h := hfour a x b y (Ne.symm hxa) hab (Ne.symm hya) hxb hxy (Ne.symm hyb)
  rw [pair_comm y x, pair_comm y b, hbase y hya hyb] at h
  apply eq_of_sub_eq_zero
  calc
    _ = -(g {a, x} - g {a, b} - g {x, y} +
      (g {a, y} + g {b, c} - g {a, c})) := by dsimp [t]; abel
    _ = 0 := by rw [h]; simp

/-- Sum vertex weights by first summing over the incident edges. -/
private lemma sum_pair_vertex_weights (p : α → G) {V : Finset α} {L : Finset (Finset α)}
    (hL : L ⊆ V.powersetCard 2) :
    (∑ e ∈ L, ∑ v ∈ e, p v) = ∑ v ∈ V, Pseudorandom.degree L v • p v := by
  have heq (e : Finset α) (he : e ∈ L) : V.filter (· ∈ e) = e := by
    ext v
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hv => (mem_powersetCard.mp (hL he)).1 hv)
  calc
    _ = ∑ e ∈ L, ∑ v ∈ V, if v ∈ e then p v else 0 := by
      apply sum_congr rfl
      intro e he
      rw [← sum_filter, heq e he]
    _ = ∑ v ∈ V, ∑ e ∈ L, if v ∈ e then p v else 0 := sum_comm
    _ = _ := by simp only [← sum_filter, sum_const, Pseudorandom.degree]

private lemma sum_pairs_of_potentials (g : Finset α → G) (p : α → G) (t : G)
    (hpot : ∀ x y : α, x ≠ y → g {x, y} = p x + p y - t)
    {V : Finset α} {L : Finset (Finset α)} (hL : L ⊆ V.powersetCard 2) :
    (∑ e ∈ L, g e) = (∑ v ∈ V, Pseudorandom.degree L v • p v) - L.card • t := by
  have hpoint (e : Finset α) (he : e ∈ L) : g e = (∑ v ∈ e, p v) - t := by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hL he)).2
    simp [hpot x y hxy, hxy]
  calc
    _ = ∑ e ∈ L, ((∑ v ∈ e, p v) - t) := sum_congr rfl hpoint
    _ = _ := by rw [sum_sub_distrib, sum_const, sum_pair_vertex_weights p hL]

/-- Replacing one vertex of a clique equalizes the scaled vertex potentials. -/
private lemma scaled_potentials_eq [Fintype α] (k : ℕ) (hk : 1 ≤ k)
    (hn : k + 1 ≤ Fintype.card α) (g : Finset α → G) (p : α → G) (t : G)
    (hzero : ∀ b : Finset α, b.card = k → ∑ e ∈ b.powersetCard 2, g e = 0)
    (hpot : ∀ x y : α, x ≠ y → g {x, y} = p x + p y - t)
    (x y : α) : (k - 1) • p x = (k - 1) • p y := by
  by_cases hxy : x = y
  · rw [hxy]
  have hroom : k - 1 ≤ (univ \ ({x, y} : Finset α)).card := by
    have h := le_card_sdiff ({x, y} : Finset α) univ
    simp only [card_univ, card_pair hxy] at h
    omega
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hroom
  have hx : x ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (by simp)
  have hy : y ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (by simp)
  have h1 := hzero (insert x S) (by simp [hx, hSc]; omega)
  have h2 := hzero (insert y S) (by simp [hy, hSc]; omega)
  rw [sum_pairs_insert g hx] at h1
  rw [sum_pairs_insert g hy] at h2
  have hs : (∑ v ∈ S, g {x, v}) = ∑ v ∈ S, g {y, v} := add_left_cancel (h1.trans h2.symm)
  have hd : (∑ v ∈ S, (g {x, v} - g {y, v})) = 0 := by
    rw [sum_sub_distrib, hs, sub_self]
  have hpv (v : α) (hv : v ∈ S) : g {x, v} - g {y, v} = p x - p y := by
    rw [hpot x v (fun h => hx (h.symm ▸ hv)), hpot y v (fun h => hy (h.symm ▸ hv))]
    abel
  rw [sum_congr rfl hpv, sum_const, hSc, nsmul_sub] at hd
  exact sub_eq_zero.mp hd

/-- The total sum over a clique relates the common scaled potential to the
common edge correction. -/
private lemma clique_potential_relation [Fintype α] (k : ℕ) (hk : k ≤ Fintype.card α)
    (g : Finset α → G) (p : α → G) (t s : G)
    (hzero : ∀ b : Finset α, b.card = k → ∑ e ∈ b.powersetCard 2, g e = 0)
    (hpot : ∀ x y : α, x ≠ y → g {x, y} = p x + p y - t)
    (hscale : ∀ v, (k - 1) • p v = s) : k • s = k.choose 2 • t := by
  obtain ⟨b, hb, hbc⟩ := exists_subset_card_eq (show k ≤ (univ : Finset α).card by simpa)
  have h := sum_pairs_of_potentials g p t hpot (V := b) (L := b.powersetCard 2) (Subset.refl _)
  rw [hzero b hbc, card_powersetCard, hbc] at h
  have hsum : (∑ v ∈ b, Pseudorandom.degree (b.powersetCard 2) v • p v) = k • s := by
    calc
      _ = ∑ v ∈ b, s := by
        apply sum_congr rfl
        intro v hv
        rw [degree_pairs, ite_eq_left hv, hbc, hscale]
      _ = _ := by simp [hbc]
  rw [hsum] at h
  exact sub_eq_zero.mp h.symm

/-- Every divisible graph vanishes under every additive invariant that
vanishes on all cliques of the required size. -/
theorem divisible_sum_eq_zero [Fintype α] (k : ℕ) (hk : 3 ≤ k)
    (hn : k + 2 ≤ Fintype.card α) (g : Finset α → G)
    (hzero : ∀ b : Finset α, b.card = k → ∑ e ∈ b.powersetCard 2, g e = 0)
    {L : Finset (Finset α)} (hL : L ⊆ univ.powersetCard 2) (hdiv : IsPairDivisible k L) :
    ∑ e ∈ L, g e = 0 := by
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq
    (show 3 ≤ (univ : Finset α).card by rw [card_univ]; omega)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTc
  obtain ⟨p, t, hpot⟩ := pair_potentials_of_four_point g
    (fun a b c d hab hac had hbc hbd hcd =>
      four_point_of_clique_sums k (by omega) hn g hzero hab hac had hbc hbd hcd)
    a b c hab hac hbc
  let s := (k - 1) • p a
  have hscale (v : α) : (k - 1) • p v = s :=
    scaled_potentials_eq k (by omega) (by omega) g p t hzero hpot v a
  have hrel := clique_potential_relation k (by omega) g p t s hzero hpot hscale
  obtain ⟨m, hm⟩ := hdiv.1
  choose d hd using hdiv.2
  have hsumdeg : (k - 1) * (∑ v : α, d v) = k * (k - 1) * m := by
    calc
      _ = ∑ v : α, Pseudorandom.degree L v := by simp_rw [hd]; rw [mul_sum]
      _ = L.card * 2 := sum_pair_degrees hL
      _ = _ := by rw [hm, ← two_mul_choose_two k]; ring
  have hsumd : (∑ v : α, d v) = k * m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k - 1 by omega)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm (k - 1) k] using hsumdeg
  rw [sum_pairs_of_potentials g p t hpot hL]
  have hsum : (∑ v : α, Pseudorandom.degree L v • p v) = (k * m) • s := by
    calc
      _ = ∑ v : α, d v • s := by
        apply sum_congr rfl
        intro v hv
        rw [hd v, mul_nsmul, hscale]
      _ = _ := by rw [← sum_smul, hsumd]
  rw [hsum, hm, mul_nsmul, hrel, mul_nsmul, sub_self]

end ExistenceOfSteinerSystems
