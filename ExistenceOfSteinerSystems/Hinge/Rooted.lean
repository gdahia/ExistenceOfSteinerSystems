/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Hinge.Basic
import ExistenceOfSteinerSystems.Hinge.TwoRootEmbedding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.TypeStar

/-!
# Hinges on prescribed roots

Relabel a hinge obtained from an orthogonal booster onto any two cliques
sharing a pair. All its other vertices are fresh; in particular, it avoids
every old vertex outside the two prescribed cliques.

## Main statements

* `IsCliqueHinge.attach`: a hinge attaches along both roots without other old vertices.
* `exists_rooted_hinge`: two cliques sharing one pair admit a hinge whose fresh vertices are
  indexed by `Fin k × ZMod p` for a prime `p ≤ 2 * k`.
-/

public section

namespace ExistenceOfSteinerSystems

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Attach a hinge along both roots, with no old vertices outside their union. -/
theorem IsCliqueHinge.attach {k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge k s t e H)
    (u v d : Finset β) (hu : u.card = k) (hv : v.card = k)
    (hd : d.card = 2) (huv : u ∩ v = d) :
    ∃ K : Finset (Finset (β ⊕ α)),
      IsCliqueHinge k (u.map Function.Embedding.inl) (v.map Function.Embedding.inl)
        (d.map Function.Embedding.inl) K ∧
      ∀ q ∈ K, ∀ b, Sum.inl b ∈ q → b ∈ u ∪ v := by
  have he : e.card = 2 := by
    have hm : e ∈ s.powersetCard 2 ∩ t.powersetCard 2 := by
      rw [h.intersection]
      exact mem_singleton_self e
    exact (mem_powersetCard.mp (mem_inter.mp hm).1).2
  obtain ⟨f, hfs, hft, _, hold⟩ := exists_two_root_embedding s t u v
    (h.left_card.trans hu.symm) (h.right_card.trans hv.symm)
    (by rw [h.vertex_intersection, huv, he, hd])
  have hfe : e.map f = d.map Function.Embedding.inl := by
    rw [← h.vertex_intersection, map_inter, hfs, hft, ← map_inter, huv]
  refine ⟨H.map (mapEmbedding f).toEmbedding, ?_, ?_⟩
  · simpa only [hfs, hft, hfe] using h.map f
  · intro q hq b hb
    obtain ⟨q, _, rfl⟩ := mem_map.mp hq
    obtain ⟨a, _, hab⟩ := mem_map.mp hb
    exact hold a b hab

/-- Any two cliques sharing one pair admit a hinge on a finite extension.
The only old vertices used are in the prescribed roots. -/
theorem exists_rooted_hinge (k : ℕ) (hk : 3 ≤ k)
    (s t e : Finset β) (hs : s.card = k) (ht : t.card = k)
    (he : e.card = 2) (hst : s ∩ t = e) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * k ∧ ∃ H : Finset (Finset (β ⊕ (Fin k × ZMod p))),
      IsCliqueHinge k (s.map Function.Embedding.inl) (t.map Function.Embedding.inl)
        (e.map Function.Embedding.inl) H ∧
      ∀ q ∈ H, ∀ b, Sum.inl b ∈ q → b ∈ s ∪ t := by
  classical
  obtain ⟨p, hp, hpk, u, A, hA⟩ := exists_orthogonal_booster k hk
  obtain ⟨d, hd⟩ := powersetCard_nonempty.mpr
    (show 2 ≤ u.card by rw [hA.root_card]; omega)
  obtain ⟨v, hH⟩ := hA.exists_hinge (by omega) hd
  obtain ⟨H, hh, hv⟩ := hH.attach s t e hs ht he hst
  exact ⟨p, hp, hpk, H, hh, hv⟩

end ExistenceOfSteinerSystems
