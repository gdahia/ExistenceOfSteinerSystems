/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.TwoRootEmbedding
public import ExistenceOfSteinerSystems.UniformHingeBooster
public import ExistenceOfSteinerSystems.UniformBooster

/-!
# Hinges on prescribed roots

Relabel a hinge obtained from an orthogonal booster onto any two cliques
sharing a edge. All its other vertices are fresh; in particular, it avoids
every old vertex outside the two prescribed cliques.
-/

@[expose] public section

namespace SteinerSystems.Uniform

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Attach a hinge along both roots, with no old vertices outside their union. -/
theorem IsCliqueHinge.attach {r k : ℕ} {s t e : Finset α} {H : Finset (Finset α)}
    (h : IsCliqueHinge r k s t e H) (hr : 0 < r)
    (u v d : Finset β) (hu : u.card = k) (hv : v.card = k)
    (hd : d.card = r) (huv : u ∩ v = d) :
    ∃ K : Finset (Finset (β ⊕ α)),
      IsCliqueHinge r k (u.map Function.Embedding.inl) (v.map Function.Embedding.inl)
        (d.map Function.Embedding.inl) K ∧
      ∀ q ∈ K, ∀ b, Sum.inl b ∈ q → b ∈ u ∪ v := by
  have he : e.card = r := by
    have hm : e ∈ s.powersetCard r ∩ t.powersetCard r := by
      rw [h.intersection]
      exact mem_singleton_self e
    exact (mem_powersetCard.mp (mem_inter.mp hm).1).2
  obtain ⟨f, hfs, hft, _, hold⟩ := exists_two_root_embedding s t u v
    (h.left_card.trans hu.symm) (h.right_card.trans hv.symm)
    (by rw [h.vertex_intersection hr, huv, he, hd])
  have hfe : e.map f = d.map Function.Embedding.inl := by
    rw [← h.vertex_intersection hr, map_inter, hfs, hft, ← map_inter, huv]
  refine ⟨H.map (mapEmbedding f).toEmbedding, ?_, ?_⟩
  · simpa only [hfs, hft, hfe] using h.map f
  · intro q hq b hb
    obtain ⟨q, _, rfl⟩ := mem_map.mp hq
    obtain ⟨a, _, hab⟩ := mem_map.mp hb
    exact hold a b hab

/-- Any two cliques sharing one edge admit a hinge on a finite extension.
The only old vertices used are in the prescribed roots. -/
theorem exists_rooted_hinge (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (s t e : Finset β) (hs : s.card = k) (ht : t.card = k)
    (he : e.card = r) (hst : s ∩ t = e) :
    ∃ p : ℕ, p.Prime ∧ ∃ H : Finset (Finset (β ⊕ (Fin k × ZMod p))),
      IsCliqueHinge r k (s.map Function.Embedding.inl) (t.map Function.Embedding.inl)
        (e.map Function.Embedding.inl) H ∧
      ∀ q ∈ H, ∀ b, Sum.inl b ∈ q → b ∈ s ∪ t := by
  classical
  obtain ⟨p, hp, u, A, hA⟩ := exists_orthogonal_booster r k hr hrk
  obtain ⟨d, hd⟩ := powersetCard_nonempty.mpr
    (show r ≤ u.card by rw [hA.root_card]; exact hrk)
  obtain ⟨v, hH⟩ := hA.exists_hinge hr hrk hd
  obtain ⟨H, hh, hv⟩ := hH.attach hr s t e hs ht he hst
  exact ⟨p, hp, H, hh, hv⟩

end SteinerSystems.Uniform
