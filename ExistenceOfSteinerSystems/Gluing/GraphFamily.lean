/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.Gluing.VertexFamily
public import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Edge-disjointness of simultaneous graph attachments

Different indexed copies have disjoint edges outside the complete graph on the old vertices.
The old vertices of an attached block are exactly its original root vertices.

## Main statements

* `disjoint_sdiff_cliqueGraph_range_left`: distinct copies share no edge outside the old vertices.
* `inter_map_eq_of_filter_eq`: blocks from distinct copies with the same old vertices intersect in
  exactly those vertices.
-/

public section

namespace SimpleGraph.VertexFamilyGluing

variable {α β ι : Type*} [DecidableEq β]

/-- Distinct copies share no edge outside the old vertex set. -/
lemma disjoint_sdiff_cliqueGraph_range_left {s : ι → Finset β} (f : ∀ i, s i ↪ α)
    (G H : SimpleGraph β) {i j : ι} (hij : i ≠ j) :
    Disjoint ((G.map (right s f i)) \ cliqueGraph (Set.range (left s)))
      ((H.map (right s f j)) \ cliqueGraph (Set.range (left s))) := by
  rw [disjoint_iff_inf_le]
  intro x y hxy
  obtain ⟨⟨hi, hnot⟩, ⟨hj, _⟩⟩ := hxy
  obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj (right s f i) G x y).mp hi
  obtain ⟨c, d, _, hc, hd⟩ := (map_adj (right s f j) H _ _).mp hj
  obtain ⟨ha, _, _⟩ := (right_eq_right_iff_of_ne f hij a c).mp hc.symm
  obtain ⟨hb, _, _⟩ := (right_eq_right_iff_of_ne f hij b d).mp hd.symm
  exact hnot (cliqueGraph_adj.mpr ⟨(right s f i).injective.ne hab.ne,
    (right_mem_range_left_iff f i a).mpr ha, (right_mem_range_left_iff f i b).mpr hb⟩)

/-- Restricting an attached block to old vertices is the image of its root intersection. -/
private lemma filter_map_range_left {s : ι → Finset β} (f : ∀ i, s i ↪ α) (i : ι)
    (b : Finset β) [DecidablePred (· ∈ Set.range (left (α := α) s))] :
    (b.map (right s f i)).filter (· ∈ Set.range (left s)) = (b ∩ s i).map (right s f i) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_inter]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hold⟩
    exact ⟨a, ⟨ha, (right_mem_range_left_iff f i a).mp hold⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hroot⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (right_mem_range_left_iff f i a).mpr hroot⟩

lemma card_filter_map_range_left {s : ι → Finset β} (f : ∀ i, s i ↪ α) (i : ι)
    (b : Finset β) [DecidablePred (· ∈ Set.range (left (α := α) s))] :
    ((b.map (right s f i)).filter (· ∈ Set.range (left s))).card = (b ∩ s i).card := by
  rw [filter_map_range_left, Finset.card_map]

/-- Blocks from distinct copies with the same old vertices intersect in exactly those vertices. -/
lemma inter_map_eq_of_filter_eq [DecidableEq α] [DecidableEq ι]
    {s : ι → Finset β} {f : ∀ i, s i ↪ α} {i j : ι} (hij : i ≠ j)
    {b c : Finset β} {e : Finset (Vertex α s)}
    [DecidablePred (· ∈ Set.range (left (α := α) s))]
    (hb : (b.map (right s f i)).filter (· ∈ Set.range (left s)) = e)
    (hc : (c.map (right s f j)).filter (· ∈ Set.range (left s)) = e) :
    b.map (right s f i) ∩ c.map (right s f j) = e := by
  ext v
  constructor
  · intro hv
    obtain ⟨hbv, hcv⟩ := Finset.mem_inter.mp hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hbv
    obtain ⟨d, _, hd⟩ := Finset.mem_map.mp hcv
    obtain ⟨hroot, _, _⟩ := (right_eq_right_iff_of_ne f hij a d).mp hd.symm
    rw [← hb]
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      (right_mem_range_left_iff f i a).mpr hroot⟩
  · intro hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_filter _ (hb.symm ▸ hv),
      Finset.mem_of_mem_filter _ (hc.symm ▸ hv)⟩

end SimpleGraph.VertexFamilyGluing
