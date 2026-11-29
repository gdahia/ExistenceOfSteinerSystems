/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.SimpleGraph.CliqueGraph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Images of clique graphs and graph intersections

Injective vertex maps preserve graph unions, intersections, and complete graphs on subsets.
These identities transport the induced-root condition for finite switches.

## Main statements

* `SimpleGraph.map_cliqueGraph`: the image of a clique graph is the clique graph of the image.
* `SimpleGraph.map_inf_cliqueGraph_union_eq_sup`: the induced-root condition transports along
  vertex embeddings.
-/

public section

namespace SimpleGraph

variable {α β : Type*}

private lemma map_sup (G H : SimpleGraph α) (f : α ↪ β) :
    (G ⊔ H).map f = G.map f ⊔ H.map f := by
  ext x y
  simp only [map_adj, sup_adj]
  grind

private lemma map_inf (G H : SimpleGraph α) (f : α ↪ β) :
    (G ⊓ H).map f = G.map f ⊓ H.map f := by
  ext x y
  simp only [map_adj, inf_adj]
  have hf := f.injective
  grind

lemma map_cliqueGraph (s : Set α) (f : α ↪ β) :
    (cliqueGraph s).map f = cliqueGraph (f '' s) := by
  ext x y
  simp only [map_adj, cliqueGraph_adj, Set.mem_image]
  have hf := f.injective
  grind

lemma map_inf_cliqueGraph_union_eq_sup {G : SimpleGraph α} {s t : Finset α}
    [DecidableEq α] [DecidableEq β]
    (h : G ⊓ cliqueGraph (s ∪ t : Finset α) = cliqueGraph s ⊔ cliqueGraph t) (f : α ↪ β) :
    G.map f ⊓ cliqueGraph (s.map f ∪ t.map f : Finset β) =
      cliqueGraph (s.map f) ⊔ cliqueGraph (t.map f) := by
  simpa [map_inf, map_sup, map_cliqueGraph, Set.image_union] using congrArg (SimpleGraph.map f) h

end SimpleGraph
