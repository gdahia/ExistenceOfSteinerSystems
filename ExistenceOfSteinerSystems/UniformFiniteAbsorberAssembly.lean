/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfSteinerSystems.FiniteAbsorberAssembly
public import ExistenceOfSteinerSystems.UniformSignedSwitching
public import ExistenceOfSteinerSystems.UniformPrivateBoosters
public import ExistenceOfSteinerSystems.UniformPrivateHinges

/-! # Relabeling port occurrences in uniform signed absorbers

Integer pushforward, private-support disjointness, and map composition are
independent of uniformity and are reused from the existing assembly module.
-/

@[expose] public section
namespace SteinerSystems.Uniform
open Finset
variable {α β : Type*}

/-- An injective port selection induces an injection between the dependent
edge-occurrence and block-occurrence types. -/
def indexedPortEmbedding {I : Type*} {r : ℕ} {root : I → Finset α}
    (B : I → Finset (Finset β))
    (port : ∀ i, {e // e ∈ (root i).powersetCard r} → Finset β)
    (hmem : ∀ i e, port i e ∈ B i) (hinj : ∀ i, Function.Injective (port i)) :
    (Σ i : I, {e // e ∈ (root i).powersetCard r}) ↪
      (Σ i : I, {b // b ∈ B i}) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) (fun i =>
    ⟨fun e => ⟨port i e, hmem i e⟩, fun e f h => hinj i (congrArg Subtype.val h)⟩)

end SteinerSystems.Uniform
