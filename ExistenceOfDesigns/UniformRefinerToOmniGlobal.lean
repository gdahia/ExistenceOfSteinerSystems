/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ExistenceOfDesigns.UniformRefinerToOmniFamily
public import ExistenceOfDesigns.UniformRefinerToOmniRelabel
public import ExistenceOfDesigns.UniformRefinerToOmniAssembly

/-! # Assembling a placed absorber family -/

@[expose] public section
namespace ExistenceOfDesigns.Uniform
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
namespace PlacedAbsorberFamily
variable {r k : ℕ} {p : ι → Finset α} {H : Finset (Finset ι)}
  (F : PlacedAbsorberFamily r k p H)

private def pieceEmbedding : H ↪ Finset (ι ⊕ F.NewLabel) :=
  (Function.Embedding.subtype (· ∈ H)).trans
    (mapEmbedding Function.Embedding.inl).toEmbedding

private noncomputable def extend {β : Type*} (g : H → Finset β) :
    Finset (ι ⊕ F.NewLabel) → Finset β :=
  Function.extend F.pieceEmbedding g (fun _ => ∅)

private lemma extend_apply {β : Type*} (g : H → Finset β) (Q : H) :
    F.extend g (Q.val.map Function.Embedding.inl) = g Q :=
  F.pieceEmbedding.injective.extend_apply g (fun _ => ∅) Q

private lemma biUnion_extend {β : Type*} [DecidableEq β] (g : H → Finset β) :
    (H.map (mapEmbedding (Function.Embedding.inl : ι ↪ ι ⊕ F.NewLabel)).toEmbedding).biUnion
      (F.extend g) = univ.biUnion g := by
  ext b
  simp only [mem_biUnion, mem_map,
    mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨Q, hQH, rfl⟩, hb⟩
    exact ⟨⟨Q, hQH⟩, (F.extend_apply g ⟨Q, hQH⟩) ▸ hb⟩
  · rintro ⟨Q, hb⟩
    exact ⟨Q.val.map Function.Embedding.inl, ⟨Q.val, Q.property, rfl⟩,
      (F.extend_apply g Q).symm ▸ hb⟩

/-- The original reserve together with all reserves added by the piece absorbers. -/
noncomputable def totalReserve (R : Finset ι) : Finset (ι ⊕ F.NewLabel) :=
  R.map Function.Embedding.inl ∪ univ.biUnion F.reserve

/-- All blocks used by the off and on decompositions of the piece absorbers. -/
noncomputable def totalCliques : Finset (Finset (ι ⊕ F.NewLabel)) :=
  univ.biUnion (fun Q => F.off Q ∪ F.on Q)

lemma toOmni {R X : Finset ι} (h : IsLabeledRefiner r k p R X H) :
    IsLabeledOmniAbsorber r k F.support (F.totalReserve R)
      (X.map Function.Embedding.inl) F.totalCliques := by
  classical
  have hh := h.map_labels F.support Function.Embedding.inl (fun _ => rfl)
  have hA := hh.toOmni (F.extend F.reserve) (F.extend F.off) (F.extend F.on)
  have hb : ∀ Q ∈ H.map (mapEmbedding (Function.Embedding.inl : ι ↪ ι ⊕ F.NewLabel)).toEmbedding,
      Disjoint (F.extend F.reserve Q)
        (X.map Function.Embedding.inl ∪ R.map Function.Embedding.inl) := by
    intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    rw [show (mapEmbedding Function.Embedding.inl).toEmbedding Q =
      Q.map Function.Embedding.inl from rfl, F.extend_apply F.reserve ⟨Q, hQH⟩]
    rw [← map_union]
    exact F.reserve_disjoint_old ⟨Q, hQH⟩ (X ∪ R)
  have hd : ((H.map (mapEmbedding (Function.Embedding.inl : ι ↪ ι ⊕ F.NewLabel)).toEmbedding) :
      Set (Finset (ι ⊕ F.NewLabel))).PairwiseDisjoint (F.extend F.reserve) := by
    intro Q hQ T hT hQT
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    obtain ⟨T, hTH, rfl⟩ := mem_map.mp hT
    change Disjoint (F.extend F.reserve (Q.map Function.Embedding.inl))
      (F.extend F.reserve (T.map Function.Embedding.inl))
    rw [F.extend_apply F.reserve ⟨Q, hQH⟩, F.extend_apply F.reserve ⟨T, hTH⟩]
    apply F.reserve_disjoint
    intro heq
    exact hQT (congrArg (fun Q : H => Q.val.map Function.Embedding.inl) heq)
  have hoff : ∀ Q ∈ H.map (mapEmbedding (Function.Embedding.inl : ι ↪ ι ⊕ F.NewLabel)).toEmbedding,
      IsLabeledCliqueDecomposition r k F.support (F.extend F.reserve Q) (F.extend F.off Q) := by
    intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    change IsLabeledCliqueDecomposition _ _ _ (F.extend _ (Q.map _)) (F.extend _ (Q.map _))
    rw [F.extend_apply F.reserve ⟨Q, hQH⟩, F.extend_apply F.off ⟨Q, hQH⟩]
    exact F.off_decomposition ⟨Q, hQH⟩
  have hon : ∀ Q ∈ H.map (mapEmbedding (Function.Embedding.inl : ι ↪ ι ⊕ F.NewLabel)).toEmbedding,
      IsLabeledCliqueDecomposition r k F.support (F.extend F.reserve Q ∪ Q) (F.extend F.on Q) := by
    intro Q hQ
    obtain ⟨Q, hQH, rfl⟩ := mem_map.mp hQ
    change IsLabeledCliqueDecomposition _ _ _ (F.extend _ (Q.map _) ∪ Q.map _)
      (F.extend _ (Q.map _))
    rw [F.extend_apply F.reserve ⟨Q, hQH⟩, F.extend_apply F.on ⟨Q, hQH⟩]
    exact F.on_decomposition ⟨Q, hQH⟩
  have hc : (fun Q => F.extend F.off Q ∪ F.extend F.on Q) =
      F.extend (fun Q => F.off Q ∪ F.on Q) := by
    funext Q
    simp only [extend, Function.extend]
    split_ifs <;> simp
  have result := hA hb hd hoff hon
  rw [F.biUnion_extend, hc, F.biUnion_extend] at result
  exact result

end PlacedAbsorberFamily
end ExistenceOfDesigns.Uniform
