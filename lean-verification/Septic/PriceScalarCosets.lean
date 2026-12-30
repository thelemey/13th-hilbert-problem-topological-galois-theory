import Mathlib.GroupTheory.Index

/-! Записка 58. §4. Индекс пересечения с нормальной подгруппой для произвольных групп. -/
namespace Septic.Price
open scoped Classical
namespace Scalar

open Subgroup QuotientGroup

theorem normal_index {U : Type} [Group U] (H N : Subgroup U) [N.Normal] :
    H.relIndex N ∣ H.index := by
  let L := N ⊔ H
  let i : N →* L := inclusion le_sup_left
  let f : N ⧸ H.subgroupOf N → L ⧸ H.subgroupOf L :=
    Quotient.map i (fun x y h => by
      change leftRel (H.subgroupOf N) x y at h
      change leftRel (H.subgroupOf L) (i x) (i y)
      rw [leftRel_apply] at h ⊢
      exact h)
  have hi : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | _ a =>
      induction y using QuotientGroup.induction_on with
      | _ b =>
        change ((i a : L) : L ⧸ H.subgroupOf L) = i b → (a : N ⧸ H.subgroupOf N) = b
        rw [QuotientGroup.eq,QuotientGroup.eq]
        exact fun h => h
  have hs : Function.Surjective f := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ a =>
      have ha : a.val ∈ (↑(N ⊔ H) : Set U) := a.property
      rw [normal_mul] at ha
      obtain ⟨n,hn,b,hb,he⟩ := ha
      refine ⟨QuotientGroup.mk (⟨n,hn⟩ : N),?_⟩
      change ((i ⟨n,hn⟩ : L) : L ⧸ H.subgroupOf L) = a
      rw [QuotientGroup.eq]
      change n⁻¹ * a.val ∈ H
      rwa [← he,inv_mul_cancel_left]
  have he : H.relIndex N = H.relIndex L := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [he]
  exact relIndex_dvd_index_of_le le_sup_right

end Scalar

end Septic.Price
