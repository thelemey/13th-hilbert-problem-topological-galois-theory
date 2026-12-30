import Septic.PriceFixedLetter

/-! Записка 58. §§5–7. Список больших подгрупп семи букв с изоморфизмами. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

noncomputable def splitLabels {s : Set Label} {n : ℕ} (hs : s.ncard = n) :
    splitPerms s ≃* (Perm (Fin n) × Perm (Fin (7-n))) := by
  let e : s ≃ Fin n := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hs])
  let d : ↥(sᶜ) ≃ Fin (7-n) := Fintype.equivOfCardEq (by
    have hc := s.ncard_add_ncard_compl
    rw [Nat.card_fin] at hc
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega)
  exact (splitEquiv s).symm.trans (MulEquiv.prodCongr e.permCongrHom d.permCongrHom)

theorem large_seven (hh : 120 < Nat.card H) :
    (Nat.card H = 5040 ∧ H = ⊤) ∨
    (Nat.card H = 2520 ∧ H = A7) ∨
    (Nat.card H = 720 ∧ Nonempty (H ≃* Perm (Fin 6))) ∨
    (Nat.card H = 360 ∧ Nonempty (H ≃* alternatingGroup (Fin 6))) ∨
    (Nat.card H = 240 ∧ Nonempty (H ≃* (Perm (Fin 2) × Perm (Fin 5)))) ∨
    (Nat.card H = 168 ∧ H ≤ A7) ∨
    (Nat.card H = 144 ∧ Nonempty (H ≃* (Perm (Fin 3) × Perm (Fin 4)))) := by
  by_cases ht : IsPretransitive H Label
  · rcases transitive_cases ht hh with h|h|h
    · exact Or.inl ⟨by rw [h,Subgroup.card_top,Nat.card_perm,Nat.card_fin];decide,h⟩
    · exact Or.inr (Or.inl ⟨by rw [h,A7,nat_card_alternatingGroup,Nat.card_fin];decide,h⟩)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  right
  right
  rcases large_intransitive ht hh with ⟨a,ha⟩|⟨s,hs,h,hc⟩|⟨s,hs,h,hc⟩
  · rcases fixed_letter_cases ha hh with h|h
    · exact Or.inl h
    exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨hc,⟨(MulEquiv.subgroupCongr h).trans (splitLabels hs)⟩⟩))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc,⟨(MulEquiv.subgroupCongr h).trans (splitLabels hs)⟩⟩)))

end Septic.Price
