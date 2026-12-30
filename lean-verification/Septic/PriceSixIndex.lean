import Septic.PriceSimpleSix
import Septic.PriceSevenEven

/-! Записка 58. §5. Малые индексы и большие группы на шести буквах. -/
namespace Septic.Price
open Equiv Equiv.Perm
open scoped Classical

theorem simple_cosets {G : Type*} [Group G] [Finite G] (H A : Subgroup G)
    [IsSimpleGroup A] (hh : H.index.factorial < Nat.card A) : A ≤ H := by
  let φ : A →* Perm (G ⧸ H) := (MulAction.toPermHom G (G ⧸ H)).comp A.subtype
  rcases φ.normal_ker.eq_bot_or_eq_top with h|h
  · have hi := Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp h)
    rw [Nat.card_perm,← Subgroup.index_eq_card] at hi
    exact (hh.not_ge hi).elim
  · intro g hg
    have ha : φ ⟨g,hg⟩ = 1 := MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top _)
    have he : (↑(g * 1) : G ⧸ H) = ↑(1 : G) :=
      DFunLike.congr_fun ha (↑(1 : G) : G ⧸ H)
    rw [mul_one] at he
    simpa using QuotientGroup.eq.mp he.symm

theorem six_small_index {α : Type*} [Fintype α] [DecidableEq α] (ha : Nat.card α = 6)
    (H : Subgroup (Perm α)) (hi : H.index < 6) : H = ⊤ ∨ H = alternatingGroup α := by
  have hc : Fintype.card α = 6 := by rwa [← Nat.card_eq_fintype_card]
  letI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : IsSimpleGroup (alternatingGroup α) := simple_six_up hc.ge
  apply over_alternating
  apply simple_cosets
  rw [nat_card_alternatingGroup,ha]
  exact lt_of_le_of_lt (Nat.factorial_le (show H.index ≤ 5 by omega)) (by decide)

theorem large_six {α : Type*} [Fintype α] [DecidableEq α] (ha : Nat.card α = 6)
    (H : Subgroup (Perm α)) (hb : 120 < Nat.card H) :
    (H = ⊤ ∧ Nat.card H = 720) ∨ (H = alternatingGroup α ∧ Nat.card H = 360) := by
  have he := H.index_mul_card
  rw [Nat.card_perm,ha] at he
  change H.index * Nat.card H = 720 at he
  have hi : H.index < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_right (Nat.card H) h
    omega
  have hc : Fintype.card α = 6 := by rwa [← Nat.card_eq_fintype_card]
  letI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases six_small_index ha H hi with h|h
  · exact Or.inl ⟨h,by rw [h,Subgroup.card_top,Nat.card_perm,ha];decide⟩
  exact Or.inr ⟨h,by rw [h,nat_card_alternatingGroup,ha];decide⟩

end Septic.Price
