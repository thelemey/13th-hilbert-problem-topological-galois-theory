import Septic.Simple
import Septic.Stage

/-! Записка 41, §8. Расширение степени меньше семи не меняет
группу септики. Нормальность малого расширения не требуется. -/
namespace Septic
open Module IntermediateField

theorem no_small_index {G : Type} [Group G] (ρ : A7 ≃* G) (H : Subgroup G)
    (hh : H.index < 7) : H = ⊤ := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := simple_A7
  let φ : A7 →* Equiv.Perm (G ⧸ H) := (MulAction.toPermHom G (G ⧸ H)).comp ρ.toMonoidHom
  rcases φ.normal_ker.eq_bot_or_eq_top with h|h
  · have hi := Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp h)
    rw [order_A7,Nat.card_perm,← Subgroup.index_eq_card] at hi
    have hc := hi.trans (Nat.factorial_le (show H.index ≤ 6 by omega))
    exact (by decide : ¬2520 ≤ Nat.factorial 6) hc |>.elim
  · apply top_unique
    intro g _
    obtain ⟨a,rfl⟩ := ρ.surjective g
    have ha : φ a = 1 := MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top a)
    have he : (↑(ρ a * 1) : G ⧸ H) = ↑(1 : G) :=
      DFunLike.congr_fun ha (↑(1 : G) : G ⧸ H)
    rw [mul_one] at he
    simpa using (QuotientGroup.eq.mp he.symm)

variable {E M Ω : Type} [Field E] [Field M] [Field Ω] [Algebra E M] [Algebra E Ω]

theorem no_small_subfield [FiniteDimensional E M] [IsGalois E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (D : IntermediateField E M) (hd : finrank E D < 7) :
    D = ⊥ := by
  let H := D.fixingSubgroup
  have he : finrank E D = H.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [H.index_mul_card,IsGalois.card_aut_eq_finrank]
    rw [show Nat.card H = _ from IsGalois.card_fixingSubgroup_eq_finrank D,
      Module.finrank_mul_finrank]
  exact finrank_eq_one_iff.mp (he.trans (Subgroup.index_eq_one.mpr
    (no_small_index ρ H (he ▸ hd))))

theorem small_meet (L B : IntermediateField E Ω) [IsGalois E L]
    (ρ : A7 ≃* (L ≃ₐ[E] L)) [FiniteDimensional E B] (hb : finrank E B < 7) :
    B ⊓ L = ⊥ := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E L
  have hl : B ⊓ L ≤ L := inf_le_right
  have hs : B ⊓ L ≤ B := inf_le_left
  have hd : finrank E (restrict hl) < 7 := by
    rw [← (restrict_algEquiv hl).toLinearEquiv.finrank_eq]
    exact lt_of_le_of_lt (LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion hs).toLinearMap) (inclusion hs).injective) hb
  have he := no_small_subfield ρ _ hd
  rw [← lift_restrict hl,he,lift_bot]

end Septic
