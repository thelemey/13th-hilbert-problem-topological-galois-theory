import Septic.FreeCross

/-! Записка 45, §8. Проективная замена с тремя заданными
значениями из поля констант. Все остальные значения трансцендентны. -/
namespace Septic
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {t : Label → M} {a b c : Label}

def fourFrame (t : Label → M) (a b c i : Label) :=
  if i = c then 0 else (cross t i a b c - 2)⁻¹

omit [CharZero M] in
theorem FreeCross.other (h : FreeCross k t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {i : Label} (hi : i ≠ a) (hj : i ≠ b) (hl : i ≠ c) :
    Transcendental k (fourFrame t a b c i) := by
  rw [fourFrame,if_neg hl]
  intro he
  have hh : IsAlgebraic k (2:M) := by simpa only [map_ofNat] using isAlgebraic_algebraMap (A := M) (2:k)
  apply h i a b c hi hj hl hab hac hbc
  simpa using he.inv.add hh

theorem FreeCross.frame (h : FreeCross k t) (ht : Function.Injective t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ProjectivePair t (fourFrame t a b c) := by
  have h₁ := sub_ne_zero.mpr (ht.ne hab.symm)
  have h₂ := sub_ne_zero.mpr (ht.ne hbc)
  have h₃ := sub_ne_zero.mpr (ht.ne hac.symm)
  refine ⟨t b-t a,-t c*(t b-t a),t b-t c-2*(t b-t a),
    -t a*(t b-t c)+2*t c*(t b-t a),?_,fun i => ?_⟩
  · convert mul_ne_zero (mul_ne_zero h₁ h₂) h₃ using 1
    ring
  by_cases hi : i = c
  · subst i; simp [fourFrame]; ring
  have hn : cross t i a b c - 2 ≠ 0 := by
    by_cases ha : i = a
    · subst i; simp [cross]
    by_cases hb : i = b
    · subst i
      rw [cross,mul_comm (t b-t a),div_self (mul_ne_zero h₂ h₁)]
      norm_num
    intro he
    apply h i a b c ha hb hi hab hac hbc
    rw [sub_eq_zero.mp he]
    simpa only [map_ofNat] using isAlgebraic_algebraMap (A := M) (2:k)
  rw [fourFrame,if_neg hi,← div_eq_mul_inv,div_eq_iff hn,cross]
  field_simp [sub_ne_zero.mpr (ht.ne hi),h₁]
  ring

end Septic
