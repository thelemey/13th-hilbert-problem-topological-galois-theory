import Septic.FiniteSquares
import Mathlib.Order.Filter.Cofinite

/-! Записка 43, лемма 3. Разрешаем множитель из большего поля.
Можно одновременно исключить конечное число таких множителей. -/
namespace Septic
open IntermediateField Filter

variable {F M ι : Type} [Field F] [Field M] [Algebra F M]

theorem remove_square_factor {a c : M} (hc : c ≠ 0) (h : IsSquare (a * (c*c))) :
    IsSquare a := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x/c,by rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hc hc)]; exact hx⟩

theorem finite_twisted_squares [CharZero F] (hfg : (⊤ : IntermediateField F M).FG)
    {a : ι → F} (hn : ∀ i, a i ≠ 0) (hd : ∀ i j, i ≠ j → ¬ IsSquare (a i * a j))
    {m : M} (hm : m ≠ 0) :
    ∀ᶠ i in cofinite, ¬IsSquare (m * algebraMap F M (a i)) := by
  by_cases hb : ∃ b, IsSquare (m * algebraMap F M (a b))
  · obtain ⟨b,hb⟩ := hb
    have hs := finite_square_classes hfg (a := fun i => a i * a b)
      (fun i => mul_ne_zero (hn i) (hn b)) (by
        intro i j hij he
        rw [mul_mul_mul_comm] at he
        exact hd i j hij (remove_square_factor (hn b) he))
    have hh : ∀ᶠ i in cofinite, ¬IsSquare (algebraMap F M (a i * a b)) :=
      Set.Finite.compl_mem_cofinite hs
    filter_upwards [hh] with i hi
    intro he
    apply hi
    rw [map_mul]
    have he' := he.mul hb
    rw [mul_mul_mul_comm,mul_comm (m*m)] at he'
    exact remove_square_factor hm he'
  · exact Eventually.of_forall fun i hi => hb ⟨i,hi⟩

end Septic
