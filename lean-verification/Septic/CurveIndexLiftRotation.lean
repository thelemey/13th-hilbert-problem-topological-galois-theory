import Septic.CurveIndexLiftWords

/-! Записка 04. §2, лемма 3. Диэдральные соотношения из коммутирования квадрата. -/
namespace Septic.CurveIndex
open scoped Classical
variable {G : Type} [Group G] {m n d : ℕ} {x y : G}

theorem rotation_relations (hy : y^2 = 1) (he : (y*x)^2 = 1) (hc : Commute (x^2) y) :
    x^4 = 1 ∧ y*x = x^3*y := by
  have hh : y*x = x⁻¹*y := by
    have hu : y*x*y = x⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [mul_assoc (y*x),← pow_two,he])
    rw [← hu,mul_assoc (y*x),← pow_two,hy,mul_one]
  have hw : y*x^2 = (x⁻¹)^2*y := by
    rw [pow_two,pow_two,← mul_assoc,hh,mul_assoc,hh,← mul_assoc]
  have hx : x^2 = (x⁻¹)^2 := mul_right_cancel (hc.eq.trans hw)
  have h₄ : x^4 = 1 := by
    rw [show (4:ℕ) = 2+2 from rfl,pow_add]
    nth_rw 1 [hx]
    rw [inv_pow,inv_mul_cancel]
  have h₃ : x^3 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ];exact h₄)
  exact ⟨h₄,by rw [h₃,hh]⟩

end Septic.CurveIndex
