import Septic.NinetyDiscriminant

/-! Записка 54. §4. Разложение слоя над 13 и квадратичный множитель производной над полем характеристики 17. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {x a b s : R} {z : Label → R}

def quadratic (x : R) := x^2-3*x+8

theorem seventeen_eq_zero (R : Type) [Field R] [CharP R 17] : (17:R) = 0 := by
  exact_mod_cast ((CharP.cast_eq_zero_iff R 17 17).mpr (dvd_refl _))

theorem seven_ne (R : Type) [Field R] [CharP R 17] : (7:R) ≠ 0 := by
  exact_mod_cast (show (↑(7:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)

theorem two_ne (R : Type) [Field R] [CharP R 17] : (2:R) ≠ 0 := by
  exact_mod_cast (show (↑(2:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)

theorem q_eq (x : R) : q 14 x = 7 * quadratic x := by
  unfold q quadratic
  linear_combination (-4*x) * seventeen_eq_zero R

theorem factor (x : R) :
    Ninety.f 14 x - 13 = (quadratic x)^2 * (x^3+7*x^2+12*x+16) := by
  unfold Ninety.f quadratic
  linear_combination (-61-16*x^2+4*x^3-5*x^4+2*x^5-x^6)*seventeen_eq_zero R

theorem at_critical (hx : q 14 x = 0) : Ninety.f 14 x = 13 := by
  rw [q_eq] at hx
  have hh := (mul_eq_zero.mp hx).resolve_left (seven_ne R)
  rw [← sub_eq_zero,factor,hh]
  simp

theorem critical_pair [IsAlgClosed R] : ∃ a b : R, BranchPair 14 a b := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(23:R)) (by decide : 0 < 2)
  have hn : (23:R) ≠ 0 := by
    exact_mod_cast (show (↑(23:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff _ 17];decide)
  have h₂ := two_ne R
  refine ⟨(3+r)/2,(3-r)/2,?_,?_⟩
  · intro he
    have hh := (div_left_inj' h₂).mp he
    have hz : r = 0 := (mul_eq_zero.mp (show 2*r = 0 by linear_combination hh)).resolve_left h₂
    exact hn (neg_eq_zero.mp (hr.symm.trans (by rw [hz];ring)))
  intro u
  rw [q_eq]
  unfold quadratic
  field_simp
  linear_combination 7*hr

theorem discriminant (hp : BranchPair (14:R) a b) (he : sevenPolynomial z = poly 14 s) :
    delta z ^ 2 = -(7:R)^7 * (s^2*(s-13))^2 := by
  have hh := derivative_product z
  have ha := at_critical (x:=a) (by rw [hp.fact];ring)
  have hb := at_critical (x:=b) (by rw [hp.fact];ring)
  have hz : ∏ i, z i = s := by simpa [Ninety.f] using difference_eval he 0
  have ho : ∏ i, (z i-1) = s := by simpa [Ninety.f] using difference_eval he 1
  simp only [he,eval_derivative,velocity,hp.fact,prod_mul_distrib,prod_pow,prod_const,
    card_univ,show Fintype.card Label = 7 from rfl,hz,ho,difference_eval he,ha,hb] at hh
  linear_combination hh

end Septic.Frobenius
