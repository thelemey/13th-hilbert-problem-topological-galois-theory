import Mathlib.Algebra.Polynomial.Identities
import Septic.HasseBranchSeries

/-! Записка 55. §4. Лемма Гензеля в кольце рядов, включая немонические многочлены. Шаг Ньютона. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch
variable (p : Polynomial k⟦X⟧) (y : k⟦X⟧)
open scoped Polynomial

noncomputable def improve :=
  y + (-(p.eval y) * Ring.inverse (p.derivative.eval y))

theorem improve_sub : p.eval y ∣ improve p y - y := by
  rw [improve,add_sub_cancel_left,neg_mul]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem improve_square (h : IsUnit (p.derivative.eval y)) :
    p.eval y ^ 2 ∣ p.eval (improve p y) := by
  let v := Ring.inverse (p.derivative.eval y)
  obtain ⟨b,hb⟩ := Polynomial.binomExpansion p y (-(p.eval y) * v)
  have he : p.derivative.eval y * v = 1 := Ring.mul_inverse_cancel _ h
  have hh : p.derivative.eval y * (-(p.eval y) * v) = -(p.eval y) := by
    rw [mul_left_comm,he,mul_one]
  refine ⟨b * v^2,?_⟩
  change p.eval (y + (-(p.eval y) * v)) = _
  rw [hb,hh,add_neg_cancel,zero_add,mul_pow,neg_sq]
  ring

theorem residue_eval :
    constantCoeff (p.eval y) = (p.map constantCoeff).eval (constantCoeff y) := by
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply]

theorem residue_deriv :
    constantCoeff (p.derivative.eval y) =
      (p.map constantCoeff).derivative.eval (constantCoeff y) := by
  rw [residue_eval,Polynomial.derivative_map]

noncomputable def iterate : ℕ → k⟦X⟧
  | 0 => y
  | n+1 => improve p (iterate n)

theorem iterate_step (h : constantCoeff (p.eval y) = 0)
    (hd : IsUnit (p.derivative.eval y)) (n : ℕ) :
    constantCoeff (iterate p y n) = constantCoeff y ∧
      X^(n+1) ∣ p.eval (iterate p y n) := by
  induction n with
  | zero =>
    exact ⟨rfl,by rw [Nat.zero_add,pow_one,X_dvd_iff,iterate,h]⟩
  | succ n ih =>
    let w := iterate p y n
    have hu : IsUnit (p.derivative.eval w) := by
      rw [isUnit_iff_constantCoeff,residue_eval,show constantCoeff w = _ from ih.1,
        ← residue_eval,← isUnit_iff_constantCoeff]
      exact hd
    rw [iterate]
    constructor
    · have he : X ∣ improve p w - w :=
        (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (ih.2.trans (improve_sub p w))
      rw [X_dvd_iff,map_sub,sub_eq_zero] at he
      exact he.trans ih.1
    exact (pow_dvd_pow X (show n+1+1 ≤ (n+1)*2 by omega)).trans (by
      rw [pow_mul]
      exact (pow_dvd_pow_of_dvd ih.2 2).trans (improve_square p w hu))


end Branch

end Septic.HasseWitt
