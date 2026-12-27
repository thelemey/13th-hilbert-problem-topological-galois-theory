import Septic.SharpCubic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic

/-! Вспомогательные проверки из verify_invariants.py, §12 записки 41.
Для основного доказательства в SharpBound достаточно сравнения степеней. -/
namespace Septic.Sharp
open Polynomial

theorem primitive_pair {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (D : R[X]) (h : D ∣ last X) (h' : D ∣ third X) : IsUnit D := by
  have he : (462*X-29)*last X + (24-63*X)*third (X : R[X]) = 43 := by
    unfold last third
    ring
  have hd : D ∣ (43 : R[X]) := he ▸ dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h' _)
  have hc := eq_C_of_natDegree_le_zero ((natDegree_le_of_dvd hd (by norm_num)).trans
    (by compute_degree!))
  rw [hc] at h ⊢
  have hh := map_dvd (evalRingHom 0) h
  simp [last] at hh
  exact (isUnit_iff_dvd_one.mpr (show D.coeff 0 ∣ 1 from hh)).map C

theorem cubic_one {R : Type} [CommRing R] (t : R) :
    cubic 1 t = 39*t^3+30*t^2+10*t+1 := by
  unfold cubic lead second third last
  ring

theorem no_root_mod17 : (39 : ZMod 17) ≠ 0 ∧ ∀ t : ZMod 17, cubic 1 t ≠ 0 := by
  simp only [cubic_one]
  decide

theorem smooth_point : cubic (0 : ℤ) (-1) = 0 ∧
    (derivative (cubic 0 X)).eval (-1 : ℤ) = -2 := by
  norm_num [cubic,lead,second,third,last,derivative_add,derivative_mul,derivative_X_pow]

end Septic.Sharp
