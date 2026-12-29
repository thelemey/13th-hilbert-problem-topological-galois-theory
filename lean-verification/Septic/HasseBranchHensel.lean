import Septic.HasseBranchNewton

/-! Записка 55. §4. Сходимость итераций по коэффициентам и подъём простого корня. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch
variable (p : Polynomial k⟦X⟧) (y : k⟦X⟧)
open scoped Polynomial

variable (h : constantCoeff (p.eval y) = 0) (hd : IsUnit (p.derivative.eval y))
include h hd

theorem stable {n m : ℕ} (hm : n ≤ m) :
    coeff n (iterate p y m) = coeff n (iterate p y n) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have he := (iterate_step p y h hd m).2.trans (improve_sub p (iterate p y m))
    have hh := X_pow_dvd_iff.mp he n (by omega)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.trans ih

theorem series_solution : ∃ f, p.eval f = 0 ∧ constantCoeff f = constantCoeff y := by
  let f := mk (fun n => coeff n (iterate p y n))
  have hs (m : ℕ) : X^(m+1) ∣ f - iterate p y m := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [map_sub,sub_eq_zero,stable p y h hd (show n ≤ m by omega)]
    exact coeff_mk _ _
  refine ⟨f,?_,?_⟩
  · ext n
    have hh := (hs n).trans (Polynomial.sub_dvd_eval_sub f (iterate p y n) p)
    have he := dvd_add hh (iterate_step p y h hd n).2
    rw [sub_add_cancel] at he
    rw [map_zero]
    exact X_pow_dvd_iff.mp he n (by omega)
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply y]
  exact coeff_mk _ _

omit h hd in
theorem lift_root (b : k) (hb : (p.map constantCoeff).eval b = 0)
    (hu : (p.map constantCoeff).derivative.eval b ≠ 0) :
    ∃ f, p.eval f = 0 ∧ constantCoeff f = b := by
  have he : constantCoeff (p.eval (C b)) = 0 := by
    rw [residue_eval,constantCoeff_C,hb]
  have hi : IsUnit (p.derivative.eval (C b)) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,residue_deriv,constantCoeff_C]
    exact hu
  simpa only [constantCoeff_C] using series_solution p (C b) he hi


end Branch

end Septic.HasseWitt
