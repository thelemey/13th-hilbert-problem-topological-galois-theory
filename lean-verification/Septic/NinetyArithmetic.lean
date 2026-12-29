import Septic.NinetyParameter

/-! Записка 52. Арифметическое различие между 9λ и 18/λ. -/
namespace Septic.Ninety
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {l t x y s : F}

omit [CharZero F] in
theorem integer_cast (n : ℕ) : IsIntegral ℤ (n : F) := by
  simpa using (isIntegral_algebraMap (A:=F) (x:=(n:ℤ)))

omit [CharZero F] in
theorem Parameter.nine (h : Parameter l) : IsIntegral ℤ (9*l) := by
  have hh : (9*l-3)^2 = 84 := by unfold Parameter at h; linear_combination 3*h
  have hi : IsIntegral ℤ (9*l-3) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [hh]
    exact integer_cast 84
  simpa using hi.add (integer_cast 3 (F:=F))

private theorem no_solution (t : ℤ) (ht : 25*t^2+324*t-8748 = 0) : False := by
  have he : (25*t+162)^2 = 244944 := by linear_combination 25*ht
  generalize 25*t+162 = u at he
  rcases le_or_gt u (-495) with hu|hu
  · nlinarith
  rcases le_or_gt 495 u with hv|hv
  · nlinarith
  have h₁ : -494 ≤ u := by omega
  have h₂ : u ≤ 494 := by omega
  nlinarith

theorem excluded (hu : 25*x^2+324*x-8748 = 0) : ¬IsIntegral ℤ x := by
  intro hi
  let P : ℤ[X] := C 25 * X ^ 2 + C 324 * X + C (-8748)
  have he : aeval x P = 0 := by
    simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C]
    norm_num
    exact (by simpa only [sub_eq_add_neg] using hu)
  have hd : P.natDegree = 2 := natDegree_quadratic (by decide)
  have hl : P.leadingCoeff = 25 := leadingCoeff_quadratic (by decide)
  have hm := minpoly.monic hi
  have hp := minpoly.natDegree_pos hi
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd hi he
  have h₀ : Q ≠ 0 := by intro h; rw [hQ,h,mul_zero,natDegree_zero] at hd; contradiction
  rw [hQ,natDegree_mul hm.ne_zero h₀] at hd
  rcases eq_or_ne (minpoly ℤ x).natDegree 1 with h|h
  · have hh := minpoly.aeval ℤ x
    rw [hm.eq_X_add_C h,map_add,aeval_X,aeval_C] at hh
    have hg : x = ((-(minpoly ℤ x).coeff 0 : ℤ) : F) := by
      rw [Int.cast_neg]
      exact eq_neg_of_add_eq_zero_left hh
    rw [hg] at hu
    exact no_solution (-(minpoly ℤ x).coeff 0) (by exact_mod_cast hu)
  have hq := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  rw [hQ,leadingCoeff_mul,hm.leadingCoeff,one_mul,hq,leadingCoeff_C] at hl
  have hc := congrArg (eval (0 : ℤ)) hQ
  rw [hq,hl] at hc
  norm_num [P] at hc
  omega

theorem Parameter.inverse (h : Parameter l) : ¬IsIntegral ℤ (18/l) := by
  apply excluded
  have hn := h.ne_zero
  field_simp
  unfold Parameter at h
  linear_combination -324*h

end Septic.Ninety
