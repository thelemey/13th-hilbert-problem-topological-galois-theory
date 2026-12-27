import Septic.CubicPoints
import Septic.ProjectiveQuartic

/-! Записка 47. У двух кубик с одним и тем же множеством
из трёх различных корней пропорциональны все коэффициенты. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {P Q : Quartic M}
    {a b c d x y : M}

def monicCoeffs (u v w : R) : Quartic R :=
  ![-(u*v*w),u*v+u*w+v*w,-(u+v+w),1,0]

theorem cubic_coeffs (ht : Q 4 = 0) {u v w : M} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hu : quarticAt Q u = 0) (hv : quarticAt Q v = 0)
    (hw : quarticAt Q w = 0) (i) : Q i = Q 3 * monicCoeffs u v w i := by
  have hf (s : M) (hs : u ≠ s) (h : quarticAt Q s = 0) : dividedCubic Q u s = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs.symm)
    rw [← cubic_difference ht,hu,h,sub_zero,mul_zero]
  have ha := hf v huv hv
  have hb := hf w huw hw
  unfold dividedCubic at ha hb
  have h2 : Q 2 = Q 3 * -(u+v+w) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hvw)
    linear_combination ha - hb
  have h1 : Q 1 = Q 3 * (u*v+u*w+v*w) := by
    linear_combination ha - (u+v)*h2
  fin_cases i
  · simp [monicCoeffs]
    simp only [quarticAt,ht] at hu
    linear_combination hu - u*h1 - u^2*h2
  · exact h1
  · exact h2
  · simp [monicCoeffs]
  · simp [monicCoeffs,ht]

theorem cubic_proportional [IsAlgClosed M] (ht : Q 4 = 0) (hd : jDen Q ≠ 0)
    (hs : P 4 = 0) (hp : jDen P ≠ 0) (he : ∀ u, quarticAt Q u = 0 → quarticAt P u = 0) :
    ∃ s : M, s ≠ 0 ∧ ∀ i, P i = s * Q i := by
  obtain ⟨u,v,w,huv,huw,hvw,hu,hv,hw⟩ := cubic_split_points ht hd
  refine ⟨P 3/Q 3,div_ne_zero (cubic_lead_ne hs hp) (cubic_lead_ne ht hd),fun i => ?_⟩
  rw [cubic_coeffs hs huv huw hvw (he _ hu) (he _ hv) (he _ hw) i,
    cubic_coeffs ht huv huw hvw hu hv hw i,← mul_assoc,div_mul_cancel₀ _ (cubic_lead_ne ht hd)]

theorem cubic_factor (ht : Q 4 = 0) {u v w : M} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hu : quarticAt Q u = 0) (hv : quarticAt Q v = 0)
    (hw : quarticAt Q w = 0) (s : M) :
    quarticAt Q s = Q 3*(s-u)*(s-v)*(s-w) := by
  have he := cubic_coeffs ht huv huw hvw hu hv hw
  rw [quarticAt,he 0,he 1,he 2,ht]
  simp [monicCoeffs]; ring

end Septic.Diagram
