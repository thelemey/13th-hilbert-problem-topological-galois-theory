import Septic.QuarterCurve
import Septic.CubicEvaluation

/-! Записка 49, §7. Инвариантная форма на короткой кубике.
Две компоненты скорости в том числе при нулевой ординате. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M]
    {d : Derivation F M M} {x y r s m z w a b u v : M}

structure Speed (d : Derivation F M M) (a x y u : M) : Prop where
  first : d x = y*u
  second : 2*d y = (3*x^2+a)*u

omit [CharZero M] in
theorem speed_eq (h : Speed d a x y u) (hn : y ≠ 0 ∨ 3*x^2+a ≠ 0) :
    d x/y = u := by
  rcases hn with hy|ha
  · exact (div_eq_iff hy).mpr (h.first.trans (mul_comm ..))
  by_cases hy : y = 0
  · subst y
    have hh := h.second
    rw [map_zero,mul_zero] at hh
    rw [div_zero,(mul_eq_zero.mp hh.symm).resolve_left ha]
  exact (div_eq_iff hy).mpr (h.first.trans (mul_comm ..))

omit [CharZero M] in
theorem speed (d : Derivation F M M) (ha : d a = 0) (hb : d b = 0)
    (he : y^2 = x^3+a*x+b) (hn : y ≠ 0 ∨ 3*x^2+a ≠ 0) : Speed d a x y (d x/y) := by
  have hh : 2*y*d y = (3*x^2+a)*d x := by
    have ht := congrArg d he
    simp only [map_add,d.leibniz_pow,d.leibniz,ha,hb,smul_eq_mul,nsmul_eq_mul] at ht
    norm_num at ht
    linear_combination ht
  by_cases hy : y = 0
  · subst y
    have hh' : d x = 0 := by
      rw [mul_zero,zero_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (hn.resolve_left (by simp))
    constructor <;> simp [hh']
  constructor
  · rw [mul_div_cancel₀ _ hy]
  · field_simp
    linear_combination hh

omit [CharZero M] in
theorem gradients (he : y^2 = x^3+a*x+b) (he' : s^2 = r^3+a*r+b)
    (hx : x ≠ r) (hl : m*(x-r) = y-s) (hz : z = m^2-x-r) :
    3*x^2+a = 2*m*y + (x-r)*(x-z) ∧ 3*r^2+a = 2*m*s + (r-x)*(r-z) := by
  have hu : x^2+x*r+r^2+a = m*(y+s) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination he' - he - (y+s)*hl
  subst z
  constructor
  · linear_combination hu + m*hl
  · linear_combination hu - m*hl

omit [CharZero M] in
theorem slope_rate (h : Speed d a x y u) (h' : Speed d a r s v)
    (hx : x ≠ r) (hl : m*(x-r) = y-s)
    (ha : 3*x^2+a = 2*m*y + (x-r)*(x-z)) (hb : 3*r^2+a = 2*m*s + (r-x)*(r-z)) :
    2*d m = (x-z)*u+(r-z)*v := by
  have hh := congrArg d hl
  rw [d.leibniz,map_sub,map_sub,smul_eq_mul,smul_eq_mul,h.first,h'.first] at hh
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  linear_combination 2*hh + h.second - h'.second + u*ha - v*hb

end Septic.InvariantForm
