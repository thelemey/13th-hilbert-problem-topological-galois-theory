import Septic.SlopeSpeed

/-! Записка 49, §7. Скорости хорды и касательной дают сумму
инвариантных дифференциалов. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M]
    {d : Derivation F M M} {x y r s m z w a b u v : M}

omit [CharZero M] in
theorem tangent_rate (h : Speed d a x y u) (ha : d a = 0)
    (hy : y ≠ 0) (hm : 3*x^2+a = 2*m*y) (hz : z = m^2-x-x) :
    2*d m = (x-z)*u+(x-z)*u := by
  have hh := congrArg d hm
  have ht (i : ℕ) : d i = 0 := by simpa only [map_natCast] using d.map_algebraMap (i:F)
  simp only [map_add,d.leibniz_pow,d.leibniz,ha,smul_eq_mul,nsmul_eq_mul,
    show d 3 = 0 from by simpa using ht 3,show d 2 = 0 from by simpa using ht 2,h.first] at hh
  norm_num at hh
  subst z
  apply mul_left_cancel₀ hy
  linear_combination -hh - m*h.second - m*u*hm

omit [CharZero M] in
set_option maxHeartbeats 550000 in
theorem sum_speed (h : Speed d a x y u) (h' : Speed d a r s v)
    (hl : m*(x-r) = y-s) (hz : z = m^2-x-r) (hw : w = m*(x-z)-y)
    (ha : 3*x^2+a = 2*m*y + (x-r)*(x-z))
    (hm : 2*d m = (x-z)*u+(r-z)*v) : Speed d a z w (u+v) := by
  have h₁ : d z = w*(u+v) := by
    have hh := congrArg d hz
    rw [map_sub,map_sub,d.leibniz_pow,h.first,h'.first] at hh
    norm_num [smul_eq_mul] at hh
    rw [hw]
    linear_combination hh + m*hm - v*hl
  refine ⟨h₁,?_⟩
  have hh := congrArg d hw
  rw [map_sub,d.leibniz,map_sub,h.first,h₁,smul_eq_mul,smul_eq_mul] at hh
  subst w
  subst z
  linear_combination 2*hh + (x-(m^2-x-r))*hm - h.second - (2*u+v)*ha

end Septic.InvariantForm
