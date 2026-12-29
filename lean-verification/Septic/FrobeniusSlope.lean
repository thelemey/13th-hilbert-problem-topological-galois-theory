import Septic.FrobeniusPrimitive

/-! Записка 54. §5. Производные симметричных координат на секстике. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
variable {k : Type} [Field k] [Algebra k R] (d : Derivation k R R)
variable {s : R}

def gu (u v : R) :=
  6*u^5+5*u^4-20*u^3*v-20*u^3-12*u^2*v+9*u^2+12*u*v^2-4*u*v+3*v^2-6*v

def gv (u v : R) := -5*u^4-4*u^3+12*u^2*v-2*u^2+6*u*v-6*u-3*v^2-10*v

omit [CharP R 17] in
theorem f_derivative (y : R) : d (Ninety.f 14 y) = velocity 14 y * d y := by
  unfold Ninety.f velocity q
  simp only [map_sub,d.leibniz,d.leibniz_pow,d.map_one_eq_zero,sub_zero,
    smul_eq_mul,nsmul_eq_mul]
  rw [derivative_numeral d 14]
  norm_num
  ring

set_option maxHeartbeats 1300000 in
theorem slope (y z : R) : velocity 14 y =
    sextic (y+z) (y*z) + (y-z)*(gu (y+z) (y*z)+z*gv (y+z) (y*z)) := by
  unfold velocity q sextic gu gv
  linear_combination (-6*y^5+10*y^4+4*y^3*z-4*y^3+3*y^2*z^2-2*y*z^3-z^4) * seventeen_eq_zero R

theorem symmetric_velocity (hn : y ≠ z) (hy : Ninety.f 14 y = s) (hz : Ninety.f 14 z = s) :
    let E := velocity 14 y * velocity 14 z
    let r := (y-z)^2 * d s
    E * d (y+z) = -gv (y+z) (y*z) * r ∧ E * d (y*z) = gu (y+z) (y*z) * r := by
  have he := on_sextic hn (hy.trans hz.symm)
  have h₁ := slope y z
  have h₂ := slope z y
  rw [he,zero_add] at h₁
  rw [add_comm z y,mul_comm z y,he,zero_add] at h₂
  have h₃ : velocity 14 y * d y = d s := (f_derivative d y).symm.trans (congrArg d hy)
  have h₄ : velocity 14 z * d z = d s := (f_derivative d z).symm.trans (congrArg d hz)
  dsimp only
  rw [map_add,d.leibniz,smul_eq_mul,smul_eq_mul]
  constructor
  · linear_combination velocity 14 z * h₃ + velocity 14 y * h₄ + d s * (h₁ + h₂)
  · linear_combination z*velocity 14 z*h₃ + y*velocity 14 y*h₄ + d s * (y*h₁ + z*h₂)

end Septic.Frobenius
