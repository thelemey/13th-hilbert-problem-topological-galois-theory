import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.NoncommRing

/-! Записка 58. §7. Сумма трёх операторов над подгруппой Клейна. -/
namespace Septic.Price
open Module Module.End
open scoped Classical
variable {k G V : Type} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V] {f : G →* Module.End k V} {s : G}

theorem klein_identity {X Y Z A B : Module.End k V}
    (h₀ : 1 + A + B = 0) (h₁ : 1 + X*A + Z*B = 0)
    (h₂ : 1 + Y*A + X*B = 0) (h₃ : 1 + Z*A + Y*B = 0)
    (hx : X*X = 1) (hy : X*Y = Z) (hz : X*Z = Y) : X = 1 := by
  let T := 1 + X + Y + Z
  have he : T = 1+1+1+1 := by
    calc
      T = T - T * (1+A+B) := by rw [h₀,mul_zero,sub_zero]
      _ = 1+1+1+1 - ((1+A+B)+(1+X*A+Z*B)+(1+Y*A+X*B)+(1+Z*A+Y*B)) := by
        unfold T
        noncomm_ring
      _ = _ := by rw [h₀,h₁,h₂,h₃];simp
  have hh : X*T = T := by
    unfold T
    rw [mul_add,mul_add,mul_add,hx,hy,hz,mul_one]
    abel
  rw [he] at hh
  have hm : (4:k) • (X-1) = 0 := by
    rw [show (4:k) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
    calc
      _ = X*(1+1+1+1) - (1+1+1+1) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp hm).resolve_left (by norm_num))

structure Rotates (s : G) (x y z : G) : Prop where
  ne : x ≠ 1
  xx : x*x = 1
  xy : x*y = z
  xz : x*z = y
  first : y*(x*s) = s*y
  second : z*(y*s) = s*z
  third : x*(z*s) = s*x
  sq₁ : (x*s)^2 = z*s^2
  sq₂ : (y*s)^2 = x*s^2
  sq₃ : (z*s)^2 = y*s^2

omit [CharZero k] in
theorem trace_transport {x a : G} (hc : x*a = s*x)
    (hh : 1 + f s + (f s)^2 = 0) : 1 + f a + (f a)^2 = 0 := by
  have hu : f x * f a = f s * f x := by rw [← map_mul,← map_mul,hc]
  have hv : f x * (1 + f a + (f a)^2) = 0 := by
    rw [mul_add,mul_add,mul_one,pow_two,← mul_assoc,hu,mul_assoc,hu,← mul_assoc,
      ← pow_two]
    simpa only [add_mul,one_mul,zero_mul] using congrArg (· * f x) hh
  have := congrArg (f x⁻¹ * ·) hv
  dsimp only at this
  rwa [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,mul_zero] at this

theorem Rotates.nonzero {x y z : G} (h : Rotates s x y z) (hi : Function.Injective f) :
    1 + f s + (f s)^2 ≠ 0 := by
  intro hh
  have h₁ := trace_transport h.first hh
  have h₂ := trace_transport h.second hh
  have h₃ := trace_transport h.third hh
  rw [← map_pow,h.sq₁,map_mul,map_mul,map_pow] at h₁
  rw [← map_pow,h.sq₂,map_mul,map_mul,map_pow] at h₂
  rw [← map_pow,h.sq₃,map_mul,map_mul,map_pow] at h₃
  have he := klein_identity hh h₁ h₂ h₃ (by rw [← map_mul,h.xx,map_one])
    (by rw [← map_mul,h.xy]) (by rw [← map_mul,h.xz])
  exact h.ne (hi (he.trans (map_one f).symm))

end Septic.Price
