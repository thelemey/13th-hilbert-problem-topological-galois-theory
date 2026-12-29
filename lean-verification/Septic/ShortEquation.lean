import Septic.ShortChart

/-! Записка 50. Приведение кубического соотношения к короткому уравнению с двойным полюсом. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

variable [IsAlgClosed F] [CharZero M]

omit [IsAlgClosed F] [CharZero M] in
theorem scale_pole {n : ℕ} (hv : CurvePlace F v) (hx : SinglePole F v n x)
    {a : F} (ha : a ≠ 0) : SinglePole F v n (algebraMap F M a*x) := by
  have hn := (map_ne_zero_iff _ (algebraMap F M).injective).mpr ha
  refine ⟨mul_ne_zero hn hx.1,?_,fun w hw he => ?_⟩
  · rw [order_mul v hn hx.1,hv.constant_order,zero_add,hx.2.1]
  rw [map_mul]
  exact mul_le_one' (hw.2 _) (hx.2.2 w hw he)

variable [CharZero F]

omit [IsAlgClosed F] in
theorem complete_square (hv : CurvePlace F v) (hx : SinglePole F v 2 x)
    {a b c d e f : F} (ha : a ≠ 0)
    (he : let j := algebraMap F M
          y^2 = j a*x^3+j b*x^2+j c*x+j d+(j e*x+j f)*y) :
    ∃ (X Y : M) (A B : F), SinglePole F v 2 X ∧
      Y^2 = X^3+algebraMap F M A*X+algebraMap F M B := by
  let j := algebraMap F M
  let r := (b+e^2/4)/3
  let m := a*(c+e*f/2)
  let n := a^2*(d+f^2/4)
  let t := j a*x
  have hp := scale_pole hv hx ha
  have hh : (j a*(y-(j e*x+j f)/2))^2 = t^3+3*j r*t^2+j m*t+j n := by
    dsimp only [t,m,n,r,j] at *
    simp only [map_mul,map_add,map_div₀,map_pow,map_ofNat]
    linear_combination (algebraMap F M a)^2 * he
  refine ⟨t-j (-r),j a*(y-(j e*x+j f)/2),m-3*r^2,n-m*r+2*r^3,
    Pic.shift_pole (o := ⟨v,hv⟩) hp (by decide) (-r),?_⟩
  exact (show (j a*(y-(j e*x+j f)/2))^2 = _ from hh.trans (by
    simp only [j,map_add,map_neg,map_sub,map_mul,map_pow,map_ofNat]
    ring))

end Septic.Descent
