import Septic.ShortRegular
import Septic.RateCoefficient

/-! Записка 50. Произвольное короткое уравнение и непостоянные точки с ненулевой скоростью. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine InvariantForm Deformation
variable {W : WeierstrassCurve F} {d : Derivation F M M} {P : Points W M}

open Polynomial
variable {A B : F}

def shortW (A B : F) : WeierstrassCurve F := ⟨0,0,0,A,B⟩

theorem fixed_short (d : Derivation F M M) (A B : F) : Fixed d ((shortW A B).baseChange M) := by
  constructor <;> simp only [shortW,baseChange,WeierstrassCurve.map,map_zero,d.map_algebraMap]

theorem short_ordinate (hx : Transcendental F x)
    (he : y^2 = x^3+algebraMap F M A*x+algebraMap F M B) : y ≠ 0 := by
  intro hy
  let p : F[X] := X^3+C A*X+C B
  apply hx
  refine ⟨p,?_,?_⟩
  · intro hn
    have hh := congrArg (fun q : F[X] => q.coeff 3) hn
    simp [p,coeff_X_pow] at hh
  simp only [p,map_add,map_mul,map_pow,aeval_X,aeval_C]
  rw [← he,hy]
  norm_num

theorem short_point [CharZero M] (hy : y ≠ 0)
    (he : y^2 = x^3+algebraMap F M A*x+algebraMap F M B) :
    ((shortW A B).baseChange M).toAffine.Nonsingular x y := by
  apply (nonsingular_iff' _ _).mpr
  refine ⟨?_,Or.inr ?_⟩
  · simpa [equation_iff,shortW,baseChange,WeierstrassCurve.map,toAffine] using he
  simpa [shortW,baseChange,WeierstrassCurve.map,toAffine] using
    mul_ne_zero (show (2:M) ≠ 0 by norm_num) hy

theorem short_rate_ne [CharZero M] (h : CurveField F M) (hd : d ≠ 0)
    {Q : Points (shortW A B) M} (hm : Cubic.Moves F Q) : rate d Q ≠ 0 := by
  obtain ⟨z,hz,ht⟩ := hm
  cases Q with
  | zero => contradiction
  | @some x y hp =>
    have hx : x = z := Option.some.inj hz
    subst z
    have he := ((fixed_short d A B).formula hp).1
    exact div_ne_zero (rate_nonzero h.trdeg hd ht) (short_ordinate (A := A) (B := B) ht he)

end Septic.Descent
