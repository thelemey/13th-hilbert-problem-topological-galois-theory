import Septic.QuarticMotionDeltaRules
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Записка 62. §9. Коэффициенты по одной переменной и свёртка произведения. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

noncomputable def axisCoeff (i : Fin 3) : ℕ → boundedAlgebra → boundedAlgebra
  | 0, F => axisTrace i F
  | n+1, F => axisCoeff i n (axisDelta i F)

theorem axisCoeff_add (i : Fin 3) (n : ℕ) (F G : boundedAlgebra) :
    axisCoeff i n (F + G) = axisCoeff i n F + axisCoeff i n G := by
  induction n generalizing F G with
  | zero => exact map_add (axisTrace i) _ _
  | succ n ih => rw [axisCoeff,delta_add,ih,axisCoeff,axisCoeff]

theorem axisCoeff_scalar (h : axisTrace i F = F) (n : ℕ) (G : boundedAlgebra) :
    axisCoeff i n (F * G) = F * axisCoeff i n G := by
  induction n generalizing G with
  | zero => rw [axisCoeff,map_mul,h,axisCoeff]
  | succ n ih => rw [axisCoeff,delta_scalar h,ih,axisCoeff]

theorem axisCoeff_mul (i : Fin 3) (n : ℕ) (F G : boundedAlgebra) :
    axisCoeff i n (F * G) = ∑ p ∈ Finset.antidiagonal n,
      axisCoeff i p.1 F * axisCoeff i p.2 G := by
  induction n generalizing F with
  | zero => simp [axisCoeff]
  | succ n ih =>
    rw [axisCoeff,delta_product,axisCoeff_add,axisCoeff_scalar (trace_idem i F),ih,
      Finset.Nat.sum_antidiagonal_succ]
    rfl

noncomputable def coeffAdd (i : Fin 3) (n : ℕ) : boundedAlgebra →+ boundedAlgebra :=
  AddMonoidHom.mk' (axisCoeff i n) (axisCoeff_add i n)

theorem axisCoeff_zero (i : Fin 3) (n : ℕ) : axisCoeff i n 0 = 0 :=
  map_zero (coeffAdd i n)

theorem axisCoeff_fixed (h : axisTrace i F = F) (n : ℕ) :
    axisCoeff i n F = if n = 0 then F else 0 := by
  cases n with
  | zero => simpa [axisCoeff] using h
  | succ n => simp only [axisCoeff,delta_fixed h,axisCoeff_zero,Nat.succ_ne_zero,if_false]

end Septic.QuarticMotion
