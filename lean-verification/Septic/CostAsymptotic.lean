import Septic.CostMinimum
import Septic.CostLogBounds

/-! Записка 60. §§1,4. Асимптотика минимальной степени смены базы при фиксированном числе параметров. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {p d : ℕ}

open Asymptotics Filter Real
variable [CharZero k] [IsAlgClosed k]

theorem minimum_log [CharZero Ω] (hi : AlgebraicIndependent k x) (d : ℕ) :
    |log (minimum k x d : ℝ) - n * log n| ≤ (3 + d * log 4) * n := by
  obtain ⟨hl,hu⟩ := minimum_spec k hi.injective d
  exact log_bounds hl.1.1 (minimum_dvd hi d) hu

theorem theorem_one_asymptotic {M : ℕ → Type} [∀ n, Field (M n)] [∀ n, CharZero (M n)]
    [∀ n, Algebra k (M n)] (z : ∀ n : ℕ, Fin n → M n)
    (hi : ∀ n, AlgebraicIndependent k (z n)) (d : ℕ) :
    (fun n : ℕ => log (minimum k (z n) d : ℝ) - n * log n) =O[atTop]
      (fun n : ℕ => (n:ℝ)) := by
  apply IsBigO.of_bound (3 + d * log 4)
  refine Eventually.of_forall (fun n => ?_)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
  exact minimum_log (hi n) d

end Septic.Cost
