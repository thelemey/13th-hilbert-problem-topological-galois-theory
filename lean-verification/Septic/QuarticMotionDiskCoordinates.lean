import Septic.QuarticMotionSeriesReduction
import Septic.QuarticMotionDehomogenize

/-! Записка 62. §9. Образы координат исключительной плоскости в поле вычетов. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}

theorem disk_order (k : Type) [Field k] (i : Fin 3) :
    (X i : MvPowerSeries (Fin 3) k).order = 1 := by
  change order (monomial (Finsupp.single i 1) (1 : k)) = 1
  rw [order_monomial_of_ne_zero one_ne_zero,Finsupp.degree_single,Nat.cast_one]

theorem disk_nonzero (k : Type) [Field k] (i : Fin 3) :
    (X i : MvPowerSeries (Fin 3) k) ≠ 0 := by
  intro he
  have hh := disk_order k i
  rw [he,order_zero] at hh
  exact ENat.one_ne_top hh.symm

theorem piece_variable (k : Type) [Field k] (i : Fin 3) :
    piece 1 (X i : MvPowerSeries (Fin 3) k) = MvPolynomial.X i := by
  rw [← MvPolynomial.coe_X]
  exact piece_polynomial (MvPolynomial.isHomogeneous_X _ _)

theorem plane_variable (k : Type) [Field k] (i : Fin 3) :
    planeChart k (piece 1 (X i)) =
      algebraMap (MvPolynomial (Fin 2) k) (RationalPlane k) (chartVariables k i) := by
  rw [piece_variable,planeChart,AlgHom.comp_apply,MvPolynomial.aeval_X]
  rfl

theorem disk_coordinate (k : Type) [Field k] (i : Fin 2) :
    SeriesValue (planeChart k) (intoLocal k (X i.succ) / intoLocal k (X 0))
      (algebraMap (MvPolynomial (Fin 2) k) (RationalPlane k) (MvPolynomial.X i)) := by
  refine ⟨1,X i.succ,X 0,by simp [disk_order],by simp [disk_order],?_,
    div_mul_cancel₀ _ (into_local_ne (disk_nonzero k 0)),?_⟩
  · simp [plane_variable,chartVariables]
  simp [plane_variable,chartVariables]

end Septic.QuarticMotion
