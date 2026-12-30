import Septic.QuarticMotionSharpDivision
import Septic.QuarticMotionSliceCoefficient

/-! Записка 62. §9. Коэффициенты по одной координате определяют функцию на всём произведении проколотых дисков. -/
namespace Septic.QuarticMotion
open Filter Metric Set Function
open scoped Classical Topology
variable {i j : Fin 3} {z : punctured} {w : ℂ}
variable {F G H : boundedAlgebra}

theorem slice_vanishing_estimate {B : ℝ} (hb : ∀ z, ‖atPoint z F‖ ≤ B)
    (h : ∀ n, axisCoeff i n F = 0) (z : punctured) (n : ℕ) :
    ‖atPoint z F‖ ≤ ‖z.val i‖ ^ n * B := by
  induction n generalizing F with
  | zero => rw [pow_zero,one_mul]; exact hb z
  | succ n ih =>
    have h0 : axisTrace i F = 0 := h 0
    have hh := ih (F:=axisDelta i F) (delta_sharp h0 hb) (fun k => h (k+1))
    have he : F = axisX i * axisDelta i F := by rw [axis_mul_delta,h0,sub_zero]
    rw [he,map_mul,norm_mul,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

theorem slice_unique (h : ∀ n, axisCoeff i n F = 0) : F = 0 := by
  obtain ⟨f,B,hf,ef⟩ := (show HasRepresentative F.val from F.property)
  have hb (z : punctured) : ‖atPoint z F‖ ≤ B := by
    change ‖F.val z‖ ≤ _
    rw [← ef]
    exact hf.bounded _ (poly_point z)
  apply bounded_ext
  intro z
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (z.property i).2).mul_const B
  rw [zero_mul] at ht
  exact norm_le_zero_iff.mp
    (ge_of_tendsto ht (Eventually.of_forall (slice_vanishing_estimate hb h z)))

end Septic.QuarticMotion
