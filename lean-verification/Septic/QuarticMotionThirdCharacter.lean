import Septic.QuarticMotionThirdAxes
import Mathlib.LinearAlgebra.Trace

/-! Записка 62. §6. Целочисленная таблица вычисляет характер третьей внешней степени. -/
namespace Septic.QuarticMotion
open Finset Equiv Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

theorem map_twenty {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (F : V →ₗ[k] W) (f : Fin 20 → k) (v : Fin 20 → V) :
    F (∑ i, f i • v i) = ∑ i, f i • F (v i) := by
  rw [map_sum]
  exact sum_congr rfl fun _ _ => map_smul F _ _

variable [CharZero k]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
noncomputable def thirdCoordinates (k : Type) [Field k] [CharZero k] :
    Exterior k ≃ₗ[k] (Fin 20 → k) :=
  LinearEquiv.ofBijective (readThird k) (by
    constructor
    · exact (restrict_injective (k:=k)).comp (exteriorEquiv k).injective
    intro f
    refine ⟨∑ i, f i • thirdAxis k i,?_⟩
    rw [map_twenty (readThird k) f (thirdAxis k)]
    simp only [read_axis]
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite])

theorem third_inverse (i : Fin 20) :
    (thirdCoordinates k).symm (Pi.single i 1) = thirdAxis k i :=
  (thirdCoordinates k).symm_apply_eq.mpr (read_axis i).symm

noncomputable def thirdAction (k : Type) [Field k] (p : Perm Label) :
    Module.End k (Exterior k) := exteriorPower.map 3 (Ninety.Hodge.permute k p)

theorem third_character (p : Perm Label) :
    LinearMap.trace k _ (thirdAction k p) = (thirdTrace p : k) := by
  rw [← LinearMap.trace_conj' _ (thirdCoordinates k),
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin 20))]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,
    Pi.basisFun_apply,LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    third_inverse,thirdTrace,Int.cast_sum]
  exact sum_congr rfl fun i _ => read_entry p i i

end Septic.QuarticMotion
