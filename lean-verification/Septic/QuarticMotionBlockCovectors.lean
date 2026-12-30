import Septic.QuarticMotionBlockOperators
import Septic.QuarticMotionDualLabels
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! Записка 62. §6. Разности блоковых средних на факторе по общей константе. -/
namespace Septic.QuarticMotion
open Finset Equiv Module exteriorPower
open scoped Classical
variable {k : Type} [Field k] [CharZero k] {q : Label → k} {a b : Label}

noncomputable def meanDifference (e : Fin 4 ≃ Blocks q) (i : Fin 3) : (Label → k) →ₗ[k] k where
  toFun y := means q y (e i.succ) - means q y (e 0)
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' c y := by simp [mul_sub]

noncomputable def blockCovector (e : Fin 4 ≃ Blocks q) (i : Fin 3) :
    Dual k (ModConstants k Label) :=
  (constantLine k Label).liftQ
    (meanDifference e i) (by
      apply Submodule.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      change means q 1 (e i.succ) - means q 1 (e 0) = 0
      rw [average_one]
      exact sub_self _)

theorem blockCovector_value (e : Fin 4 ≃ Blocks q) (i : Fin 3) (y : Label → k) :
    blockCovector e i ((constantLine k Label).mkQ y) =
      means q y (e i.succ) - means q y (e 0) := rfl

theorem blockCovector_fixed (h : q a = q b) (e : Fin 4 ≃ Blocks q) (i : Fin 3) :
    onCovectors k (swap a b) (blockCovector e i) = blockCovector e i := by
  apply LinearMap.ext
  intro u
  obtain ⟨y,rfl⟩ := (constantLine k Label).mkQ_surjective u
  change blockCovector e i (onClasses k (swap a b)⁻¹ ((constantLine k Label).mkQ y)) = _
  rw [swap_inv]
  change blockCovector e i ((constantLine k Label).mkQ (y ∘ swap a b)) = _
  rw [blockCovector_value,blockCovector_value,average_swap h,average_swap h]

noncomputable def blockUnit (e : Fin 4 ≃ Blocks q) (i : Fin 3) : ModConstants k Label :=
  (constantLine k Label).mkQ (repeatBlocks q (Pi.single (e i.succ) 1))

theorem blockCovector_unit (e : Fin 4 ≃ Blocks q) (i j : Fin 3) :
    blockCovector e j (blockUnit e i) = if i = j then 1 else 0 := by
  rw [blockUnit,blockCovector_value,means_repeat]
  simp [Pi.single_apply,eq_comm]

end Septic.QuarticMotion
