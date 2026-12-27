import Septic.GapGenus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Записка 45. Линейные функционалы для выделения старшего
полярного коэффициента в произвольном месте кривой. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

theorem CurveField.local_functional [IsAlgClosed F] (h : CurveField F M)
    (hv : CurvePlace F v) : ∃ L : M →ₗ[F] F, ∀ y : M, v y = 1 → L y ≠ 0 := by
  let P : Submodule F M :=
    { carrier := {y | v y < 1}
      zero_mem' := by change v 0 < 1; rw [map_zero]; exact zero_lt_one
      add_mem' := fun {y z} hy hz =>
        lt_of_le_of_lt (v.map_add y z) (max_lt hy hz)
      smul_mem' := by
        intro a y hy
        change v (a • y) < 1
        rw [Algebra.smul_def,map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (WithZero.zero_le _) (hv.2 a)) hy }
  have hn : (1:M) ∉ P := by change ¬ v 1 < 1; simp
  obtain ⟨L,hL,hP⟩ := P.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨L,fun y hy => ?_⟩
  obtain ⟨a,ha⟩ := h.residue hv hy.le
  have he : L (y - algebraMap F M a) ∈ P.map L := ⟨_,ha,rfl⟩
  rw [hP,Submodule.mem_bot,map_sub,Algebra.algebraMap_eq_smul_one,map_smul] at he
  have hn : a ≠ 0 := by rintro rfl; simp [hy] at ha
  exact (sub_eq_zero.mp he).symm ▸ smul_ne_zero hn hL

theorem CurveField.pole_functionals [IsAlgClosed F] (h : CurveField F M)
    (hv : CurvePlace F v) :
    ∃ L : ℕ → M →ₗ[F] F, ∀ (j : ℕ) (y : M), y ≠ 0 →
      placeOrder v y = -(j:ℤ) → L j y ≠ 0 := by
  obtain ⟨L,hL⟩ := h.local_functional hv
  obtain ⟨π,hπ,ho⟩ := uniformizer_order hv.1
  refine ⟨fun j => L.comp (LinearMap.mulLeft F (π ^ (j:ℤ))),fun j y hy he => ?_⟩
  apply hL
  change v (π ^ (j:ℤ) * y) = 1
  rw [← map_one v]
  apply order_equal_val (mul_ne_zero (zpow_ne_zero _ hπ) hy) one_ne_zero
  rw [order_mul v (zpow_ne_zero _ hπ) hy,order_zpow,ho,he,order_of_unit v (map_one _)]
  ring

end Septic
