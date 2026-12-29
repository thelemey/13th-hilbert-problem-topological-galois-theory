import Septic.GraphProduct
import Septic.SixProjection

/-! Записка 50. Лемма 2. Независимость семи условий и точная размерность пучка. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}

open Module

theorem interpolate_single (ht : Function.Injective t) (hu : Function.Injective u)
    (h : NoSix t u) (i : Label) :
    ∃ A : Form M, conditions t u A i = 1 ∧ ∀ j, j ≠ i → conditions t u A j = 0 := by
  obtain ⟨f,g,hf,hg,he⟩ := avoid_label ht hu h i
  have hn := mul_ne_zero (mt (graph_zero f i).mp hf) (mt (graph_zero g i).mp hg)
  refine ⟨(graph f (t i) (u i)*graph g (t i) (u i))⁻¹ • graphProduct f g,?_,?_⟩
  · rw [map_smul,Pi.smul_apply,conditions_eval,graphProduct_eval,smul_eq_mul,inv_mul_cancel₀ hn]
  intro j hj
  rw [map_smul,Pi.smul_apply,conditions_eval,graphProduct_eval]
  have hz := mul_eq_zero.mpr ((he j hj).imp (graph_zero f j).mpr (graph_zero g j).mpr)
  rw [hz,smul_zero]

theorem conditions_surjective (ht : Function.Injective t) (hu : Function.Injective u)
    (h : NoSix t u) : Function.Surjective (conditions t u) := by
  choose A ha hb using interpolate_single ht hu h
  intro z
  refine ⟨∑ i, z i • A i,?_⟩
  funext j
  rw [map_sum,sum_apply,sum_eq_single j]
  · rw [map_smul,Pi.smul_apply,ha,smul_eq_mul,mul_one]
  · intro i _ hi
    rw [map_smul,Pi.smul_apply,hb i j hi.symm,smul_zero]
  · simp

theorem pencil_dimension (ht : Function.Injective t) (hu : Function.Injective u)
    (h : NoSix t u) : finrank M (LinearMap.ker (conditions t u)) = 2 := by
  have hh := (conditions t u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (conditions_surjective ht hu h),finrank_top] at hh
  have hz : finrank M (Label → M) = 7 := by simp [Label]
  have hf : finrank M (Form M) = 9 := by simp [Form,Row,finrank_pi_fintype]
  rw [hz,hf] at hh
  omega

end Septic.Descent
