import Septic.PriceElementaryDivisor
import Septic.CostGrid

/-! Записка 58. §9. Общее нуль-множество целиком содержится в первой аффинной карте. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
namespace Elementary
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}
variable {x : Fin 7 → D} {H : Type} [Group H] [MulAction H (Point k D)]

open Cost
variable [CharZero D]

theorem common_iff (x : Fin 7 → D) : Common x ↔ Moments 6 x := by
  refine ⟨Common.moments,fun h j hj hu => ?_⟩
  have he := h.coeff hj hu (by omega)
  rw [← rev_coeff x (by omega),rev_eval D x (by omega),eval_e] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem Common.ne (h : Common x) (hx : x ≠ 0) (j : Fin 7) : x j ≠ 0 := by
  intro he
  apply hx
  funext i
  exact pow_eq_zero (n:=7) (by rw [power_seven h.moments i j,he];norm_num)

def tail (x : Fin 7 → D) (i : Fin 6) := (x 0)⁻¹ * x i.succ

def chart (u : Fin 6 → D) : Fin 7 → D := Fin.cons 1 u

theorem chart_iff (u : Fin 6 → D) : Common (chart u) ↔ Special 1 u := by
  rw [common_iff]
  unfold Moments Special
  apply forall_congr'
  intro j
  rw [Fin.sum_univ_succ]
  simp only [chart,Fin.cons_zero,Fin.cons_succ,one_pow,Nat.cast_one]
  rw [add_comm,← eq_neg_iff_add_eq_zero]

theorem normalize (h : Common x) (hx : x ≠ 0) :
    chart (tail x) = (x 0)⁻¹ • x ∧ Special 1 (tail x) := by
  have he : chart (tail x) = (x 0)⁻¹ • x := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact (inv_mul_cancel₀ (h.ne hx 0)).symm
    rfl
  refine ⟨he,(chart_iff _).mp ?_⟩
  rw [he,common_iff]
  exact h.moments.scale _

end Elementary

end Septic.Price
