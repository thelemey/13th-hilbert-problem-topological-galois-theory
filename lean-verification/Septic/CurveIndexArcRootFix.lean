import Septic.CurveIndexResidueFixed
import Septic.CurveIndexArcPerm

/-! Записка 04. §2, лемма 3. Седьмая степень автоморфизма сохраняет тройной цикл и фиксирует нормирующий корень. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F] {β : F ≃ₐ[k] F} {a : Fin 3 → F}
    {b u v : F} {n : ℕ}

theorem fixes_radical [IsAlgClosed k] (hn : 0 < n) (hb : b ≠ 0) (he : β (b^n) = b^n) :
    (β^n) b = b := by
  let r := β b / b
  have hr : r ^ n = algebraMap k F 1 := by
    rw [map_one]
    unfold r
    rw [div_pow,← map_pow,he,div_self (pow_ne_zero n hb)]
  obtain ⟨z,hz⟩ := power_constant hn hr
  have hf : β r = r := by rw [← hz,β.commutes]
  have hh (m : ℕ) : (β^m) b = r^m * b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' β,AlgEquiv.mul_apply,ih,map_mul,map_pow,hf,pow_succ r,mul_assoc]
      exact congrArg (r^m * ·) (div_mul_cancel₀ _ hb).symm
  rw [hh,hr,map_one,one_mul]

theorem seventh_cycle (h : ∀ i, β (a i) = a (tailCycle i)) (i : Fin 3) :
    (β^7) (a i) = a (tailCycle i) := by
  have he (n : ℕ) : (β^n) (a i) = a ((tailCycle^n) i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' β,AlgEquiv.mul_apply,ih,h,pow_succ' tailCycle,Equiv.Perm.mul_apply]
  rw [he,show tailCycle^7 = tailCycle by ext j;fin_cases j <;> decide]

end Septic.CurveIndex
