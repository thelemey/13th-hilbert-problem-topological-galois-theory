import Septic.BranchSquares
import Septic.RankParameters

/-! Записка 44, §5. После извлечения квадратных корней из весов
обе однородные координаты алгебраичны. Вычисление двойных отношений
через миноры не требует выбирать аффинную карту. -/
namespace Septic
open IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x l g h : Label → M} {u v w z : M}

theorem branch_algebraic [IsAlgClosed M] (hd : u*z-v*w ≠ 0) (hl : ∀ i, l i ≠ 0)
    (h₁ : ∀ i, (u*x i+v)^2 = l i*g i) (h₂ : ∀ i, (w*x i+z)^2 = l i*h i)
    (hg : ∀ i, IsAlgebraic F (g i)) (hh : ∀ i, IsAlgebraic F (h i)) (i : Label) :
    IsAlgebraic F (normalized x i) := by
  choose r hr using fun j => IsAlgClosed.exists_pow_nat_eq (l j) (by decide : 0 < 2)
  have hn (j) : r j ≠ 0 := fun h => hl j ((hr j).symm.trans (by simp [h]))
  let p (j : Label) := (u*x j+v)/r j
  let q (j : Label) := (w*x j+z)/r j
  have hp (j) : IsAlgebraic F (p j) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show p j = _ from rfl,div_pow,h₁,hr,mul_div_cancel_left₀ _ (hl j)]
    exact hg j
  have hq (j) : IsAlgebraic F (q j) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show q j = _ from rfl,div_pow,h₂,hr,mul_div_cancel_left₀ _ (hl j)]
    exact hh j
  have he (j k) : r j*r k*bracket p q j k = (u*z-v*w)*(x j-x k) := by
    rw [bracket,mul_sub,mul_mul_mul_comm,mul_mul_mul_comm (r j) (r k)]
    unfold p q
    rw [mul_div_cancel₀ _ (hn j),mul_div_cancel₀ _ (hn k),
      mul_div_cancel₀ _ (hn j),mul_div_cancel₀ _ (hn k)]
    ring
  have hb (j k) : IsAlgebraic F (bracket p q j k) :=
    ((hp j).mul (hq k)).sub ((hq j).mul (hp k))
  rw [normalized,← cross_of_bracket hn hd he]
  rw [crossHom,div_eq_mul_inv]
  exact ((hb _ _).mul (hb _ _)).mul ((hb _ _).mul (hb _ _)).inv

end Septic
