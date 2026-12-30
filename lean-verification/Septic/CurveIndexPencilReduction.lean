import Septic.CurveIndexPencilLabels
import Septic.NinetyFiber

/-! Записка 04. §4. Специализация упорядоченных меток в любом конечном слое. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}

theorem OnPencil.regular (h : OnPencil j s x) (hj : j < 7)
    (hs : Value w s a) : w.val x ≤ 1 := by
  by_contra! hh
  have ha := Reduces.val_le (show Reduces _ _ _ from hs)
  have he := congrArg w.val (show x^7 = s * (x+1)^j from h)
  rw [map_pow,map_mul,map_pow,w.val.map_add_eq_of_lt_left ((map_one w.val).trans_lt hh)] at he
  have hl := mul_le_mul_of_nonneg_right ha (show 0 ≤ w.val x ^ j from zero_le')
  rw [one_mul,← he] at hl
  exact (pow_lt_pow_right₀ hh hj).not_ge hl

theorem pencil_reduction [IsAlgClosed k] [CharZero k] (h : CurveField k M) (hj : j < 7)
    (hz : sevenPolynomial z = pencil j s) (hs : Value w s a) :
    ∃ u : Label → k, (∀ i, Value w (z i) (u i)) ∧ sevenPolynomial u = pencil j a := by
  choose u hu using fun i => value_exists h ((pencil_at hz i).regular hj hs)
  refine ⟨u,hu,Polynomial.funext fun r => ?_⟩
  have hc := value_const w r
  have hv := vprod univ fun i => vsub hc (hu i)
  have he := congrArg (eval (algebraMap k M r)) hz
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,pencil_eval] at he ⊢
  rw [he] at hv
  exact Ninety.unique hv (vsub (vpow hc 7) (vmul hs (vpow (vadd hc (vone w)) j)))

end Septic.CurveIndex
