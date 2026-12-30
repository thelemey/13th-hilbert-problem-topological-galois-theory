import Septic.CurveIndexSliceTransitive
import Septic.CurveIndexSliceDouble
import Septic.CurveIndexPencilLocalOrder

/-! Записка 04. §4. Специализация на прямой u = 1 и локальная кратность. -/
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

theorem slice_regular (hj : j < 7) (he : sliceValue j x = s) (hs : Value w s a) :
    w.val x ≤ 1 := by
  by_contra! hh
  have ha := Reduces.val_le (show Reduces _ _ _ from hs)
  rw [← he,slice_pole hj hh,map_pow] at ha
  exact (one_lt_pow₀ hh (by decide : (7:ℕ) ≠ 0)).not_ge ha

theorem slice_reduction [IsAlgClosed k] [CharZero k] (h : CurveField k M) (hj : j < 7)
    (hz : sevenPolynomial z = slicePoly j s) (hs : Value w s a) :
    ∃ u : Label → k, (∀ i, Value w (z i) (u i)) ∧ sevenPolynomial u = slicePoly j a := by
  choose u hu using fun i => value_exists h (slice_regular hj (slice_at hz i) hs)
  refine ⟨u,hu,Polynomial.funext fun r => ?_⟩
  have hc := value_const w r
  have hv := vprod univ fun i => vsub hc (hu i)
  have he := congrArg (eval (algebraMap k M r)) hz
  simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C,slice_eval] at he ⊢
  rw [he] at hv
  exact Ninety.unique hv (vsub (vadd (vpow hc 7) (vpow hc j)) hs)

theorem slice_local (hj : j < 7) (hs : Transcendental k s) (he : sliceValue j x = s)
    (hx : Value w x b) (a : k) :
    placeOrder w.val (algebraMap k M a - s) =
      ((slicePoly j a).rootMultiplicity b : ℤ) * placeOrder w.val (x-algebraMap k M b) := by
  have hn : x - algebraMap k M b ≠ 0 := sub_ne_zero.mpr fun hh =>
    slice_trans hs he (hh.symm ▸ isAlgebraic_algebraMap (A:=M) b)
  have hh := eval_order hx hn (slicePoly j a) (slice_monic hj _).ne_zero
  have hu : aeval x (slicePoly j a) = s - algebraMap k M a := by
    rw [← he]
    simp [slicePoly,sliceValue]
  rw [hu] at hh
  rw [← hh,placeOrder,placeOrder,← neg_sub,w.val.map_neg]

end Septic.CurveIndex
