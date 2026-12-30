import Septic.CurveIndexPencilReduction
import Septic.NinetyLocal

/-! Записка 04. §4. Порядок параметра у конечного значения через кратность метки. -/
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

theorem OnPencil.local_order (h : OnPencil j s x) (hj : 0 < j) (hl : j < 7)
    (ht : Transcendental k s) (hx : Value w x b) (hs : Value w s a) :
    placeOrder w.val (algebraMap k M a - s) =
      ((pencil j a).rootMultiplicity b : ℤ) * placeOrder w.val (x-algebraMap k M b) := by
  have hn : x - algebraMap k M b ≠ 0 := sub_ne_zero.mpr fun hh =>
    h.transcendental hj ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) b)
  have he := vpow hx 7
  rw [show x^7 = s*(x+1)^j from h] at he
  have hb : OnPencil j a b := Ninety.unique he (vmul hs (vpow (vadd hx (vone w)) j))
  have hy : constResidue w (b+1) ≠ 0 := (_root_.map_ne_zero _).mpr (hb.shift hj)
  have hv := vadd hx (vone w)
  unfold Value at hv
  have hh := eval_order hx hn (pencil j a) (pencil_monic hl _).ne_zero
  have hu : aeval x (pencil j a) = (s - algebraMap k M a) * (x+1)^j := by
    simp only [pencil,map_sub,map_mul,map_add,map_pow,map_one,aeval_X,aeval_C]
    rw [show x^7 = s*(x+1)^j from h,sub_mul]
  have hd : s - algebraMap k M a ≠ 0 := sub_ne_zero.mpr fun hh =>
    ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) a)
  rw [hu,order_mul _ hd (pow_ne_zero _ (hv.ne_zero hy)),order_power,hv.order_zero hy,
    mul_zero,add_zero] at hh
  rw [← hh,placeOrder,placeOrder,← neg_sub,w.val.map_neg]

theorem pencil_place [CharZero M] [IsAlgClosed k]
    (h : CurveField k M) (hs : Transcendental k s) (a : k) :
    ∃ w : Place k M, Value w s a := by
  obtain ⟨w,hw⟩ := have_pole h (inverse_transcendental (shift_transcendental hs a))
  have hu := vinv hw
  rw [inv_inv,value_iff,map_zero,sub_zero,← neg_sub,w.val.map_neg] at hu
  exact ⟨w,value_iff.mpr hu⟩

end Septic.CurveIndex
