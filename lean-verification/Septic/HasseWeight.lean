import Septic.HasseContact

/-! Записка 55. §2. Вклад каждой метки, переходящей в кратный корень, в порядок нормы производной составляет не менее половины индекса. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Ninety

theorem shift_ne (ht : Transcendental k t) (a : k) : t - algebraMap k M a ≠ 0 :=
  sub_ne_zero.mpr fun hh => ht (hh.symm ▸ isAlgebraic_algebraMap (A:=M) a)

include ht in
theorem multiple_order (hv : Value w t a) (hu : Value w x b)
    (hx : Septic.f t t (t^6) x = 0) (hy : Transcendental k x) :
    placeOrder w.val (t-algebraMap k M a) ≤
      ((family a).rootMultiplicity b : ℤ)*placeOrder w.val (x-algebraMap k M b) := by
  have hn : family a ≠ 0 := (monic_septic _ _ _).ne_zero
  have he : aeval x (family a) ≠ 0 := fun hh => hy ⟨_,hn,hh⟩
  rw [← eval_order hu (shift_ne hy b) _ hn]
  exact compare_order he (shift_ne ht a) (contact hv hx).1

include ht in
theorem half_index (hv : Value w t a) (hu : Value w x b)
    (hx : Septic.f t t (t^6) x = 0) (hy : Transcendental k x)
    (hn : fx t t (t^6) x ≠ 0) (hb : 1 < (family a).rootMultiplicity b) :
    placeOrder w.val (t-algebraMap k M a) ≤ 2*placeOrder w.val (fx t t (t^6) x) := by
  have hp := (order_pos _ (shift_ne ht a)).mpr (value_iff.mp hv)
  rcases le_or_gt (w.val (fx t t (t^6) x)) (w.val (t-algebraMap k M a)) with he|he
  · have := compare_order hn (shift_ne ht a) he
    omega
  have hq : w.val (aeval x (derivative (family a))) = w.val (fx t t (t^6) x) := by
    apply w.val.map_eq_of_sub_lt
    rw [← neg_sub,w.val.map_neg]
    exact (contact hv hx).2.trans_lt he
  have hd : derivative (family a) ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero] at hq
    exact val_ne_zero _ hn hq.symm
  have hn' := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (family a) b hd
  have hl : ((family a).rootMultiplicity b : ℤ) ≤
      2*((derivative (family a)).rootMultiplicity b : ℤ) := by omega
  have ho := (order_pos _ (shift_ne hy b)).mpr (value_iff.mp hu)
  have he' : placeOrder w.val (fx t t (t^6) x) =
      placeOrder w.val (aeval x (derivative (family a))) := by rw [placeOrder,placeOrder,hq]
  rw [he',eval_order hu (shift_ne hy b) _ hd,← mul_assoc]
  exact (multiple_order ht hv hu hx hy).trans (mul_le_mul_of_nonneg_right hl ho.le)

end Septic.HasseWitt
