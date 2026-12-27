import Septic.OrderResidue
import Septic.SignDeterminant

/-! Записка 45, лемма 3. После редукции три точки на двух прямых
с разными знаками неколлинеарны, если ни одна не лежит на пересечении. -/
namespace Septic
variable {M : Type} [Field M] {V : ValuationSubring M}
    {a b c x y z : M} {A B C X Y Z : Resid V}

theorem reduces_signDet (ha : Reduces V a A) (hb : Reduces V b B) (hc : Reduces V c C)
    (hx : Reduces V x X) (hy : Reduces V y Y) (hz : Reduces V z Z) :
    Reduces V (signDet a b c x y z) (signDet A B C X Y Z) :=
  (((hb.sub hc).mul hx).add ((hc.sub ha).mul hy)).add ((ha.sub hb).mul hz)

theorem signDet_linear (a b c r u : M) :
    signDet a b c (r*(a-u)) (r*(b-u)) (r*(c-u)) = 0 := by
  unfold signDet
  ring

theorem signDet_cycle (a b c x y z : M) :
    signDet a b c x y z = signDet b c a y z x := by
  unfold signDet
  ring

theorem signDet_reverse (a b c x y z : M) :
    signDet a b c (-x) (-y) (-z) = -signDet a b c x y z := by
  unfold signDet
  ring

theorem signDet_mixed [CharZero M] {a b c r u : M}
    (hr : r ≠ 0) (ha : a ≠ u) (hbc : b ≠ c) :
    signDet a b c (-(r*(a-u))) (r*(b-u)) (r*(c-u)) ≠ 0 := by
  have he : signDet a b c (-(r*(a-u))) (r*(b-u)) (r*(c-u)) =
      -2 * r * (a-u) * (b-c) := by unfold signDet; ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hr)
    (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr hbc)

end Septic
