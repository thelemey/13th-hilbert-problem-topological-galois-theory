import Septic.HassePermuting

/-! Записка 55. §2. После специализации коэффициентов значение многочлена и приращение производной делятся на разность параметров. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

theorem compare_order {v : Valuation M ℤᵐ⁰} {y : M} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : v x ≤ v y) : placeOrder v y ≤ placeOrder v x := by
  have hh := order_nonneg v (p:=x/y) (by rwa [v.map_div,div_le_one₀ (lt_of_le_of_ne zero_le'
    (val_ne_zero v hy).symm)])
  rw [order_div v hx hy] at hh
  omega

def powerDiff (t c : M) := t^5+t^4*c+t^3*c^2+t^2*c^3+t*c^4+c^5

theorem powerDiff_integral {v : Valuation M ℤᵐ⁰} {c : M} (ht : v t ≤ 1) (hc : v c ≤ 1) :
    v (powerDiff t c) ≤ 1 := by
  let T : v.valuationSubring := ⟨t,ht⟩
  let A : v.valuationSubring := ⟨c,hc⟩
  exact (T^5+T^4*A+T^3*A^2+T^2*A^3+T*A^4+A^5).property

theorem derivative_eval (x : M) (a : k) :
    aeval x (derivative (family a)) =
      fx (algebraMap k M a) (algebraMap k M a) ((algebraMap k M a)^6) x := by
  simp only [family,septic,fx,derivative_add,derivative_mul,derivative_X_pow,
    derivative_X,derivative_C,derivative_one]
  norm_num [map_ofNat]
  ring

theorem contact (hv : Value w t a) (hx : f t t (t^6) x = 0) :
    w.val (aeval x (family a)) ≤ w.val (t-algebraMap k M a) ∧
    w.val (fx t t (t^6) x - aeval x (derivative (family a))) ≤
      w.val (t-algebraMap k M a) := by
  let c := algebraMap k M a
  let X' : w.val.valuationSubring := ⟨x,finite_root hx (finite_value hv)⟩
  let D : w.val.valuationSubring :=
    ⟨powerDiff t c,powerDiff_integral (finite_value hv) (w.property.2 a)⟩
  have ho : w.val (-(x^3+x^2+powerDiff t c*x)) ≤ 1 := by
    rw [w.val.map_neg]
    exact (X'^3+X'^2+D*X').property
  have hs : w.val (3*x^2+2*x+powerDiff t c) ≤ 1 := (3*X'^2+2*X'+D).property
  rw [eval_family,derivative_eval]
  have he : f c c (c^6) x = (t-c)*(-(x^3+x^2+powerDiff t c*x)) := by
    unfold powerDiff
    unfold f at *
    linear_combination hx
  have hd : fx t t (t^6) x - fx c c (c^6) x = (t-c)*(3*x^2+2*x+powerDiff t c) := by
    unfold fx powerDiff
    ring
  rw [he,hd,map_mul,map_mul]
  exact ⟨mul_le_of_le_one_right zero_le' ho,mul_le_of_le_one_right zero_le' hs⟩

end Septic.HasseWitt
