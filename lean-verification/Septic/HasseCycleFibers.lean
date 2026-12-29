import Septic.HasseCycleData

/-! Записка 55. §5. Разложения всех слоёв, сертификаты отделения кратных корней и периоды. -/
namespace Septic.HasseWitt


namespace Cycles

open Polynomial

def fiber (t : ℕ) : Coeffs :=
  if t = 17 then [0,1,0,0,0,0,0,1] else [1,t^6,t,t,0,0,0,1]

def repeatedFactor (t : ℕ) : Coeffs :=
  if t = 11 then [2,1] else if t = 12 then [8,1] else [1]

def multiply : List Orbit → Coeffs
  | [] => [1]
  | o::os => times o.poly (multiply os)

def simple (t : ℕ) := multiply (row t).orbits

def diff : Coeffs → Coeffs
  | [] => []
  | _::q => blend q (0::diff q)

def test (t : ℕ) :=
  let r := simple t
  let h := repeatedFactor t
  same (fiber t) (times (times h h) r) &&
    (same (times (times (diff r) h) (row t).inverse)
      (blend [1] (times r (row t).correction)) &&
      (row t).orbits.all Orbit.valid)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem tested (t : Fin 18) : test t.val = true := by
  fin_cases t <;> decide +kernel

theorem row_period {k : Type} [Field k] [CharP k 17] (t : Fin 18)
    {o : Orbit} (ho : o ∈ (row t.val).orbits) {x : k} (hx : ev x o.poly = 0) :
    ExactPeriod x o.size := by
  have hh := tested t
  simp only [test,Bool.and_eq_true,List.all_eq_true] at hh
  exact Orbit.period (hh.2.2 o ho) hx

variable (k : Type) [Field k] [CharP k 17] (t : Fin 18)

theorem ev_fiber : ev (X:k[X]) (fiber t.val) =
    if t.val = 17 then X^7 + X else family (t.val:k) := by
  by_cases h : t.val = 17 <;> simp [fiber,h,ev,family,septic] <;> ring

theorem factorization :
    (if t.val = 17 then X^7 + X else family (t.val:k)) =
      ev (X:k[X]) (repeatedFactor t.val)^2 * ev X (simple t.val) := by
  have hh := tested t
  simp only [test,Bool.and_eq_true] at hh
  have he := ev_same (X:k[X]) hh.1
  rw [ev_fiber,ev_times,ev_times,← sq] at he
  exact he

theorem derivative_ev (p : Coeffs) :
    derivative (ev (X:k[X]) p) = ev X (diff p) := by
  induction p with
  | nil => simp [ev,diff]
  | cons a p ih =>
    have hc : derivative (a:k[X]) = 0 := by
      rw [← map_natCast (C : k →+* k[X]) a,derivative_C]
    rw [ev,derivative_add,hc,derivative_mul,derivative_X,ih,diff,ev_blend,ev]
    simp

theorem separation :
    (ev (X:k[X]) (simple t.val)).Separable ∧
    IsCoprime (ev (X:k[X]) (simple t.val)) (ev X (repeatedFactor t.val)) := by
  have hh := tested t
  simp only [test,Bool.and_eq_true] at hh
  have he := ev_same (X:k[X]) hh.2.1
  rw [ev_times,ev_times,← derivative_ev,ev_blend,ev_one,ev_times] at he
  let r := ev (X:k[X]) (simple t.val)
  let h := ev (X:k[X]) (repeatedFactor t.val)
  let v := ev (X:k[X]) (row t.val).inverse
  let q := ev (X:k[X]) (row t.val).correction
  change derivative r * h * v = 1 + r*q at he
  change IsCoprime r (derivative r) ∧ IsCoprime r h
  exact ⟨⟨-q,h*v,by linear_combination he⟩,
    ⟨-q,derivative r*v,by linear_combination he⟩⟩

end Cycles

end Septic.HasseWitt
