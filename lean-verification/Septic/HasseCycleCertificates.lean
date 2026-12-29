import Septic.HasseCycleData
import Mathlib.Tactic.FinCases

/-! Записка 55. §5. Конечная проверка сертификатов для всех простых корней на обеих картах. -/
namespace Septic.HasseWitt


namespace Cycles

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

end Cycles

end Septic.HasseWitt
