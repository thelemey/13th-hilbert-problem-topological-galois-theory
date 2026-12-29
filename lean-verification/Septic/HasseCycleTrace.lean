import Septic.HasseCycleFibers
import Septic.HasseDeterminants

/-! Записка 55. §5. Два вычисления характеров по длинам циклов и сравнение суммы по слоям со следами матриц. -/
namespace Septic.HasseWitt


namespace Cycles

def lengths (t : ℕ) := (row t).orbits.map Orbit.size

def liftLengths (t : ℕ) (swapped : Bool) :=
  if t = 11 ∨ t = 12 then
    if swapped then 2 :: lengths t else 1 :: 1 :: lengths t
  else lengths t

def fixed (p : List ℕ) (n : ℕ) : ℤ :=
  ((p.filter fun d => decide (d ∣ n)).sum : ℕ)

def numerator (p : List ℕ) := (fixed p 1 - 1)^2 - fixed p 2 + 1

def parity (p : List ℕ) : ℤ := (-1)^(p.sum - p.length)

/-- Коэффициент степени r в произведении (1 − (−u)^d), делённом на 1 + u. -/
def exterior : List ℕ → ℕ → ℤ
  | [], r => (-1)^r
  | d::ds, r =>
    exterior ds r - (if d ≤ r then (-1)^d * exterior ds (r-d) else 0)

def character (four : Bool) (p : List ℕ) := exterior p (if four then 4 else 2)

def both (four : Bool) (t : ℕ) :=
  character four (liftLengths t false) + character four (liftLengths t true)

def average (four : Bool) (t : ℕ) := both four t / 2

def total (four : Bool) : ℤ := -((List.range 18).map (average four)).sum

set_option maxHeartbeats 3000000 in
theorem characters (t : Fin 18) (swapped : Bool) :
    let p := liftLengths t.val swapped
    p.sum = 7 ∧ 2 * character false p = numerator p ∧
      character true p = parity p * character false p := by
  fin_cases t <;> cases swapped <;> decide +kernel

theorem averaging (t : Fin 18) (four : Bool) :
    2 * average four t.val = both four t.val := by
  fin_cases t <;> cases four <;> decide +kernel

theorem ramified :
    (average false 11, average true 11) = (-1, 0) ∧
    (average false 12, average true 12) = (0, -1) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem totals : total false = 4 ∧ total true = 8 := by
  decide +kernel

theorem trace_from_cycles (k : Type) [Field k] [CharP k 17] (four : Bool) :
    (HW k four).trace = (total four : k) := by
  rw [traces]
  cases four <;> norm_num [totals.1,totals.2]

end Cycles

end Septic.HasseWitt
