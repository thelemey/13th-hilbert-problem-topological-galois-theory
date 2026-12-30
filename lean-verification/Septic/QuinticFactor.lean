/-! Записка 28, §§3–4. Явная кривая рода два в факторе по A₆. -/
namespace Septic.QuinticFactor
open Lean.Grind
variable {K : Type} [CommRing K]

def Q (u : K) :=
  46656*u^5+170359*u^4+270088*u^3+224322*u^2+96040*u+16807

theorem discriminant (u : K) :
    (u+7)^2*Q u = 7^7*(1+u)^6 + 6^6*u^7 := by
  unfold Q
  grind

theorem mod11 (u : K) (hp : (11 : K) = 0) :
    Q u = 46656*(u^5-4*u^4+u^3+2*u^2+2*u+2) := by
  unfold Q
  grind

theorem mod19 (u : K) (hp : (19 : K) = 0) :
    Q u = 46656*(u^2+9*u+7)*(u^3+7*u^2+8*u-8) := by
  unfold Q
  grind

/-- Умножение на X по модулю X²+aX+b в базисе 1,X. -/
def step (a b : Nat) (r : Nat × Nat) :=
  ((10*b*r.2)%11,(r.1+10*a*r.2)%11)

def rem (a b : Nat) : Nat × Nat :=
  [2,2,2,1,7,1].foldr (fun c z =>
    let t := step a b z
    ((c+t.1)%11,t.2)) (0,0)

/-- В степени пять достаточно исключить линейные и квадратичные
делители. В степенях два и три достаточно исключить корни. -/
theorem tests :
    46656%11 ≠ 0 ∧ 46656%19 ≠ 0 ∧
    ((List.range 11).all fun x => (x^5+7*x^4+x^3+2*x^2+2*x+2)%11 != 0) = true ∧
    ((List.range 11).all fun a => (List.range 11).all fun b => rem a b != (0,0)) = true ∧
    ((List.range 19).all fun x => (x^2+9*x+7)%19 != 0 &&
      (x^3+7*x^2+8*x+11)%19 != 0) = true := by
  decide +kernel

/-- Пять переносов любой хорды порождают связный граф. -/
theorem chords :
    ((List.range' 1 4).all fun a =>
      (List.range 5).all fun b => (List.range 5).any fun j => (a*j)%5 == b) = true := by
  decide +kernel

end Septic.QuinticFactor
