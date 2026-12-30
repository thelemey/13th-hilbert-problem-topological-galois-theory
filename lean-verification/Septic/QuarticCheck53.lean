/-! Записки 62, §2 и 63, §§2–3. Проверка при (a,b,c)=(1,2,5)
по модулю 53. Списки идут от свободного члена к старшим степеням.
Все равенства проверяются по коэффициентам. -/
namespace Septic.QuarticCheck53

abbrev Poly := List Nat

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | x::p, y::q => (x+y)::add p q

def scale (a : Nat) (p : Poly) := p.map (a * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | x::p, q => add (scale x q) (0::mul p q)

def power (p : Poly) : Nat → Poly
  | 0 => [1]
  | n+1 => mul p (power p n)

def deriv (p : Poly) : Poly :=
  (p.drop 1).zipWith (· * ·) (List.range' 1 (p.length-1))

def same (p q : Poly) : Bool :=
  (add p (scale 52 q)).all fun i => i % 53 == 0

def f : Poly := [1,5,2,1,0,0,0,1]
def P : Poly := [46,21,48,50,1]
def R := add (0::deriv f) (scale 46 f)
def zP := 0::deriv P

/-- Суммы степеней от 0 до 16. -/
def S : Poly := [7,0,0,0,49,43,23,46,4,18,17,15,11,39,40,16,15]

def moment (d : Nat) := ((power P d).zipWith (· * ·) S).sum % 53

theorem newton :
    S.take 8 = [7,0,0,0,49,43,23,46] ∧
    ((List.range' 8 9).all fun j =>
      (S[j]! + S[j-4]! + 2*S[j-5]! + 5*S[j-6]! + S[j-7]!) % 53 == 0) = true := by
  decide +kernel

theorem centered :
    (7*46)%53 = 4 ∧ ([1,2,3,4].map moment) = [0,0,0,0] := by
  decide +kernel

def U : Poly := [0,27,14,19]
def T : Poly := [0,4,9,43]
def A : Poly := [38,12,34,29,50]

/-- zP′U = 1 mod R. -/
theorem inverse : same (mul zP U) (add [1] (mul R [38,34,37,10,34])) = true := by
  decide +kernel

/-- zP′T = f + RA. Здесь A = DP − 3P,
(Da,Db,Dc) = (43,9,4), (Du,Dv,Dw) = (20,19,22). -/
theorem motion :
    same (mul zP T) (add f (mul R A)) = true ∧
    same (add A (scale 3 P)) [17,22,19,20] = true ∧
    (7*17)%53 = (4*43)%53 := by
  decide +kernel

/-- Ни один скаляр в поле вычетов не превращает U в T.
Дополнительно проверяем ненулевой минор первых двух координат. -/
theorem distinct :
    ((List.range 53).all fun c => !(same (scale c U) T)) = true ∧
    (43*14)%53 ≠ (9*19)%53 := by
  decide +kernel

end Septic.QuarticCheck53
