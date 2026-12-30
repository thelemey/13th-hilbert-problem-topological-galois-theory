import Septic.SheetsInduction

/-! Записки 03, §1 и 62, §6. Характер третьей внешней степени
стандартного представления по всем разбиениям семёрки. -/
namespace Septic.SevenCharacters

/-- Выбираем последовательно длины циклов в невозрастающем порядке.
Оставшееся число букв и верхняя граница следующей длины заданы явно. -/
def parts : Nat → Nat → Nat → List (List Nat)
  | 0,n,_ => if n == 0 then [[]] else []
  | fuel+1,n,b =>
    if n == 0 then [[]] else
    (List.range (min n b)).flatMap fun i =>
      (parts fuel (n-(i+1)) (i+1)).map fun s => (i+1)::s

def shapes := parts 7 7 7

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def denominator (s : List Nat) : Nat :=
  ((List.range 7).map fun i =>
    let m := s.count (i+1)
    (i+1)^m * fac m).foldl (· * ·) 1

def classSize (s : List Nat) : Nat := fac 7 / denominator s

/-- При умножении на (1−(−t)^d) прибавляем сдвинутый на d список
с соответствующим знаком. Выше степени три все члены отбрасываются. -/
def step (p : List Int) (d : Nat) : List Int :=
  (List.range 4).map fun i =>
    if d ≤ i then p[i]! - (-1 : Int)^d * p[i-d]! else p[i]!

def cube (s : List Nat) : Int := (s.foldl step [1,-1,1,-1])[3]!

theorem partitions :
    shapes.length = 15 ∧ shapes.eraseDups.length = 15 ∧
    (shapes.all fun s => s.sum == 7 && s.all (· > 0) &&
      denominator s * classSize s == 5040) = true ∧
    (shapes.map classSize).sum = 5040 ∧ fac 7 = 5040 := by
  decide +kernel

/-- Умножаем норму на 7!, так что каждое слагаемое целое. -/
theorem cube_norm :
    (shapes.map fun s => Int.ofNat (classSize s) * cube s ^ 2).sum = 5040 ∧
    cube [1,1,1,1,1,1,1] = 20 := by
  decide +kernel

theorem even_classes :
    types.eraseDups.length = 8 ∧
    (shapes.filter fun s => parity s == 1).length = 8 ∧
    (types.all fun s => shapes.contains s && parity s == 1) = true ∧
    (indices.all fun i => classSize types[i]! == sizes[i]! * types.count types[i]!) = true := by
  decide +kernel

/-- Ограничение на A₇, включая две половины класса семёрок. -/
theorem cube_restriction :
    dbl (types.map cube) = decompose [0,0,1,1,0,0,0,0,0] ∧
    (types.map fun t => cube t ^ 2) = [400,16,4,4,0,0,4,1,1] := by
  decide +kernel

end Septic.SevenCharacters
