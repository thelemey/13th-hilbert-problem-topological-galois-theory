/-! Записка 33. Род локальных слоёв, число граничных окружностей
и исключение двух треугольных сигнатур в лемме 3. -/
namespace Septic.ExceptionalGluing

def possible (s m : Nat) : Bool :=
  m%s == 0 && (List.range' 2 (m-2)).any fun d => m%d == 0 && 3 ≤ m/d

def bound (s m : Nat) := (2520/s)*(1+(3*m+1)/2)

theorem scalar :
    ((List.range' 1 7).map fun s => (List.range 15).find? (possible s)) =
      [some 6,some 6,some 6,some 8,some 10,some 6,some 14] ∧
    ((List.range' 1 7).zipWith bound [6,6,6,8,10,6,14]) =
      [25200,12600,8400,8190,8064,4200,7920] ∧
    ((List.range 12).filter (possible 6)) = [6] ∧ bound 6 12 = 7980 ∧
    2520/12*21 = 4410 ∧ 8%6 ≠ 0 ∧ 2520/24*105 = 11025 := by decide +kernel

/-- 420 местных слоёв рода 10. У каждого из остальных кусков
нулевого рода, кроме дисков, есть не менее двух границ. -/
theorem gluing (d n h g : Nat) (hd : d ≤ 4) (hb : 420*d+2*n+420 ≤ 2520)
    (euler : g+420*d+n = 420*10+2520-420+1+h) :
    420*d+n ≤ 1890 ∧ 4411 ≤ g := by omega

theorem last (g h : Nat) (hh : 211 ≤ h) (euler : g+420*5+1 = 6301+h) :
    4411 ≤ g := by omega

def small (a b : Nat) : Bool :=
  let g := 1051-1260/a-1260/b
  a ≤ b && 2 ≤ g && g < 211

def signatures := (List.range' 2 6).flatMap fun a =>
  ((List.range' 2 6).filter (small a)).map fun b => (a,b)

theorem cut : signatures = [(2,4),(2,5)] := by decide +kernel

/-- Перечисляем носитель из четырёх букв и три разбиения его на пары. -/
abbrev Perm := List Nat
def letters := List.range 7
def sigma : Perm := [1,2,0,4,3,6,5]
def two (a b c d : Nat) : Perm :=
  letters.map fun i => if i = a then b else if i = b then a else
    if i = c then d else if i = d then c else i
def involutions : List Perm :=
  letters.flatMap fun a => ((letters.drop (a+1)).flatMap fun b =>
    (letters.drop (b+1)).flatMap fun c => (letters.drop (c+1)).flatMap fun d =>
      [two a b c d,two a c b d,two a d b c])

def compose (x y : Perm) := y.map fun i => x[i]!
def pow (x : Perm) : Nat → Perm
  | 0 => letters
  | n+1 => compose x (pow x n)
def ord (x : Perm) := ((List.range' 1 7).find? fun n => pow x n == letters).getD 0

def blocks : List Perm := [[0,1,2],[3,4],[5,6]]
def keeps (x b : Perm) : Bool := letters.all fun i => b.contains x[i]! == b.contains i

/- Для запрета порождения достаточно одного общего инвариантного
собственного подмножества. Здесь подходит один из трёх циклов σ. -/
set_option maxHeartbeats 2600000 in
theorem not_transitive :
    involutions.length = 105 ∧ ord sigma = 6 ∧
    (blocks.all fun b => 0 < b.length && b.length < 7 && keeps sigma b) = true ∧
    ((involutions.map fun x => ord (compose x sigma)).count 4) = 24 ∧
    ((involutions.map fun x => ord (compose x sigma)).count 5) = 12 ∧
    (involutions.all fun x =>
      let n := ord (compose x sigma)
      ord x == 2 && ((n != 4 && n != 5) || blocks.any (keeps x))) = true := by
  decide +kernel

end Septic.ExceptionalGluing
