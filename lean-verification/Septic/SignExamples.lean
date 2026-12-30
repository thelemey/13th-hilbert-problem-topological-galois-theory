import Septic.SignAverages

/-! Записка 48. Свидетельства для трёх примеров check_line.
Домножаем каждую строку на t², где t=1,…,7. Координата индекса i
соответствует t=i+1. Все матричные вычисления целочисленные. -/
namespace Septic.SignExamples
open SignAverages

abbrev Col := List Int

structure Data where
  powers : List Nat
  quotient : List Col
  adj : List Col
  den : Int
  piv : List Nat
  x : Col
  y : Col

def first : Data where
  powers := [2,5,6,9]
  quotient :=
    [[9844680,-4719180,1417360,-268725,23016,0,0],
     [7599744,-3506490,952448,-138429,0,1918,0],
     [22602160,-10211292,2637768,-346913,0,0,1096]]
  adj :=
    [[875888640,-67184640,6881280,-388800],
     [-323988480,108462240,-13655040,814680],
     [111490560,-41506560,6827520,-432000],
     [-529920,228960,-53760,6120]]
  den := 662860800
  piv := [0,1,2]
  x := [19756800,102195484,-56350000,163786]
  y := [79516192,-16202053,2451568,363]

def second : Data where
  powers := [2,3,6,9]
  quotient :=
    [[684540,-461460,192440,-41535,3756,0,0],
     [999552,-648702,248448,-41457,0,626,0],
     [10023832,-6376860,2347492,-356573,0,0,1252]]
  adj :=
    [[544223232,-104727168,12644352,-746928],
     [-323988480,108462240,-13655040,814680],
     [6991488,-3773952,1024128,-69552],
     [-63360,38880,-13440,1800]]
  den := 227162880
  piv := [0,1,2]
  x := [34639920,-83324844,5356680,14379]
  y := [-73656492,30210449,132132,46]

def third : Data where
  powers := [2,3,1,6]
  quotient :=
    [[125,-220,190,-80,13,0,0],
     [696,-1161,904,-291,0,13,0],
     [2338,-3780,2793,-812,0,0,13]]
  adj :=
    [[-58272,54648,-20832,2868],
     [13680,-15840,7440,-1080],
     [63360,-38880,13440,-1800],
     [-48,72,-48,12]]
  den := 18720
  piv := [0,1,3]
  x := [0,1,0,0]
  y := [0,0,1,0]

def power (n : Nat) : Col := labels.map fun i => (Int.ofNat (i+1)) ^ n
def dot (a b : Col) : Int := (a.zipWith (· * ·) b).sum
def times (q : List Col) (a : Col) : Col := q.map fun r => dot r a

def det (a b c : Col) : Int :=
  a[0]! * (b[1]! * c[2]! - b[2]! * c[1]!) -
  a[1]! * (b[0]! * c[2]! - b[2]! * c[0]!) +
  a[2]! * (b[0]! * c[1]! - b[1]! * c[0]!)

def wedge (a b : Col) : Col :=
  [a[0]! * b[1]! - a[1]! * b[0]!, a[0]! * b[2]! - a[2]! * b[0]!, a[1]! * b[2]! - a[2]! * b[1]!]

def nz (c : Col) := c.any (· != 0)

/-- Обратная матрица к первым четырём строкам после умножения на den.
Q зануляет W, и в QzW указан невырожденный минор 3×3. -/
def verify (D : Data) : Bool :=
  let w := D.powers.map power
  let q := D.quotient
  let f := (D.piv.map fun i => times q (power (D.powers[i]! + 2)))
  w.length == 4 && D.adj.length == 4 && D.den != 0 &&
    (D.adj.all fun r => r.length == 4) &&
    ((List.range 4).all fun j =>
      times D.adj (w[j]!.take 4) == (List.range 4).map fun i => if i == j then D.den else 0) &&
    q.length == 3 && (q.all fun r => r.length == 7) &&
    (w.all fun c => times q c == [0,0,0]) &&
    D.piv.length == 3 && (D.piv.all (· < 4)) && det f[0]! f[1]! f[2]! != 0 &&
    nz (wedge (times q (power 4)) (times q (power 0)))

/-- h имеет координаты t²·hᵢ. Вычисляем W x и W y при одинаковом
масштабировании строк и проверяем W x = zW y. -/
def combine (D : Data) (a : Col) : Col :=
  labels.map fun i => dot a (D.powers.map fun k => (power k)[i]!)

def line (D : Data) (square : Bool) : Bool :=
  let h := combine D D.x
  let u := combine D D.y
  let same := labels.all fun i => h[i]! ^ 2 == (h[0]! ^ 2) * (power 6)[i]!
  D.x.length == 4 && D.y.length == 4 && nz h &&
    h == (power 2).zipWith (· * ·) u && same == square

theorem ranks : verify first = true ∧ verify second = true ∧ verify third = true := by
  decide +kernel

theorem square_on_line :
    line first false = true ∧ line second false = true ∧ line third true = true := by
  decide +kernel

/-- Образы столбцов εt и ε/t после умножения строк на t². -/
def residual (D : Data) (s : Pattern) (n : Nat) : Col :=
  times D.quotient (labels.map fun i => eps s i * (power n)[i]!)

def rank (D : Data) (s : Pattern) : Nat :=
  let a := residual D s 3
  let b := residual D s 1
  if nz (wedge a b) then 3 else if nz a || nz b then 2 else 1

def distribution (D : Data) : List Nat :=
  let r := reps.map (rank D)
  [r.count 1, r.count 2, r.count 3]

set_option maxHeartbeats 1500000 in
theorem all_signs :
    distribution first = [0,0,64] ∧ distribution second = [0,1,63] ∧
    distribution third = [1,7,56] := by
  decide +kernel

end Septic.SignExamples
