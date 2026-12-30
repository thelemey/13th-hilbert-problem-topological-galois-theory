/-! Записки 03, §1 и 38, §3. Арифметика таблицы A₇ в базисе 1, √(-7).
Строка хранит удвоенные значения. Порядок классов как в verify.py:
1, 2², 3, 3², 4·2, 5, 3·2², 7A, 7B. -/
namespace Septic.SevenCharacters

abbrev Pair := Int × Int
abbrev Row := List Pair

def add (x y : Pair) : Pair := (x.1+y.1, x.2+y.2)
def scale (a : Int) (x : Pair) : Pair := (a*x.1, a*x.2)
def conj (x : Pair) : Pair := (x.1, -x.2)
def mul (x y : Pair) : Pair :=
  (x.1*y.1 - 7*x.2*y.2, x.1*y.2 + x.2*y.1)
def dbl (xs : List Int) : Row := xs.map fun a => (2*a,0)

def sizes : List Nat := [1,105,70,280,630,504,210,360,360]
def sq : List Nat := [0,0,2,3,1,5,2,7,8]
def dims : List Nat := [1,6,10,10,14,14,15,21,35]
def ten : Row := dbl [10,-2,1,1,0,0,1] ++ [(-1,1),(-1,-1)]
def table : List Row :=
  [dbl [1,1,1,1,1,1,1,1,1],
   dbl [6,2,3,0,0,1,-1,-1,-1],
   ten, ten.map conj,
   dbl [14,2,2,-1,0,-1,2,0,0],
   dbl [14,2,-1,2,0,-1,-1,0,0],
   dbl [15,-1,3,0,-1,0,-1,1,1],
   dbl [21,1,-3,0,-1,1,1,0,0],
   dbl [35,-1,-1,-1,1,0,-1,0,0]]

def indices := List.range 9

theorem data :
    table.length = 9 ∧ (table.map List.length) = List.replicate 9 9 ∧
    (table.map fun r => r[0]!) = dbl (dims.map Int.ofNat) ∧
    sizes.sum = 2520 ∧ (dims.map fun d => d*d).sum = 2520 ∧
    sq.length = 9 ∧ (sq.all fun i => i < 9) = true := by
  decide +kernel

/-- При входах 2χ и 2ψ результат равен 4·2520·⟨χ,ψ⟩. -/
def scalar (x y : Row) : Pair :=
  (indices.map fun j => scale (Int.ofNat sizes[j]!) (mul x[j]! (conj y[j]!))).foldl add (0,0)

theorem orthogonal :
    (indices.all fun i => indices.all fun j =>
      scalar table[i]! table[j]! == (if i == j then (10080,0) else (0,0))) = true := by
  decide +kernel

/-- Кратности в порядке 1,6,10,10̄,14a,14b,15,21,35. -/
def wedge : List (List Nat) :=
  [[0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,1,0,0],
   [0,0,0,1,0,0,0,0,1],
   [0,0,1,0,0,0,0,0,1],
   [0,0,1,1,0,0,1,1,1],
   [0,0,1,1,0,0,1,1,1],
   [0,0,1,1,0,0,1,0,2],
   [0,0,2,2,1,0,2,1,3],
   [0,0,4,4,2,2,4,4,9]]

def decompose (m : List Nat) : Row :=
  indices.map fun j =>
    (indices.map fun i => scale (Int.ofNat m[i]!) table[i]![j]!).foldl add (0,0)

/-- Оба вектора сравниваются в масштабе 8. -/
def exterior (r : Row) : Row :=
  indices.map fun j => add (mul r[j]! r[j]!) (scale (-2) r[sq[j]!]!)

theorem exterior_square :
    wedge.length = 9 ∧ (wedge.map List.length) = List.replicate 9 9 ∧
    (indices.all fun i => exterior table[i]! == (decompose wedge[i]!).map (scale 4)) = true ∧
    (wedge.all fun m => m[0]! == 0) = true := by
  decide +kernel

end Septic.SevenCharacters
