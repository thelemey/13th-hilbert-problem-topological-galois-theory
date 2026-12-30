/-! Записка 25, §7. Арифметика в базисе 1,X,…,X^(s-1)
по модулям 101 и 103. Простота критических значений
в характеристике нуль не предполагает простоты по модулю 101. -/
namespace Septic.PencilRanks
abbrev Vec := List Nat
def plus (p : Nat) (a b : Vec) : Vec := List.zipWith (fun x y => (x+y)%p) a b
def scale (p : Nat) (k : Nat) (a : Vec) := a.map fun x => (k*x)%p
def one (h : Vec) := 1 :: List.replicate (h.length-1) 0

/-- h — коэффициенты выражения X^s через младшие степени. -/
def shift (p : Nat) (h v : Vec) := plus p (0 :: v.dropLast) (scale p v.getLast! h)
def mul (p : Nat) (h v w : Vec) : Vec :=
  v.foldr (fun a z => plus p (shift p h z) (scale p a w)) (List.replicate h.length 0)

def f : Vec := [1,5,3,2,0,0,0,1]
def directions : List Vec := [[1],[0,1],[0,0,1],[2,3,1]]
def reductions : List Vec :=
  [[17,0,50,33,0,0,0],[61,1,0,40,0,0,0],[26,53,26,0,0,0,0],
   [51,52,3,51,75,0,0,98,72]]
def reciprocals : List Vec :=
  [[0,3,4,0,0,0,6],[82,1,48,0,0,53,19],[22,46,0,0,35,18,6],
   [86,92,26,50,20,28,52,18,53]]

def crit (p : Nat) (q : Vec) :=
  let v := 0 :: q
  let deriv (a : Vec) := a.tail.zipIdx.map fun p => (p.2+1)*p.1
  let pad (a : Vec) := a ++ List.replicate (10-a.length) 0
  let conv (a b : Vec) := mul p (List.replicate 10 0) a (pad b)
  plus p (conv (deriv f) v) (scale p (p-1) (conv f (deriv v)))

def check (p : Nat) (red inv : List Vec) : Bool :=
    ((List.range 4).all fun i =>
      let q := directions[i]!
      let h := red[i]!
      let w := crit p q
      let g := if i = 3 then 0 else i
      let a := w[g+h.length]!
      (w.take g).all (· == 0) && (w.drop (g+h.length+1)).all (· == 0) &&
      a != 0 && scale p a h == scale p (p-1) ((w.drop g).take h.length) &&
      mul p h (0 :: q) inv[i]! == one h)

/-- Исключение по первому ненулевому элементу столбца. -/
def det (p : Nat) : Nat → List Vec → Nat
  | 0, _ => 1
  | n+1, rows =>
    let k := rows.findIdx fun v => v.head! != 0
    if k = rows.length then 0 else
    let u := rows[k]!
    let a := u.head!
    let inv := (a^(p-2))%p
    let rest := (rows.eraseIdx k).map fun v =>
      plus p v.tail (scale p (p-(v.head!*inv)%p) u.tail)
    let sign := if k%2 = 0 then 1 else (p-1)
    (sign*a*det p n rest)%p

theorem quotient : check 101 reductions reciprocals = true := by decide +kernel

/-- Колонки, рассматриваемые как строки транспонированной матрицы. -/
def minor (i : Nat) : List Vec :=
  let h := reductions[i]!
  let z := scale 101 100 (mul 101 h f reciprocals[i]!)
  let z2 := mul 101 h z z
  let block (v : Vec) := [v,shift 101 h v,shift 101 h (shift 101 h v)]
  let top := if i = 3 then mul 101 h z z2 else z2
  block (one h) ++ block z ++ (if i = 3 then [z2,shift 101 h z2] else []) ++
    [mul 101 h directions[i]! top]

set_option maxHeartbeats 2400000 in
theorem ranks :
    ((List.range 4).map fun i => (minor i).length) = [7,7,7,9] ∧
    ((List.range 4).map fun i => det 101 reductions[i]!.length (minor i)) = [53,9,26,80] := by
  decide +kernel

def red103 : List Vec :=
  [[86,0,51,68,0,0,0],
   [21,1,0,82,0,0,0],
   [78,54,78,0,0,0,0],
   [52,53,3,52,25,0,0,100,22]]
def inv103 : List Vec :=
  [[0,3,4,0,0,0,6],
   [32,1,49,0,0,54,71],
   [65,70,0,0,70,7,44],
   [3,88,36,13,12,7,38,45,84]]
def der103 : List Vec :=
  [[2,9,74,4,49,22,70],
   [23,47,42,26,6,2,40],
   [3,41,22,70,5,24,75],
   [68,19,35,11,94,92,37,29,76]]

/-- Помимо обратимости Q проверяем обратимость производной h.
Последние четыре определителя относятся к степеням самой λ до s−1. -/
def powers (h z : Vec) : Nat → List Vec
  | 0 => []
  | n+1 => one h :: (powers h z n).map (mul 103 h z ·)

def distinct (i : Nat) :=
  let h := red103[i]!
  let z := scale 103 102 (mul 103 h f inv103[i]!)
  det 103 h.length (powers h z h.length)

set_option maxHeartbeats 6000000 in
theorem critical :
    check 103 red103 inv103 = true ∧
    ((List.range 4).all fun i =>
      let h := red103[i]!
      let g := if i = 3 then 0 else i
      let w := ((crit 103 directions[i]!).drop g).take (h.length+1)
      let dh := w.tail.zipIdx.map fun p => (p.2+1)*p.1
      mul 103 h dh der103[i]! == one h) = true ∧
    (List.range 4).map distinct = [93,99,62,51] := by
  decide +kernel

end Septic.PencilRanks
