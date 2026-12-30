/-! Записка 48, §§5–7. Суммы характеров на 64 представителях.
Все сравнения средних выполняются над целыми с домножением на знаменатели. -/
namespace Septic.SignAverages

abbrev Pattern := List Nat
abbrev Edge := Nat × Nat

def labels := List.range 7
def edges : List Edge :=
  labels.flatMap fun i => (labels.filter (i < ·)).map fun j => (i,j)

def subsets : List Nat → List Pattern
  | [] => [[]]
  | i::s => (subsets s).flatMap fun t => [t,i::t]

def reps := (subsets labels).filter fun s => s.length ≤ 3
def layer (k : Nat) := reps.filter fun s => s.length == k
def minus (k i : Nat) := (layer k).filter (·.contains i)
def eps (s : Pattern) (i : Nat) : Int := if s.contains i then -1 else 1
def value (e : Edge) (s : Pattern) := eps s e.1 * eps s e.2
def total (A : List Pattern) (e : Edge) := (A.map (value e)).sum

theorem representatives :
    (subsets labels).length = 128 ∧ reps.length = 64 ∧
    reps.eraseDups.length = 64 ∧
    ((List.range 4).map fun k => (layer k).length) = [1,7,21,35] ∧
    edges.length = 21 ∧ edges.eraseDups.length = 21 ∧
    (reps.all fun s => s.eraseDups.length == s.length && s.all (· < 7)) = true := by
  decide +kernel

/-- Матрица спариваний характеров на неупорядоченных парах. -/
def gram (e f : Edge) : Int :=
  (reps.map fun s => value e s * value f s).sum

set_option maxHeartbeats 3000000 in
theorem orthogonal :
    (edges.all fun e => edges.all fun f =>
      gram e f == if e == f then 64 else 0) = true := by
  decide +kernel

theorem averages :
    ((List.range 4).all fun k =>
      let a := (7 - 2*Int.ofNat k)^2 - 7
      a != 0 && edges.all fun e =>
        42 * total (layer k) e == a * Int.ofNat (layer k).length) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem conditional :
    ([1,2,3].all fun k =>
      let a := 8 - 2*Int.ofNat k
      let b := a^2 - 6
      (-5)*a != b && labels.all fun i =>
        let t := minus k i
        t.length != 0 && edges.all fun e =>
          let c := if i == e.1 || i == e.2 then (-5)*a else b
          30 * total t e == c * Int.ofNat t.length) = true := by
  decide +kernel

end Septic.SignAverages
